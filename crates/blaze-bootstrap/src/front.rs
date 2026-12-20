//! Full Stage-1 offline front-end world bridging `blaze-scope::resolve::Names` -> `blaze-zir` ->
//! `blaze-typeck` (`blaze-solve`) -> `blaze-consteval` -> `blaze-build`.
//!
//! Wires complete trait definitions, trait impl buckets (`blaze-impls`), inherent impl buckets,
//! generic bounds & associated-type normalization, compile-time constant evaluation
//! (`blaze-consteval`), effect and purity marks (`crate::effects`), closures, opaque types, `Drop`
//! glue, constructor shims, static initializers, and monomorphization reachability directly in
//! memory with zero CAS store, zero network, zero JIT, and zero forbidden heavy crates.

use blaze_build::compiled_world::{
    AirRow, CheckedBodyRow, CompiledWorldBuilder, OutlineRow, WorldFnId, WorldItemId,
};
use blaze_build::data::DataRead;
use blaze_build::intrinsics::Which as BuiltinIntrinsic;
use blaze_build::layout::{
    ClosureFacts as BuildClosureFacts, LayoutFacts, Layouts, Missing as LayoutMissing, NormStep,
    ReprAttrs, ValidRange,
};
use blaze_build::vtable::{VtableKey, VtableRef};
use blaze_build::{
    Abi as BuildAbi, Adts, BuildError, Built, CallerSite, FnSigMeta, FnTrait, Instance, InstanceKey,
    Intrinsic as BuildIntrinsic, OverflowChecks, Panic as BuildPanic, SiteGap, StaticItem, Subst, UbChecks,
    build_builtin_clone, build_ctor_fn, build_drop_glue, build_fn_shim,
    closure_of, instance_key,
};
use blaze_code::record::{Space, Symbol, Target};
use blaze_consteval::{
    Answer, Codes, ConstWorld, DataTarget, FnKind, Limits, Need, NeedKind, RecordKey, Settle,
    Typed, value_of,
};
use blaze_export::{DataWord, Entry};
use blaze_hash::{FixedState, Map, MapOpts, Set, SetOpts};
use blaze_id::{ContentId, CrateItemKey, ItemKey as ScopeItemKey};
use blaze_lir::func::FnAttrs;
use blaze_own::{Alloc, Bump, DropWith};
use blaze_own::cap::Vec;
use crate::guarded::{Buffer, Text};
use blaze_scope::body_macros::{Prepares, Scoped};
use blaze_scope::crate_env::CrateEnv;
use blaze_scope::expanded_blocks::{WRAP_OPEN, expansion_block_name, expansion_blocks};
use blaze_scope::names::Written;
use blaze_scope::resolve::{At, Names, SourceTexts};
use blaze_scope::units::UnitCrates;
use blaze_surface::{DefKind, ItemDetail, Namespace, PathKind, Rename, UseForm, Visibility};
use blaze_tier::Named;
use blaze_ty::effect_ty::{EffectRow, EffectSet};
use blaze_typeck::dyn_compat::{MemberFacts, MemberShape};
use blaze_typeck::effect_row::const_using_caps;
use blaze_typeck::typed_body::const_eval_seam::{
    ConstPurityVerdict, ConstUsingCaps, evaluate_const_call_purity,
};
use blaze_typeck::zir::{ArgAt, ConstTerm, PathNs, Refused, TypeckBody, Types, to_typeck};
use blaze_typeck::{
    Adt, AdtKind, AliasDef, ArgsAfterSelf, AssocGenerics, AssocItem, AssocKind, AssocParent,
    AssocTyDef, BodyView, ClosureFacts, ConstHolds, ConstParams, CtorKind, Def, ExprId, Fetch,
    Field, FnPtrHeader, FnSig, Hidden, ImplHeader, ImplPolarity, InferCtx, ItemKey, LangItem,
    List, Missing, Mutbl, Name, Needs, Outcome, PClause, PNode, PTy, PTys, PatId, PathAnswer,
    PathIdx, PathMiss, PathRes, PortableTys, Predicates, Question, ResolveError, ScopeId, Seal,
    Shape, TraitDef, TypeAttrs, UsingParam, Variant, World, adt_drop_impl, check_with_const_args, holds,
    normalize_projection, resolve_instance,
};
use blaze_zir::body::form::{
    self, Field as ZirField, GenericParam, NameIdx, TypeId, Variant as ZirVariant,
};
use blaze_zir::body::machine::sig;
use blaze_zir::body::by_name::{ByName, MacroNames, NoMacro, PathAt, Resolved, call_site_path};
use blaze_zir::body::mark_site::{ItemMarks, TextMark, TextMarks};
use blaze_zir::body::scope_origin::{CallAt, ScopeOrigin};
use blaze_zir::nested::Nested;
use blaze_zir::body::view::{BodyRange, head};
use blaze_zir::body::{
    Cfg, CfgAnswer, ItemContext, ValueName, ValueNames, ZirBodyView,
    lower_anon_const_expanding_with_marks_and_extensions,
    lower_body_expanding_in_context_with_extensions,
    lower_body_expanding_marked_in_context_with_extensions,
    lower_signature_in_context_with_extensions_and_scratch,
};

use crate::buckets::{ImplBuckets, LoweredImplHeader, LoweredTraitDef, shape_of_pty};
use crate::cli::CheckItem;
use crate::consteval::{
    CheckedBodyEntry, ConstStore, MAX_CONST_DEPTH, MAX_CONST_STEPS, decode_scalar_bool,
};
use crate::error::{BootstrapError, append_msg, fmt_msg};
use crate::graph::ExtraCrateEnvs;
use crate::lower::{
    CORE_LANG_PATHS, ConstContext, IndexedItem, LowerContext, ParamScope, ReceiverItems, anon_const_key,
    collect_generic_params, const_path, item_symbol_id, lang_item_attr_name, lower_component,
    lower_fn_output, lower_fn_params, lower_generic_defaults, lower_predicates, lower_supertraits, lower_type_ref,
    parse_adt_attrs, parse_float_bits, parse_fn_abi, parse_fn_meta, parse_int_literal, parse_prim,
    parse_scalar_literal, parse_trait_flags, path_prefix, path_site, resolve_trait_path_key, to_tc_key,
    trait_fn_member_facts,
};

pub(crate) mod arguments;
mod callbacks;
mod coroutines;
mod literals;
mod parallel;

use parallel::Job;
pub use parallel::{BodyRunner, BodySlot, FrozenBodies, SerialRunner};

/// Queue references and WorldFnId use u32. Keep the new count representable
/// too, without imposing a smaller limit on unrelated specializations.
const MAX_REACHABLE_INSTANCES: usize = crate::index(u32::MAX);
const MAX_INSTANCE_RECURSION: usize = 128;

fn can_discover_instance(count: usize, depth: usize) -> bool {
    count < MAX_REACHABLE_INSTANCES && depth <= MAX_INSTANCE_RECURSION
}

/// Upper bound on demand-driven `Outcome::Need` settle rounds when checking a single body.
const MAX_CHECK_ROUNDS: usize = 16;

/// Direct call forms accepted by the bootstrap JIT's entry stub.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EntryKind {
    RustMain,
    CMain,
}

// Records a nonempty original TrapSource table. Inlining and MidOpt each
// bind its ordinals before rewriting instructions.
pub(crate) const HAS_TRAPS: u32 = 1;

/// Only the LIR and directories the shared world does not already encode.
pub struct CompiledFn<'a> {
    pub symbol: Symbol,
    pub display_name: &'a str,
    pub export_c_name: Option<&'a str>,
    pub func: blaze_lir::VerifiedFunc<Alloc<'a>>,
    pub traps: &'a [blaze_code::record::TrapSource],
    pub statics: &'a [ItemKey],
    pub thread_locals: &'a [ItemKey],
    pub vtables: &'a [VtableRef],
    pub foreign: &'a [(u32, &'a str)],
}

/// One evaluated static datum ready for `blaze-export` data section emission.
pub struct CompiledStatic<'a> {
    pub space: Space,
    pub item: ItemKey,
    pub symbol: Symbol,
    pub export_c_name: Option<&'a str>,
    pub bytes: Buffer<'a, u8>,
    pub align: u32,
    pub mutable: bool,
    pub words: Buffer<'a, DataWord>,
    pub outside: Buffer<'a, (Symbol, &'a str)>,
}

pub struct CompiledProgram<'a> {
    pub world: CompiledWorldBuilder<Alloc<'a>>,
    pub emit: EmitData<'a>,
}

pub struct EmitData<'a> {
    pub entry: Entry,
    pub functions: Buffer<'a, CompiledFn<'a>>,
    pub statics: Buffer<'a, CompiledStatic<'a>>,
    pub static_symbols: Map<ItemKey, Named<'a>, FixedState, Alloc<'a>>,
    pub vtable_symbols: Map<VtableRef, Symbol, FixedState, Alloc<'a>>,
    pub files: Buffer<'a, Result<&'a str, SiteGap>>,
}

fn source_anchor<'a>(
    names: &Names<'a>,
    locations: &crate::scope::BodyLocations<'a>,
    items: &Map<ItemKey, IndexedItem<'a>, FixedState, Alloc<'a>>,
    item: ItemKey,
) -> Result<(&'a blaze_scope::resolve::SourceFile<'a>, u32, bool), SiteGap> {
    let info = items.get(&item).ok_or(SiteGap::NoRow { item })?;
    let owner = info.container.unwrap_or(item);
    let key = items.get(&owner).ok_or(SiteGap::NoRow { item: owner })?.scope_key;
    let (loc, fixed) = info.local_location
        .or_else(|| locations.locate(info.krate, key, info.text))
        .ok_or(SiteGap::NoAnchor { item })?;
    let file = names.crates().get(info.krate).and_then(|c| c.files.get(crate::index(loc.file)))
        .ok_or(SiteGap::NoShownFile { item, krate: info.krate, file: loc.file })?;
    Ok((*file, loc.offset, fixed))
}

/// Many instances share one definition, and many definitions share a file.
/// Keep placement failures for synthetic items until a slot actually needs one.
struct Outlines<'s, 'a> {
    items: Map<ItemKey, WorldItemId, FixedState, Alloc<'s>>,
    texts: Map<blaze_ids::ContentId, u32, FixedState, Alloc<'s>>,
    files: Buffer<'a, Result<&'a str, SiteGap>>,
}

impl<'s, 'a> Outlines<'s, 'a> {
    fn intern(
        &mut self,
        front: &BootstrapWorld<'_, 'a>,
        world: &mut CompiledWorldBuilder<Alloc<'a>>,
        item: ItemKey,
    ) -> Result<WorldItemId, BootstrapError<'a>> {
        if let Some(&id) = self.items.get(&item) {
            return Ok(id);
        }
        let overflow = || BootstrapError::Front(fmt_msg(format_args!("source span overflow for {item:?}"), front.alloc));
        let mut row = OutlineRow {
            item_key: item.0, parent_item: u32::MAX,
            file_id: u32::try_from(self.files.len()).map_err(|_| overflow())?,
            content_hash: 0, span_start: 0, span_len: 0, kind: 0, flags: 0,
        };
        match source_anchor(front.names, &front.locations, &front.items, item) {
            Ok((file, start, fixed)) => {
                // A fixed expansion points at its invocation, not a span of expanded text.
                let len = if fixed { 0 } else { front.items.get(&item).ok_or_else(overflow)?.text.len() };
                row.span_start = start;
                row.span_len = u32::try_from(len).map_err(|_| overflow())?;
                start.checked_add(row.span_len).ok_or_else(overflow)?;
                if let Some(&id) = self.texts.get(&file.id) {
                    row.file_id = id;
                } else {
                    self.texts.insert(file.id, row.file_id);
                    self.files.push(Ok(file.text));
                }
            }
            Err(gap) => self.files.push(Err(gap)),
        }
        let id = world.push_outline(row).map_err(BootstrapError::World)?;
        self.items.insert(item, id);
        Ok(id)
    }
}

/// The signature starts at the first token after outer attributes and doc comments.
/// The expander lexes doc comments as attributes and keeps the original byte offsets.
fn signature_start(text: &str, edition: blaze_surface::Edition, alloc: Alloc<'_>) -> Option<u32> {
    use blaze_expand::origin_column::{InputShape, input_places};
    use blaze_expand::{Delim, TokenKind};
    let stream = blaze_expand::lex(text, edition, alloc).ok()?;
    let tokens = stream.tokens();
    let places = input_places(text, InputShape::Whole, edition, alloc).ok()?;
    if places.len() != tokens.len() {
        return None;
    }
    let mut at = 0;
    while matches!(tokens.get(at).map(|t| t.kind), Some(TokenKind::Punct { char: '#', .. }))
        && matches!(tokens.get(at + 1).map(|t| t.kind), Some(TokenKind::Open(Delim::Bracket)))
    {
        at = stream.close_of(at + 1)?.checked_add(1)?;
    }
    Some(places.get(at)?.0)
}

/// One linker spelling for diagnostics, alias binding and both image writers.
/// The LLVM literal-name marker suppresses the platform prefix.
pub(crate) fn native_name<'a>(darwin: bool, name: &'a str, bump: Bump<'a>) -> &'a str {
    if let Some(literal) = name.strip_prefix('\x01') {
        return literal;
    }
    if darwin {
        let prefixed = fmt_msg(format_args!("_{name}"), bump.alloc());
        return bump.alloc_str(prefixed.as_str());
    }
    name
}

struct NativeName<'a> {
    raw: &'a str,
    symbol: Symbol,
}

fn export_spelling(text: &str) -> bool {
    text.contains("no_mangle") || text.contains("export_name")
}

/// A declarative expansion must get the attribute from its input, a transcriber
/// or included text. Propagate transcriber and proc-macro sources through the
/// nameable graph, including re-exports and dependencies deferred for linking.
fn export_macro_users<'s, 'n>(
    names: &Names<'n>, units: &[CodeCrate<'_>], work: Alloc<'s>,
) -> Result<Buffer<'s, bool>, BootstrapError<'n>> {
    use blaze_scope::task::MacroBody;
    let missing = |i: usize| BootstrapError::Front(fmt_msg(
        format_args!("missing crate {i} in macro export graph"), names.alloc(),
    ));
    let mut users: Buffer<'s, Buffer<'s, usize>> = Buffer::with_capacity_in(units.len(), work);
    let mut pending: Buffer<'s, usize> = Buffer::new_in(work);
    for (i, krate) in names.crates().iter().enumerate() {
        users.push(Buffer::new_in(work));
        if krate.implicit.proc_macro || krate.tables.macros.values().any(|mac| match mac.body {
            MacroBody::Rules(body) | MacroBody::Macro2 { body, .. } => {
                export_spelling(body) || (body.contains("include") && body.contains('!'))
            }
            MacroBody::Proc { .. } => true,
            MacroBody::BuiltinFn(_) | MacroBody::BuiltinDerive { .. } | MacroBody::BuiltinOther(_) => false,
        }) {
            pending.push(i);
        }
    }
    for (i, unit) in units.iter().enumerate() {
        for &dep in unit.links.iter() {
            users.get_mut(dep).ok_or_else(|| missing(dep))?.push(i);
        }
    }
    let mut active = Buffer::from_elem_in(false, units.len(), work);
    while let Some(i) = pending.pop() {
        let flag = active.get_mut(i).ok_or_else(|| missing(i))?;
        if !*flag {
            *flag = true;
            pending.extend_from_slice(users.get(i).ok_or_else(|| missing(i))?);
        }
    }
    Ok(active)
}

/// Only a bare call reads the owner's textual prefix. Qualified paths and
/// transcribers' `$crate` paths still read path bindings in the named module.
struct ExportSurface<'n, 's> {
    names: &'n Names<'n>,
    scratch: Alloc<'s>,
    uncertain: core::cell::Cell<bool>,
}

impl ExportSurface<'_, '_> {
    fn resolve(&self, module: ScopeItemKey, ns: Namespace, path: Written<'_, &str>) -> Option<ScopeItemKey> {
        match self.names.item_at(module, ns, path, self.scratch) {
            Ok(found) => Some(found.def.key),
            Err(_) => {
                self.uncertain.set(true);
                None
            }
        }
    }
}

impl<'n> blaze_scope::macro_effect::EffectNames<'n> for ExportSurface<'n, '_> {
    fn root_of(&self, def: ScopeItemKey) -> Option<ScopeItemKey> {
        Some(self.names.root(self.names.crate_of(def)?))
    }

    fn lookup(&self, module: ScopeItemKey, ns: Namespace, name: &'n str) -> Option<ScopeItemKey> {
        self.resolve(module, ns, Written { kind: PathKind::SelfMod, segments: &[name] })
    }

    fn source(&self, def: ScopeItemKey) -> Option<blaze_scope::task::MacroSrc<'n>> {
        self.names.macro_src(def)
    }
}

impl<'n> blaze_scope::surface::BodyNames<'n> for ExportSurface<'n, '_> {
    fn macro_in(&self, module: ScopeItemKey, kind: PathKind, segments: &[&'n str]) -> Option<ScopeItemKey> {
        match self.macro_in_body(module, None, kind, segments) {
            Ok(found) => found,
            Err(_) => None, // macro_in_body marked this scan uncertain.
        }
    }

    fn owner_cut(&self, module: ScopeItemKey, owner: ScopeItemKey) -> Option<u32> {
        use blaze_scope::names::World;
        // The finished scope records the same owner marks in both block
        // modes. HeldBody rows exist only in the separate body solve.
        self.names.scope(module)?.mark(owner)
    }

    fn macro_in_body(
        &self, module: ScopeItemKey, cut: Option<u32>, kind: PathKind, segments: &[&'n str],
    ) -> Result<Option<ScopeItemKey>, blaze_scope::names::PathError> {
        let path = Written { kind, segments };
        let found = match blaze_scope::names::body_macro_path(self.names, module, cut, path, self.scratch) {
            Ok(found) => found.whole(segments.len()),
            Err(error) => {
                self.uncertain.set(true);
                return Err(error);
            }
        };
        if let Some(def) = found {
            if matches!(def.kind, DefKind::Macro(shapes) if shapes.accepts(blaze_surface::CallShape::FnLike))
                && !segments.iter().any(|s| s.starts_with("r#"))
            {
                return Ok(Some(def.key));
            }
        }
        self.uncertain.set(true);
        Ok(None)
    }

    fn module_in(&self, module: ScopeItemKey, kind: PathKind, segments: &[&'n str]) -> Option<ScopeItemKey> {
        if segments.is_empty() { return None; }
        self.resolve(module, Namespace::Types, Written { kind, segments })
    }
}

/// Some heads defer unresolved types. A lost callback contract must still fail the head.
fn finish_pointer_bounds<'n>(
    scope: &mut ParamScope<'n>, item: ItemKey, alloc: Alloc<'n>,
) -> Result<(), BootstrapError<'n>> {
    scope.effect_marks.take().unwrap_or_default().finish().map_err(|why| BootstrapError::Front(fmt_msg(
        format_args!("pointer effects for {item:?}: {why:?}"), alloc,
    )))
}

/// Constructor and value signatures have no declaration parameter columns.
struct ParamLabels<'a> {
    names: Buffer<'a, Option<Name>>,
    positional_opt_out: Buffer<'a, bool>,
}

impl<'a> ParamLabels<'a> {
    fn from_signature(view: &ZirBodyView<'_>, alloc: Alloc<'a>) -> Result<Self, Refused> {
        let names = with alloc = alloc { blaze_typeck::extract_param_names_from_zir(view) }?;
        let names = Buffer::from_cap(names, alloc);
        let flags = with alloc = alloc { blaze_typeck::extract_param_positional_opt_out_from_zir(view) }?;
        Ok(Self { names, positional_opt_out: Buffer::from_cap(flags, alloc) })
    }
}

/// Pipe rewriting can leave orphaned label lists. Follow the live calls and
/// use the projected argument IDs the checker will actually see.
fn call_arg_specs<'a>(
    zir: &ZirBodyView<'_>,
    typed: &BodyView<'_>,
    alloc: Alloc<'a>,
) -> Result<Buffer<'a, blaze_typeck::CallArgSpec>, Refused> {
    use blaze_typeck::{CallArgSpec, Expr};
    let mut specs = Buffer::new_in(alloc);
    if !zir.has_call_arg_labels() {
        return Ok(specs);
    }
    for (index, expr) in (0u32..).zip(typed.exprs) {
        let (Expr::Call { args, .. } | Expr::MethodCall { args, .. }) = expr else { continue };
        let source = typed.source_expr(ExprId(index));
        if source.ix() >= zir.exprs.len() {
            continue; // Synthetic expression.
        }
        let written = zir.expr(source)?;
        let list = if let form::Expr::Call { args, .. } = written {
            args
        } else if let form::Expr::MethodCall { row, .. } = written {
            form::MethodCall::decode(zir.row(row)?)?.args
        } else {
            continue;
        };
        for &node in zir.rows(zir.call_arg_labels(list))? {
            let label = zir.call_arg_label(node)?;
            let invalid = Refused::Form {
                what: "invalid named argument index",
                range: zir.site(zir.name_range(label.name)?)?,
            };
            let slot = crate::index(label.arg_index);
            let &expr = typed.expr_lists.get(args.range())
                .and_then(|ids| ids.get(slot)).ok_or(invalid)?;
            let range = typed.expr_ranges.get(expr.ix()).ok_or(invalid)?;
            specs.push(CallArgSpec {
                expr,
                label: Some(Name(zir.name(label.name)?)),
                span_start: (range.start < range.end).then_some(range.start),
            });
        }
    }
    Ok(specs)
}

struct LoweredFnSig<'a> {
    fn_mode: blaze_typeck::FnMode,
    c_variadic: Option<u32>,
    parent_count: u32,
    own_count: u32,
    declared_count: u32,
    self_param: bool,
    header: FnPtrHeader,
    legacy_const_generics: Buffer<'a, u32>,
    params: Option<ParamLabels<'a>>,
    inputs: Buffer<'a, PTy>,
    output: PTy,
    using_params: Buffer<'a, UsingParam>,
    using_caps: ConstUsingCaps,
    effects: EffectRow,
    fn_ptr_effects: Buffer<'a, (u32, EffectSet)>,
    output_pointer_bound: Option<EffectSet>,
    explicit_empty_using: bool,
    has_body: bool,
    is_const: bool,
    stability: crate::lower::ConstStability<'a>,
    is_intrinsic: bool,
    is_nounwind: bool,
    is_track_caller: bool,
    /// Delay a bad foreign attribute until its declaration is reachable. Never
    /// substitute the source name for an explicit but unresolved link name.
    symbol: Result<Option<&'a NativeName<'a>>, Text<'a>>,
    fn_attrs: FnAttrs,
}

impl<'a> LoweredFnSig<'a> {
    /// Constants, statics and ADT constructors have value signatures.
    fn value(output: PTy, output_pointer_bound: Option<EffectSet>, has_body: bool, alloc: Alloc<'a>) -> Self {
        Self {
            fn_mode: blaze_typeck::FnMode::Exec,
            c_variadic: None,
            parent_count: 0,
            own_count: 0,
            declared_count: 0,
            self_param: false,
            legacy_const_generics: Buffer::new_in(alloc),
            params: None,
            header: FnPtrHeader {
                abi: blaze_typeck::Abi::Rust,
                safety: blaze_typeck::Safety::Safe,
                c_variadic: false,
            },
            inputs: Buffer::new_in(alloc),
            output,
            using_params: Buffer::new_in(alloc),
            using_caps: ConstUsingCaps::EMPTY,
            effects: EffectRow::PURE,
            fn_ptr_effects: Buffer::new_in(alloc),
            output_pointer_bound,
            explicit_empty_using: false,
            has_body,
            is_const: true,
            stability: crate::lower::ConstStability::unmarked(alloc),
            is_intrinsic: false,
            is_nounwind: false,
            is_track_caller: false,
            symbol: Ok(None),
            fn_attrs: FnAttrs::default(),
        }
    }

    /// The portable signature erases these bounds. Outputs flow from the
    /// override to the trait caller, while inputs flow in the opposite direction.
    fn check_callback_override(
        &self, decl: &Self, member: ItemKey, alloc: Alloc<'a>,
    ) -> Result<(), BootstrapError<'a>> {
        let produced = self.output_pointer_bound.unwrap_or(EffectSet::HOST_ALL);
        let promised = decl.output_pointer_bound.unwrap_or(EffectSet::HOST_ALL);
        if !produced.is_subset_of(promised) {
            return Err(BootstrapError::Front(fmt_msg(
                format_args!("output callback contract for {member:?}: {produced:?} exceeds {promised:?}"), alloc,
            )));
        }

        // lower_fn_params records marked slots in order. Merge both lists
        // because even an unmarked host pointer excludes device effects.
        let mut supplied = decl.fn_ptr_effects.iter().copied().peekable();
        let mut accepted = self.fn_ptr_effects.iter().copied().peekable();
        loop {
            let slot = match (supplied.peek(), accepted.peek()) {
                (Some(a), Some(b)) => a.0.min(b.0),
                (Some(row), None) | (None, Some(row)) => row.0,
                (None, None) => break,
            };
            let given = supplied.next_if(|row| row.0 == slot).map_or(EffectSet::HOST_ALL, |row| row.1);
            let allowed = accepted.next_if(|row| row.0 == slot).map_or(EffectSet::HOST_ALL, |row| row.1);
            if !given.is_subset_of(allowed) {
                return Err(BootstrapError::Front(fmt_msg(
                    format_args!("input callback contract for {member:?} slot {slot}: {given:?} exceeds {allowed:?}"),
                    alloc,
                )));
            }
        }
        Ok(())
    }

    fn const_caps(&self) -> Option<ConstUsingCaps> {
        // Unsafe calls need a const qualifier, including one inherited from a trait or impl.
        (self.is_const || self.header.safety == blaze_typeck::Safety::Safe).then_some(self.using_caps)
    }

    fn call_purity(&self, caller: Option<edition::BlazeEdition>) -> Option<ConstPurityVerdict> {
        let explicit = caller.is_some_and(edition::BlazeEdition::forces_explicit_effects);
        let (effects, caps) = if explicit {
            let EffectRow::Concrete(base) = self.effects else { return None };
            (base.ctfe_blocking_effects().bits(), self.const_caps()?)
        } else {
            (0, ConstUsingCaps::EMPTY)
        };
        Some(evaluate_const_call_purity(explicit, self.is_const, effects, caps))
    }

    // The checker moves these arguments into the callee's const substitutions.
    // AIR must omit the very same positions from the runtime arguments.
    fn sig_meta(&self) -> FnSigMeta<'_> {
        FnSigMeta {
            fn_mode: self.fn_mode,
            c_variadic: self.c_variadic,
            legacy_const_generics: self.legacy_const_generics.as_slice(),
        }
    }
}

#[cfg(test)]
mod regressions;

fn extern_block_abi(
    written: &str,
    edition: blaze_surface::Edition,
    alloc: Alloc<'_>,
) -> Option<blaze_typeck::Abi> {
    let written = written.trim();
    // The file outline includes the extern keyword, unlike ZIR signature ranges.
    let raw = if written.is_empty() { "" } else { written.strip_prefix("extern")?.trim() };
    if raw.is_empty() {
        return Some(blaze_typeck::Abi::C);
    }
    if raw.starts_with('/') {
        let stream = blaze_expand::lex(raw, edition, alloc).ok()?;
        let [token] = stream.tokens() else { return None };
        return crate::lower::abi_literal(stream.text_of(token), alloc);
    }
    crate::lower::abi_literal(raw, alloc)
}

#[cfg(test)]
#[test]
fn foreign_abi_requires_a_known_name_when_explicit() {
    use blaze_typeck::Abi;

    let arena = blaze_own::HeapArena::new();
    let read = |text: &str| extern_block_abi(text, blaze_surface::Edition::E2024, arena.alloc());
    assert_eq!(read("extern"), Some(Abi::C));
    assert_eq!(read("extern /* note */ \"cdecl\""), Some(Abi::Cdecl));
    assert_eq!(read("extern \"rust-preserve-none\""), Some(Abi::RustPreserveNone));
    assert_eq!(read("extern r#\"Rust\"#"), Some(Abi::Rust));
    assert_eq!(read("extern \"\\x43-unwind\""), Some(Abi::CUnwind));
    assert_eq!(read("extern \"typo\""), None);
    assert_eq!(read("extern \"\""), None);
}

fn legacy_const_positions<'a>(
    view: &ZirBodyView<'_>,
    alloc: Alloc<'a>,
) -> Result<Buffer<'a, u32>, Refused> {
    let mut positions = Buffer::new_in(alloc);
    // Keep declaration order. Large, sparse indices must not size a bitmap or
    // trigger a scan of all earlier positions on every argument.
    let mut low = 0u64;
    let mut high: Set<u32, FixedState, Alloc<'_>> = Set::new(SetOpts { hasher: FixedState, alloc, capacity: None });
    for &row in view.rows(view.list(head::ATTRS))? {
        let attr = view.attr(row)?;
        if view.text_at(attr.path)? != "rustc_legacy_const_generics" {
            continue;
        }
        let range = view.site(attr.args)?;
        let args = view.text_at(attr.args)?.trim();
        let Some(inner) = args.strip_prefix('(').and_then(|s| s.strip_suffix(')')) else {
            return Err(Refused::Form { what: "expected legacy const argument positions in parentheses", range });
        };
        let inner = inner.trim();
        for word in inner.strip_suffix(',').unwrap_or(inner).split(',') {
            let digits = word.trim();
            if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
                return Err(Refused::Form { what: "expected an unsuffixed decimal legacy const position", range });
            }
            let position = digits.parse::<u32>().map_err(|_| Refused::Form {
                what: "legacy const position exceeds u32", range,
            })?;
            let duplicate = if position < u64::BITS {
                let bit = 1u64 << position;
                let seen = low & bit != 0;
                low |= bit;
                seen
            } else {
                !high.insert(position)
            };
            if duplicate {
                return Err(Refused::Form { what: "duplicate legacy const position", range });
            }
            positions.push(position);
        }
    }
    Ok(positions)
}

struct LoweredAdt<'a> {
    kind: AdtKind,
    generics: u32,
    variants: Buffer<'a, Variant>,
    fields: Buffer<'a, Field>,
    field_vis: Map<Name, Visibility, FixedState, Alloc<'a>>,
    field_defaults: Buffer<'a, Option<ItemKey>>,
    repr: ReprAttrs,
    valid_range: ValidRange,
}

#[derive(Clone, Copy)]
enum PendingHead<'a> {
    Constants(&'a [ItemKey]),
    Dependency(ItemKey),
    ConstParam(ItemKey, u32),
}

type HeadMap<'a> = Map<ItemKey, PendingHead<'a>, FixedState, Alloc<'a>>;
type PendingHeads<'a> = core::cell::RefCell<HeadMap<'a>>;

struct LoweredTypeAlias<'a> {
    pointer_bound: Option<EffectSet>,
    generics: u32,
    defaults: Buffer<'a, Option<PTy>>,
    ty: PTy,
    /// Only the `impl Trait`s written in this alias, excluding expansions of other aliases.
    opaques: Buffer<'a, ItemKey>,
}

/// Use the same sorted cfg atoms and crate-root feature gate as item expansion.
pub(crate) struct CrateCfg<'c>(pub(crate) &'c blaze_scope::task::Cfg<'c, 'c>);

impl Cfg for CrateCfg<'_> {
    fn atom(&mut self, name: &str, value: Option<&str>) -> CfgAnswer {
        if self.0.atoms().binary_search(&(name, value)).is_ok() {
            CfgAnswer::Yes
        } else {
            CfgAnswer::No
        }
    }

    fn cfg_version_enabled(&self) -> bool {
        self.0.cfg_version_enabled()
    }
}

/// One source text and the modules the names pass assigned to its blocks.
/// In an expansion the wrapper block is the caller's fragment.
struct BlockText<'n, M = Buffer<'n, Option<ScopeItemKey>>> {
    nested: Nested<'n>,
    modules: M,
    head: Option<ScopeItemKey>,
}

impl<M: core::ops::Deref<Target = [Option<ScopeItemKey>]>> BlockText<'_, M> {
    fn call_key(&self, krate: CrateItemKey, start: u32) -> Option<ScopeItemKey> {
        let calls = &self.nested.calls;
        let (owner, ordinal) = if let Some(i) = calls.iter()
            .position(|c| c.path.start == start || c.range.start == start)
        {
            let block = calls.get(i)?.block;
            let n = calls.get(..i)?.iter().filter(|c| c.block == block).count();
            ((*self.modules.get(crate::index(block))?)?, n)
        } else {
            let n = self.nested.head_calls.iter()
                .position(|c| c.path.start == start || c.range.start == start)?;
            (self.head?, n)
        };
        Some(blaze_scope::task::key_of(krate, owner, "MacroCall", "", u32::try_from(ordinal).ok()?))
    }

    fn enclosing(&self, start: u32, end: u32, skip: usize) -> Option<ScopeItemKey> {
        for i in (skip..self.nested.blocks.len()).rev() {
            let block = self.nested.blocks.get(i)?;
            if block.open < start && end <= block.close {
                if let Some(module) = *self.modules.get(i)? {
                    return Some(module);
                }
            }
        }
        None
    }

    fn at_open(&self, open: u32) -> Option<ScopeItemKey> {
        let i = self.nested.blocks.binary_search_by_key(&open, |block| block.open).ok()?;
        *self.modules.get(i)?
    }
}

/// Calls and value paths can see imports in both written and macro-generated blocks.
struct BodyScopes<'n> {
    scope: Scoped<'n, 'n>,
    held: Option<crate::scope::OwnerScope<'n, 'n>>,
    krate: &'n blaze_scope::resolve::CrateNames<'n>,
    alloc: Alloc<'n>,
    // Keep block_modules' concrete owner in place. Stage 0 cannot resolve
    // the generic Deref bound on a borrowed slice of module keys.
    hand: Option<BlockText<'n, blaze_scope::GuardedVec<'n, Option<ScopeItemKey>>>>,
    expanded: core::cell::RefCell<Buffer<'n, BlockText<'n>>>,
}

impl<'n> BodyScopes<'n> {
    /// A local item's source anchor is its enclosing item, but its blocks
    /// belong to the declaration in the block module, when one was filed.
    /// Never number a local body's blocks under the enclosing item's key.
    fn block_owner(
        world: &BootstrapWorld<'_, 'n>,
        owner: ItemKey,
        info: IndexedItem<'n>,
    ) -> Option<ScopeItemKey> {
        if world.enclosing_blocks.get(&owner).is_none() {
            return Some(info.scope_key);
        }
        Self::rendered_value(world, info)
    }

    fn rendered_value(world: &BootstrapWorld<'_, 'n>, info: IndexedItem<'n>) -> Option<ScopeItemKey> {
        let module = world.names.crates().get(info.krate)?.made.get(&info.module)?;
        if !module.origin.is_block() { return None; }
        let name = blaze_scope::task::unraw(info.name?);
        let written = Written { kind: PathKind::Plain, segments: &[name] };
        let found = world.names.path(info.module, Namespace::Values, written, world.alloc).ok()?.whole(1)?;
        let declared = world.names.item_text(found.key)?;
        if declared.module != info.module {
            return None;
        }
        // The nested-item scanner omits leading documentation comments.
        let edition = world.names.edition(info.krate);
        let a = crate::index(signature_start(declared.text, edition, world.alloc)?);
        let b = crate::index(signature_start(info.text, edition, world.alloc)?);
        (declared.text.get(a..)? == info.text.get(b..)?).then_some(found.key)
    }

    fn module_at(&self, start: u32, end: u32) -> ScopeItemKey {
        self.hand.as_ref().and_then(|h| h.enclosing(start, end, 0)).unwrap_or(self.scope.module)
    }

    /// ZIR appends one expansion at a time, always after its writer. Compute its
    /// block keys once, using the names pass's wrapping and ordinal convention.
    fn append(
        &self,
        expanded: &mut Buffer<'n, BlockText<'n>>,
        source: &str,
        at: CallAt,
    ) -> Result<(), &'static str> {
        let alloc = self.alloc;
        let call = match at {
            CallAt::Item { start } => self.hand.as_ref().and_then(|h| h.call_key(self.krate.key, start)),
            CallAt::Expansion { expansion, start } => expanded.get(crate::index(expansion))
                .ok_or("missing expansion writer")?.call_key(
                    self.krate.key, start.checked_add(WRAP_OPEN).ok_or("expansion call offset overflow")?,
                ),
        };
        let scan = expansion_blocks(source, alloc).map_err(|error| error.message())?;
        let mut modules: Buffer<'n, Option<ScopeItemKey>> = Buffer::new_in(alloc);
        for (block, &ordinal) in scan.nested.blocks.iter().zip(scan.ordinals.iter()) {
            let module = match (call, block.parent, ordinal) {
                (Some(key), Some(parent), Some(n)) => {
                    let name = expansion_block_name(key, n, alloc);
                    (*modules.get(crate::index(parent)).ok_or("missing expansion parent block")?).map(|outer| {
                        blaze_scope::task::key_of(self.krate.key, outer, "mod", name.as_str(), 0)
                    }).filter(|key| self.krate.chains.get(key).is_some())
                }
                (_, None, _) => call,
                (None, Some(_), _) | (Some(_), Some(_), None) => None,
            };
            modules.push(module);
        }
        // The scanner also numbers blocks containing only expression calls.
        // Those have no independent bindings and inherit the surrounding scope.
        // Items which require their own module must have one.
        for item in scan.nested.items.iter() {
            if item.block != 0 && item.kind.makes_module()
                && modules.get(crate::index(item.block)).ok_or("missing expansion item block")?.is_none()
            {
                return Err("scope did not index an expansion block containing a module-level declaration");
            }
        }
        expanded.push(BlockText { nested: scan.nested, modules, head: None });
        Ok(())
    }

    fn modules(&self, view: &ZirBodyView<'_>) -> Result<Buffer<'n, ScopeItemKey>, &'static str> {
        let mut modules: Buffer<'n, ScopeItemKey> = Buffer::with_capacity_in(view.scopes.len(), self.alloc);
        for i in 0..view.scopes.len() {
            let id = ScopeId(u32::try_from(i).map_err(|_| "scope index exceeds u32")?);
            let own = match view.scope_origin(id).map_err(|_| "invalid scope origin")? {
                ScopeOrigin::Unwritten => None,
                ScopeOrigin::Item { open } => self.hand.as_ref().and_then(|h| h.at_open(open)),
                ScopeOrigin::Expansion { expansion, open } => {
                    let mut expanded = self.expanded.borrow_mut();
                    let count = u32::try_from(expanded.len()).map_err(|_| "expansion count exceeds u32")?;
                    for j in count..=expansion {
                        self.append(
                            &mut *expanded,
                            view.expansion_text(j).map_err(|_| "missing expansion text")?,
                            view.expansion_call_at(j).map_err(|_| "missing expansion call")?,
                        )?;
                    }
                    expanded.get(crate::index(expansion)).ok_or("missing expansion")?
                        .at_open(open.checked_add(WRAP_OPEN).ok_or("expansion block offset overflow")?)
                }
            };
            let parent = match view.scope(id).map_err(|_| "invalid scope")?.parent {
                Some(p) => *modules.get(crate::index(p.0)).ok_or("missing parent scope")?,
                None => self.scope.module,
            };
            modules.push(own.unwrap_or(parent));
        }
        Ok(modules)
    }
}

impl<'d, 'n: 'd> MacroNames<'d> for BodyScopes<'n> {
    fn expansion_block(
        &self,
        expansions: blaze_zir::body::Expansions<'_>,
        call: blaze_surface::Range,
    ) -> Result<Option<ScopeItemKey>, &'static str> {
        let (mut writer, mut offset) = expansions.holding(call.start).ok_or("missing call writer")?;
        let mut expanded = self.expanded.borrow_mut();
        let count = u32::try_from(expanded.len()).map_err(|_| "expansion count exceeds u32")?;
        for j in count..=writer {
            self.append(
                &mut *expanded,
                expansions.text(j).ok_or("missing expansion text")?,
                expansions.call_at(j).ok_or("missing expansion call")?,
            )?;
        }
        // call_at requires each writer to precede its child.
        loop {
            let pos = offset.checked_add(WRAP_OPEN).ok_or("expansion offset overflow")?;
            let end = pos.checked_add(1).ok_or("expansion range overflow")?;
            if let Some(module) = expanded.get(crate::index(writer)).ok_or("missing expansion writer")?.enclosing(pos, end, 1) {
                return Ok(Some(module));
            }
            match expansions.call_at(writer).ok_or("missing parent call")? {
                CallAt::Item { .. } => return Ok(None),
                CallAt::Expansion { expansion, start } => {
                    writer = expansion;
                    offset = start;
                }
            }
        }
    }

    fn resolve<'a>(
        &self,
        path: &str,
        at: PathAt,
        kind: blaze_expand::ProcKind,
        alloc: Alloc<'a>,
    ) -> Result<Resolved<'d, 'a>, NoMacro<'a>>
    where
        'd: 'a,
    {
        let mut module = self.scope.module;
        if call_site_path(path, at.mark) {
            if let Some(block) = at.block {
                module = block;
            } else if let Some(call) = at.written {
                module = self.module_at(call.start, call.end);
            }
        }
        if module == self.scope.module {
            if let Some(held) = &self.held {
                let body: &crate::scope::OwnerScope<'d, 'n> = held;
                return body.resolve(path, at, kind, alloc);
            }
        }
        let scoped: Scoped<'d, 'n> = Scoped {
            names: self.scope.names,
            module,
            prepared: self.scope.prepared,
        };
        scoped.resolve(path, at, kind, alloc)
    }

    fn local_site(&self) -> Option<blaze_expand::DefSite> {
        self.scope.local_site()
    }
}

/// Offline `ValueNames` adapter querying `blaze_scope::resolve::Names::path` in the item's module.
struct ModuleValues<'w, 'n> {
    scoped: &'w BodyScopes<'n>,
    uses: &'w mut BlockUses<'n>,
    names: &'n Names<'n>,
    module: ScopeItemKey,
    items: &'w Map<ItemKey, IndexedItem<'n>, FixedState, Alloc<'n>>,
    variants: &'w Map<ItemKey, (ItemKey, u32, CtorKind), FixedState, Alloc<'n>>,
    ctors: &'w Map<ItemKey, CtorKind, FixedState, Alloc<'n>>,
}

impl ValueNames for ModuleValues<'_, '_> {
    fn value_name(&mut self, name: &str) -> ValueName {
        let alloc = self.scoped.alloc;
        let written = Written { kind: PathKind::Plain, segments: &[name] };
        let Ok(resolved) = self.names.path(self.module, Namespace::Values, written, alloc) else {
            return ValueName::Nothing;
        };
        if resolved.consumed != 1 {
            return ValueName::Nothing;
        }
        self.shape(resolved.def.key)
    }

    fn value_name_by_uses(
        &mut self,
        view: &ZirBodyView<'_>,
        name: &str,
        uses: &[blaze_zir::body::block_uses::BlockUse<'_>],
        locals: &[&str],
    ) -> Option<ValueName> {
        // ZIR has already cut off the search at the nearest block declaring
        // this value. Only a local item's path needs a block module here.
        let modules = if locals.is_empty() {
            None
        } else {
            let Ok(modules) = self.scoped.modules(view) else { return Some(ValueName::Need) };
            Some(modules)
        };
        let written = Written { kind: PathKind::Plain, segments: &[name] };
        let alloc = self.scoped.alloc;
        for block in uses.chunk_by(|a, b| a.depth == b.depth) {
            let mut glob = None;
            let mut ambiguous = false;
            for u in block {
                let site = match modules.as_ref() {
                    Some(m) => {
                        let Some(&site) = m.get(crate::index(u.scope.0)) else { return Some(ValueName::Need) };
                        site
                    }
                    None => self.module,
                };
                let Some(leaves) = self.uses.read(view, u.range, site) else { return Some(ValueName::Need) };
                for &(form, import) in leaves {
                    if matches!(form, UseForm::Named { types_only: true, .. } | UseForm::Named { rename: Rename::Underscore, .. }) {
                        continue;
                    }
                    let Some(import) = self.uses.expand_head(view, u.scope, modules.as_deref(), import) else {
                        return Some(ValueName::Need);
                    };
                    let Some(hit) = imported_path(self.names, &[import], Namespace::Values, written, alloc) else {
                        continue;
                    };
                    if import.name.is_some() {
                        return Some(self.shape(hit.def.key));
                    }
                    ambiguous |= glob.map_or(false, |key| key != hit.def.key);
                    glob = Some(hit.def.key);
                }
            }
            if ambiguous { return Some(ValueName::Need); }
            if let Some(key) = glob { return Some(self.shape(key)); }
        }
        None
    }
}

impl ModuleValues<'_, '_> {
    fn shape(&self, key: ScopeItemKey) -> ValueName {
        let tc_key = to_tc_key(key);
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

/// A block import keeps the declaring site and path. Resolving a use of its
/// name can then continue into an enum variant, module, or associated item.
#[derive(Clone, Copy)]
struct BlockImport<'n> {
    name: Option<Name>,
    types_only: bool,
    site: ScopeItemKey,
    kind: PathKind,
    segments: &'n [&'n str],
}

/// Lower a block use once for both ZIR pattern classification and type checking.
/// BodyRange includes the view lengths, so a growing expansion cannot reuse a
/// range from a different view.
type BlockLeaf<'n> = (UseForm<&'n str>, BlockImport<'n>);

#[derive(Clone, Copy)]
enum BlockAlias<'n> {
    Local,
    Raw(BlockImport<'n>),
    Expanded(BlockImport<'n>),
}

type BlockAliases<'n> = Map<Name, BlockAlias<'n>, FixedState, Alloc<'n>>;

fn declares_block_type(syntax: parser::SyntaxKind) -> bool {
    matches!(syntax, parser::SyntaxKind::STRUCT | parser::SyntaxKind::ENUM
        | parser::SyntaxKind::UNION | parser::SyntaxKind::TYPE_ALIAS
        | parser::SyntaxKind::TRAIT | parser::SyntaxKind::MODULE)
}

struct BlockUses<'n> {
    names: &'n Names<'n>,
    krate: &'n blaze_scope::resolve::CrateNames<'n>,
    module: ScopeItemKey,
    bump: Bump<'n>,
    cache: Map<(BodyRange, ScopeItemKey), &'n [BlockLeaf<'n>], FixedState, Alloc<'n>>,
    aliases: Map<(ScopeId, ScopeItemKey, bool, usize), BlockAliases<'n>, FixedState, Alloc<'n>>,
    outer: BlockAliases<'n>,
}

impl<'n> BlockUses<'n> {
    /// Index the entire scope before following an alias, including forward references.
    /// Pattern classification can run on a growing view without block modules.
    fn aliases_in(
        &mut self,
        view: &ZirBodyView<'_>,
        scope: ScopeId,
        modules: Option<&[ScopeItemKey]>,
    ) -> Option<&mut BlockAliases<'n>> {
        let site = match modules {
            Some(m) => *m.get(crate::index(scope.0))?,
            None => self.module,
        };
        let key = (scope, site, modules.is_some(), view.rows.len());
        if self.aliases.get(&key).is_none() {
            let mut aliases: BlockAliases<'n> = Map::new(MapOpts {
                hasher: FixedState, alloc: self.bump.alloc(), capacity: None,
            });
            for &row in view.rows(view.scope(scope).ok()?.items).ok()? {
                let local = view.local_item(row).ok()?;
                let syntax = blaze_zir::syntax_kind(local.syntax);
                if syntax == parser::SyntaxKind::USE {
                    for &(_, alias) in self.read(view, local.range, site)? {
                        if let Some(name) = alias.name {
                            aliases.entry(name).or_insert(BlockAlias::Raw(alias));
                        }
                    }
                } else if declares_block_type(syntax) {
                    let name = Name(view.name(local.name?).ok()?);
                    aliases.insert(name, BlockAlias::Local);
                }
            }
            self.aliases.insert(key, aliases);
        }
        self.aliases.get_mut(&key)
    }

    fn substitute(&self, import: BlockImport<'n>, alias: BlockImport<'n>) -> Option<BlockImport<'n>> {
        let tail = import.segments.get(1..)?;
        let segments = if tail.is_empty() {
            alias.segments
        } else {
            // A bare rename carries both namespaces. Only a complete type
            // path can qualify a tail, even when the tail names a value.
            let written = Written { kind: alias.kind, segments: alias.segments };
            let Ok(found) = self.names.path(alias.site, Namespace::Types, written, self.bump.alloc()) else {
                return None;
            };
            found.whole(alias.segments.len())?;
            let mut path = Buffer::with_capacity_in(alias.segments.len().checked_add(tail.len())?, self.bump.alloc());
            path.extend_from_slice(alias.segments);
            path.extend_from_slice(tail);
            self.bump.alloc_slice_copy(&path)
        };
        // A type-only head can qualify a value, but a bare rename cannot
        // restore a constructor excluded by a `self` import.
        let types_only = import.types_only || (tail.is_empty() && import.name.is_some() && alias.types_only);
        Some(BlockImport { name: import.name, types_only, segments, ..alias })
    }

    /// Follow plain heads at their declaration sites. Only completed expansions
    /// enter the cache, so a failed walk cannot poison a later lookup.
    fn expand_head(
        &mut self,
        view: &ZirBodyView<'_>,
        mut scope: ScopeId,
        modules: Option<&[ScopeItemKey]>,
        mut import: BlockImport<'n>,
    ) -> Option<BlockImport<'n>> {
        let alloc = self.bump.alloc();
        let mut chain: Buffer<'n, (ScopeId, ScopeId, Name, BlockImport<'n>)> = Buffer::new_in(alloc);
        let mut visiting: Set<(ScopeId, Name), FixedState, Alloc<'n>> =
            Set::new(SetOpts { hasher: FixedState, alloc, capacity: None });
        let mut at = Some(scope);
        'expand: loop {
            let mut result: Option<BlockImport<'n>> = Some(import);
            if import.kind == PathKind::Plain {
                let head = Name::of(*import.segments.first()?);
                loop {
                    let Some(id) = at else {
                        if let Some(&BlockAlias::Expanded(alias)) = self.outer.get(&head) {
                            result = Some(self.substitute(import, alias).unwrap_or(import));
                        }
                        break;
                    };
                    at = view.scope(id).ok()?.parent;
                    // A same-name import can refer to an enclosing binding.
                    if id == scope && import.name == Some(head) { continue; }
                    match self.aliases_in(view, id, modules)?.get(&head).copied() {
                        None => continue,
                        Some(BlockAlias::Local) => break,
                        Some(BlockAlias::Expanded(alias)) => {
                            let Some(path) = self.substitute(import, alias) else { continue };
                            result = Some(path);
                            break;
                        }
                        Some(BlockAlias::Raw(alias)) => {
                            if !visiting.insert((id, head)) {
                                if import.segments.len() > 1 { continue; }
                                result = None;
                                break;
                            }
                            chain.push((scope, id, head, import));
                            scope = id;
                            at = Some(id);
                            import = alias;
                            continue 'expand;
                        }
                    }
                }
            }
            while let Some((caller, id, head, parent)) = chain.pop() {
                visiting.remove(&(id, head));
                if let Some(alias) = result {
                    self.aliases_in(view, id, modules)?.insert(head, BlockAlias::Expanded(alias));
                    result = self.substitute(parent, alias);
                }
                // A bare cycle fails the rename chain. A qualifier can still
                // name an enclosing type or module beyond this candidate.
                if result.is_none() && parent.segments.len() > 1 {
                    scope = caller;
                    at = view.scope(id).ok()?.parent;
                    import = parent;
                    continue 'expand;
                }
            }
            return result;
        }
    }

    fn read(&mut self, view: &ZirBodyView<'_>, range: BodyRange, site: ScopeItemKey) -> Option<&'n [BlockLeaf<'n>]> {
        if let Some(&leaves) = self.cache.get(&(range, site)) {
            return Some(leaves);
        }
        let alloc = *self.cache.allocator();
        let text: &'n str = self.bump.alloc_str(view.text_at(range).ok()?);
        let outline = blaze_zir::file_items::outline_item(text, self.krate.edition, alloc);
        let (_, item) = outline.children(None).next()?;
        let ItemDetail::Use { tree: Some(tree) } = item.detail else { return None };
        let leaves = blaze_scope::task::use_leaves(item.text(text, tree), alloc)?;
        let marks = with alloc = alloc { view.marks_in(range) }.ok()?;
        let mut out = Buffer::with_capacity_in(leaves.len(), alloc);
        for leaf in leaves.iter() {
            let mark = leaf.segments.first()
                .and_then(|first| blaze_scope::expansion_origins::offset_in(text, first))
                .and_then(|offset| marks.as_slice().iter().find(|&&(start, _)| start == offset))
                .map(|&(_, mark)| mark);
            let (kind, taken) = blaze_scope::task::to_path_head(leaf.abs, &leaf.segments, mark, self.krate.key);
            let site = if kind == PathKind::Plain { site } else { self.module };
            let (name, types_only) = match leaf.form {
                UseForm::Named { rename, types_only } => {
                    let name = match rename {
                        Rename::Same => Some(Name::of(leaf.segments.last()?)),
                        Rename::To(alias) => Some(Name::of(alias)),
                        Rename::Underscore => None,
                    };
                    (name, types_only)
                }
                UseForm::Glob => (None, false),
            };
            let segments = self.bump.alloc_slice_copy(leaf.segments.get(taken..)?);
            out.push((leaf.form, BlockImport { site, name, types_only, kind, segments }));
        }
        let leaves: &'n [BlockLeaf<'n>] = self.bump.alloc_slice_copy(&out);
        self.cache.insert((range, site), leaves);
        Some(leaves)
    }
}

fn imported_path(
    names: &Names<'_>,
    imports: &[BlockImport<'_>],
    ns: Namespace,
    written: Written<'_, &str>,
    alloc: Alloc<'_>,
) -> Option<blaze_scope::names::Resolved> {
    if written.kind != PathKind::Plain { return None; }
    let segments = written.segments;
    let first = Name::of(*segments.first()?);
    for import in imports.iter() {
        if import.name.map_or(false, |name| name != first) { continue; }
        if import.types_only && ns == Namespace::Values && segments.len() == 1 { continue; }
        let skip = usize::from(import.name.is_some());
        let mut expanded = Buffer::with_capacity_in(import.segments.len().checked_add(segments.len())?, alloc);
        expanded.extend_from_slice(import.segments);
        expanded.extend_from_slice(segments.get(skip..)?);
        let written = Written { kind: import.kind, segments: &expanded };
        if let Ok(mut found) = names.path(import.site, ns, written, alloc) {
            // An enum glob only imports actual variants. The names walk
            // otherwise stops at the enum for an associated-item lookup.
            let consumed = found.consumed.checked_add(skip)?;
            if consumed > import.segments.len() {
                found.consumed = consumed - import.segments.len();
                return Some(found);
            }
        }
    }
    None
}

/// An expansion has its own bytes and token origins. Only its outer call
/// site is an offset in the declaring item.
#[derive(Clone, Copy)]
enum AnonSource<'n> {
    Written(blaze_surface::Range),
    Expanded {
        marks: TextMarks<'n>,
        range: blaze_surface::Range,
        call: u32,
        module: ScopeItemKey,
    },
}

fn adt_key(node: PNode) -> Option<ItemKey> {
    match node {
        PNode::Adt(key, _) => Some(key),
        PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
        | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..)
        | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..)
        | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
        | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer
        | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..)
        | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => None,
    }
}

/// Complete offline Stage-1 front-end world over resolved `Names`, lowered item heads, trait &
/// inherent impl buckets, cached checked bodies, and evaluated constants.
struct BootstrapWorld<'s, 'n> {
    locations: crate::scope::BodyLocations<'n>,
    code_crates: Buffer<'n, CodeCrate<'n>>,
    crate_extensions: Buffer<'n, edition::Extensions>,
    // Caller-site rendering must never call the coordinator's SourceTexts on a worker.
    crate_envs: Buffer<'n, Option<&'s CrateEnv<'n>>>,
    extra_envs: &'s ExtraCrateEnvs<'n>,
    bump: Bump<'n>,
    sources: &'s dyn SourceTexts<'n>,
    prepared: &'n Prepares<'n>,
    names: &'n Names<'n>,
    /// Owned tables and ZIR columns release their old storage on growth and on drop.
    /// In particular, each signature's columns can go away once its head is lowered.
    alloc: Alloc<'n>,
    items: Map<ItemKey, IndexedItem<'n>, FixedState, Alloc<'n>>,
    raw_dylibs: Map<ItemKey, Result<&'n str, &'static str>, FixedState, Alloc<'n>>,
    fn_sigs: Map<ItemKey, LoweredFnSig<'n>, FixedState, Alloc<'n>>,
    has_bounded_fn_ptrs: bool,
    callback_phase: core::cell::Cell<callbacks::Phase>,
    needs_call_metadata: bool,
    head_defaults: Map<ItemKey, Buffer<'n, Option<PTy>>, FixedState, Alloc<'n>>,
    pending_signatures: PendingHeads<'n>,
    frozen_heads: Option<HeadMap<'n>>,
    // A first check can publish facts visible to other owners, including
    // through recursive checks. Plain body-cache insertions are owner-local.
    lowering_revision: usize,
    settling_signatures: Buffer<'n, ItemKey>,
    adts: Map<ItemKey, LoweredAdt<'n>, FixedState, Alloc<'n>>,
    // Keep diagnostics for unreachable fields until their layouts are actually requested.
    field_errors: Map<(ItemKey, u32), Refused, FixedState, Alloc<'n>>,
    // Written spellings are not recoverable from type hashes. Keep raw ZIR row
    // ordinals even if a malformed field or variant was skipped by type lowering.
    field_names: Map<(ItemKey, u32, u32), &'n str, FixedState, Alloc<'n>>,
    impl_paths: Map<ItemKey, Option<&'n str>, FixedState, Alloc<'n>>,
    inherent_vis: Map<(ItemKey, Name), Visibility, FixedState, Alloc<'n>>,
    type_aliases: Map<ItemKey, LoweredTypeAlias<'n>, FixedState, Alloc<'n>>,
    predicates: Map<ItemKey, Buffer<'n, PClause>, FixedState, Alloc<'n>>,
    const_params: ConstParamIndex<'n>,
    item_attrs: Map<ItemKey, TypeAttrs, FixedState, Alloc<'n>>,
    variant_parents: Map<ItemKey, (ItemKey, u32, CtorKind), FixedState, Alloc<'n>>,
    struct_ctors: Map<ItemKey, CtorKind, FixedState, Alloc<'n>>,
    /// Maps constructor fn key (tuple struct or tuple enum variant) -> `(adt_key, variant_idx)`.
    ctor_fns: Map<ItemKey, (ItemKey, u32), FixedState, Alloc<'n>>,
    statics: Map<ItemKey, StaticItem, FixedState, Alloc<'n>>,
    darwin: bool,
    exports: Map<Symbol, ItemKey, FixedState, Alloc<'n>>,
    export_roots: Option<&'n [ItemKey]>,
    buckets: ImplBuckets<'n>,
    langs_by_name: Map<&'n str, ItemKey, FixedState, Alloc<'n>>,
    panic_langs: Map<ItemKey, (), FixedState, Alloc<'n>>,
    receivers: ReceiverItems,
    /// The selected binary's transitive link closure includes Rust's std.
    std_linked: bool,
    /// Foreign declarations of the weak panic_impl lang item in core.
    panic_declarations: Buffer<'n, ItemKey>,
    /// Rust library declarations are bound before LIR lowering so calls use
    /// the definition's ABI even when the declaration uses a different one.
    runtime_declarations: Map<ItemKey, &'n str, FixedState, Alloc<'n>>,
    runtime_definitions: Map<&'n str, ItemKey, FixedState, Alloc<'n>>,
    core_lang_items: Map<LangItem, ItemKey, FixedState, Alloc<'n>>,
    result_adt: Option<ItemKey>,
    lang_of_item: Map<ItemKey, LangItem, FixedState, Alloc<'n>>,
    tys: PortableTys<'n>,
    // Keep the large checked bodies in place when their index grows.
    checked_bodies: Map<ItemKey, &'n mut CheckedBodyEntry<'n>, FixedState, Alloc<'n>>,
    /// Active bodies currently inside `ensure_body_checked` (cycle guard against consteval
    /// re-entrancy).
    active_checking: Map<ItemKey, (), FixedState, Alloc<'n>>,
    /// The signature determines the owner. Its body supplies the hidden type.
    opaque_hidden: Map<ItemKey, (ItemKey, Option<PTy>), FixedState, Alloc<'n>>,
    /// Contiguous synthetic associated types in each trait method's return order.
    method_opaques: Map<ItemKey, (usize, usize), FixedState, Alloc<'n>>,
    const_store: ConstStore<'n>,
    /// Publish the layout tag as soon as its anonymous constant settles, even as a dependency.
    discriminant_items: Map<ItemKey, (ItemKey, u32, Option<blaze_build::layout::IntRepr>), FixedState, Alloc<'n>>,
    /// Anonymous constants retain their owner for macro resolution and file positions.
    anon_consts: Map<ItemKey, (ItemKey, AnonSource<'n>), FixedState, Alloc<'n>>,
    /// Cached generic parameter names per item for `resolve_path` (`Def::TyParam`).
    item_param_names: Map<ItemKey, Buffer<'n, (Name, u32, bool)>, FixedState, Alloc<'n>>,
    /// Cached `Self` type per impl/trait container for `resolve_path` (`Def::SelfTy`).
    container_self_ty: Map<ItemKey, PTy, FixedState, Alloc<'n>>,
    /// Active body context during `blaze_typeck::check`.
    active_owner: Option<ItemKey>,
    active_names: Map<Name, Text<'n>, FixedState, Alloc<'n>>,
    active_paths: Buffer<'n, (PathNs, Option<TextMark>, ScopeItemKey, Option<Def>)>,
    // Block declarations share one index per body, including forward references.
    enclosing_blocks: Map<ItemKey, (ItemKey, ScopeId), FixedState, Alloc<'n>>,
    block_parents: Map<ItemKey, Buffer<'n, Option<ScopeId>>, FixedState, Alloc<'n>>,
    block_values: Map<(ItemKey, u32, Name), ItemKey, FixedState, Alloc<'n>>,
    block_value_names: Map<Name, &'n str, FixedState, Alloc<'n>>,
    // A module's own scope includes its implicit prelude. Glob exports exclude it.
    module_traits: Map<(ScopeItemKey, Option<ScopeItemKey>), &'n [ItemKey], FixedState, Alloc<'n>>,
    // Each scope inherits its parent's sorted set until an import or trait adds to it.
    block_traits: Map<ItemKey, Buffer<'n, &'n [ItemKey]>, FixedState, Alloc<'n>>,
    block_imports: Map<ItemKey, Buffer<'n, &'n [BlockImport<'n>]>, FixedState, Alloc<'n>>,
}

type ConstParamIndex<'n> = Map<ItemKey, Buffer<'n, (u32, PTy)>, FixedState, Alloc<'n>>;

fn unit_variant_parent(parent: &(ItemKey, u32, CtorKind)) -> Option<(ItemKey, u32)> {
    match parent.2 {
        CtorKind::Unit => Some((parent.0, parent.1)),
        CtorKind::Tuple | CtorKind::Braces => None,
    }
}

fn const_param_ty_at(params: &ConstParamIndex<'_>, item: ItemKey, index: u32) -> Option<PTy> {
    let entries = params.get(&item)?;
    let pos = entries.binary_search_by_key(&index, |&(i, _)| i).ok()?;
    Some(entries.get(pos)?.1)
}

/// Read-only lowering context borrowing every index of `BootstrapWorld` EXCEPT `tys`, so head
/// lowering mutates `&mut self.tys` directly in O(1) without forking the type table.
struct HeadLowerCtx<'w, 'n> {
    marks: Option<TextMarks<'n>>,
    names: &'n Names<'n>,
    crate_extensions: &'w [edition::Extensions],
    items: &'w Map<ItemKey, IndexedItem<'n>, FixedState, Alloc<'n>>,
    core_lang_items: &'w Map<LangItem, ItemKey, FixedState, Alloc<'n>>,
    buckets: &'w ImplBuckets<'n>,
    variant_parents: &'w Map<ItemKey, (ItemKey, u32, CtorKind), FixedState, Alloc<'n>>,
    const_params: &'w ConstParamIndex<'n>,
    head_defaults: &'w Map<ItemKey, Buffer<'n, Option<PTy>>, FixedState, Alloc<'n>>,
    type_aliases: &'w Map<ItemKey, LoweredTypeAlias<'n>, FixedState, Alloc<'n>>,
    imports: &'n [BlockImport<'n>],
    owner: ItemKey,
    pending_signatures: &'w PendingHeads<'n>,
    missing_alias: core::cell::Cell<Option<ItemKey>>,
    const_store: &'w ConstStore<'n>,
}

// Expand the field borrows at the call site so lowering can still mutate
// tys and other disjoint fields. Each pass tracks its own missing alias.
macro_rules! head_ctx {
    ($world:ident, $marks:expr, $owner:expr, $imports:expr) => {
        HeadLowerCtx {
            marks: $marks,
            names: $world.names,
            crate_extensions: $world.crate_extensions.as_slice(),
            items: &$world.items,
            core_lang_items: &$world.core_lang_items,
            buckets: &$world.buckets,
            variant_parents: &$world.variant_parents,
            const_params: &$world.const_params,
            head_defaults: &$world.head_defaults,
            type_aliases: &$world.type_aliases,
            imports: $imports,
            owner: $owner,
            pending_signatures: &$world.pending_signatures,
            missing_alias: core::cell::Cell::new(None),
            const_store: &$world.const_store,
        }
    };
}

impl HeadLowerCtx<'_, '_> {
    /// Substitution copies a type into the consuming head. Record the
    /// dependency before losing its identity. One outstanding edge suffices
    /// because replay rediscovers the others.
    fn record_dependency(&self, item: ItemKey) {
        let mut pending = self.pending_signatures.borrow_mut();
        if item != self.owner && pending.get(&item).is_some() {
            pending.insert(self.owner, PendingHead::Dependency(item));
        }
    }
}

impl<'n> LowerContext<'n> for HeadLowerCtx<'_, 'n> {
    fn crate_extensions(&self) -> &[edition::Extensions] {
        self.crate_extensions
    }

    fn block_shadows_type(&self, _owner: ItemKey, _scope: ScopeId, _name: &str) -> bool {
        // Item parameters are closer than any block surrounding the declaration.
        false
    }

    fn local_value(&self, _owner: ItemKey, _block: ScopeId, _name: Name) -> Option<ItemKey> {
        // Signature ZIR has no body scopes.
        None
    }

    fn path(
        &self,
        _block: Option<(ItemKey, ScopeId)>,
        site: ScopeItemKey,
        ns: Namespace,
        written: Written<'_, &str>,
        alloc: Alloc<'_>,
    ) -> Result<blaze_scope::names::Resolved, blaze_scope::names::PathError> {
        if let Some(found) = imported_path(self.names, self.imports, ns, written, alloc) {
            return Ok(found);
        }
        self.names.path(site, ns, written, alloc)
    }

    fn text_marks(&self) -> Option<TextMarks<'n>> {
        self.marks
    }

    fn names(&self) -> &'n Names<'n> {
        self.names
    }

    fn items(&self) -> &Map<ItemKey, IndexedItem<'n>, FixedState, Alloc<'n>> {
        self.items
    }

    fn lang_item(&self, item: LangItem) -> Option<ItemKey> {
        lookup_lang(self.core_lang_items, self.buckets, item)
    }

    fn defer_const_param(&self, item: ItemKey, index: u32) -> bool {
        self.pending_signatures.borrow_mut().insert(self.owner, PendingHead::ConstParam(item, index));
        true
    }

    fn eval_const_bits(&self, item: ItemKey) -> Option<u128> {
        self.const_store.scalar_bits.get(&item).copied()
    }

    fn unit_variant(&self, item: ItemKey) -> Option<(ItemKey, u32)> {
        self.variant_parents.get(&item).and_then(unit_variant_parent)
    }

    fn const_param_ty(&self, item: ItemKey, index: u32) -> Option<PTy> {
        const_param_ty_at(self.const_params, item, index)
    }

    fn type_defaults(&self, item: ItemKey) -> Option<(&[Option<PTy>], Option<PTys<'_>>)> {
        let defaults = self.head_defaults.get(&item)
            .or_else(|| self.buckets.traits.get(&item).map(|t| &t.defaults))
            .or_else(|| self.type_aliases.get(&item).map(|a| &a.defaults))?;
        if defaults.iter().any(|d| d.is_some()) {
            self.record_dependency(item);
        }
        Some((defaults.as_slice(), None))
    }

    fn type_alias_body(&self, item: ItemKey) -> Option<(u32, PTy, Option<PTys<'_>>, Option<EffectSet>)> {
        let Some(a) = self.type_aliases.get(&item) else {
            if self.missing_alias.get().is_none()
                && self.items.get(&item).map_or(false, |i| i.container.is_none())
            {
                self.missing_alias.set(Some(item));
            }
            return None;
        };
        self.record_dependency(item);
        Some((a.generics, a.ty, None, a.pointer_bound))
    }

    fn trait_alias(&self, item: ItemKey) -> Option<(u32, &[PClause], Option<PTys<'_>>)> {
        let (arity, clauses) = self.buckets.trait_aliases.get(&item)?;
        Some((*arity, clauses.as_slice(), None))
    }

    fn direct_supers(&self, trait_: ItemKey) -> Option<(&[blaze_build::vtable::ObjectSuper], Option<PTys<'_>>)> {
        Some((self.buckets.traits.get(&trait_)?.object_supers.as_slice(), None))
    }

    fn assoc_type(&self, trait_: ItemKey, name: Name) -> Option<ItemKey> {
        self.buckets.assoc_items.get(&(trait_, name)).filter(|a| matches!(a.kind, AssocKind::Type)).map(|a| a.item)
    }

    fn trait_is_auto(&self, trait_: ItemKey) -> bool {
        self.buckets.trait_is_auto(trait_)
    }
}

impl BootstrapWorld<'_, '_> {
    fn block_shadows_type_in(&self, owner: ItemKey, scope: ScopeId, name: &str, alloc: Alloc<'_>) -> bool {
        // Only blocks inside this body precede its generic parameters. A full
        // module lookup would also find items inherited through the module glob.
        let Some(imports) = self.block_imports.get(&owner) else { return false };
        let Some(&visible) = imports.get(crate::index(scope.0)) else { return false };
        // index_block_imports appends the enclosing item's imports last.
        let Ok(inherited) = self.declaration_imports(owner) else { return false };
        let Some(count) = visible.len().checked_sub(inherited.len()) else { return false };
        let Some(local) = visible.get(..count) else { return false };
        let head = Written { kind: PathKind::Plain, segments: &[name] };
        imported_path(self.names, local, Namespace::Types, head, alloc).is_some()
    }
}

impl<'n> LowerContext<'n> for BootstrapWorld<'_, 'n> {
    fn crate_extensions(&self) -> &[edition::Extensions] {
        self.crate_extensions.as_slice()
    }

    fn block_shadows_type(&self, owner: ItemKey, scope: ScopeId, name: &str) -> bool {
        self.block_shadows_type_in(owner, scope, name, self.alloc)
    }

    fn local_value(&self, owner: ItemKey, block: ScopeId, name: Name) -> Option<ItemKey> {
        self.block_value(owner, block, name)
    }

    fn path(
        &self,
        block: Option<(ItemKey, ScopeId)>,
        site: ScopeItemKey,
        ns: Namespace,
        written: Written<'_, &str>,
        alloc: Alloc<'_>,
    ) -> Result<blaze_scope::names::Resolved, blaze_scope::names::PathError> {
        if let Some((owner, scope)) = block {
            if let Some(imports) = self.block_imports.get(&owner).and_then(|sets| sets.get(crate::index(scope.0))) {
                if let Some(found) = imported_path(self.names, imports, ns, written, alloc) {
                    return Ok(found);
                }
            }
        }
        self.names.path(site, ns, written, alloc)
    }

    fn unit_variant(&self, item: ItemKey) -> Option<(ItemKey, u32)> {
        self.variant_parents.get(&item).and_then(unit_variant_parent)
    }

    fn const_param_ty(&self, item: ItemKey, index: u32) -> Option<PTy> {
        const_param_ty_at(&self.const_params, item, index)
    }

    fn type_defaults(&self, item: ItemKey) -> Option<(&[Option<PTy>], Option<PTys<'_>>)> {
        let defaults = self.head_defaults.get(&item)
            .or_else(|| self.buckets.traits.get(&item).map(|t| &t.defaults))
            .or_else(|| self.type_aliases.get(&item).map(|a| &a.defaults))?;
        Some((defaults.as_slice(), Some(self.tys.view())))
    }

    fn names(&self) -> &'n Names<'n> {
        self.names
    }

    fn items(&self) -> &Map<ItemKey, IndexedItem<'n>, FixedState, Alloc<'n>> {
        &self.items
    }

    fn lang_item(&self, item: LangItem) -> Option<ItemKey> {
        self.lang_item_raw(item)
    }

    fn defer_const_param(&self, _: ItemKey, _: u32) -> bool {
        // All declarations have been indexed by the time bodies are checked.
        false
    }

    fn eval_const_bits(&self, item: ItemKey) -> Option<u128> {
        self.const_store.scalar_bits.get(&item).copied()
    }

    fn body_types(&self) -> Option<PTys<'_>> {
        Some(self.tys.view())
    }

    fn type_alias_body(&self, item: ItemKey) -> Option<(u32, PTy, Option<PTys<'_>>, Option<EffectSet>)> {
        let a = self.type_aliases.get(&item)?;
        Some((a.generics, a.ty, Some(self.tys.view()), a.pointer_bound))
    }

    fn trait_alias(&self, item: ItemKey) -> Option<(u32, &[PClause], Option<PTys<'_>>)> {
        let (arity, clauses) = self.buckets.trait_aliases.get(&item)?;
        Some((*arity, clauses.as_slice(), Some(self.tys.view())))
    }

    fn direct_supers(&self, trait_: ItemKey) -> Option<(&[blaze_build::vtable::ObjectSuper], Option<PTys<'_>>)> {
        Some((self.buckets.traits.get(&trait_)?.object_supers.as_slice(), Some(self.tys.view())))
    }

    fn assoc_type(&self, trait_: ItemKey, name: Name) -> Option<ItemKey> {
        self.buckets.assoc_items.get(&(trait_, name)).filter(|a| matches!(a.kind, AssocKind::Type)).map(|a| a.item)
    }

    fn trait_is_auto(&self, trait_: ItemKey) -> bool {
        self.buckets.trait_is_auto(trait_)
    }
}

/// A missing digest poisons only roots that actually reach this crate.
struct CodeCrate<'a> {
    key: ContentId,
    digest: Option<ContentId>,
    links: Buffer<'a, usize>,
    // Local path fingerprints guard later body reads. They never enter a key.
    data: Map<ContentId, ContentId, FixedState, Alloc<'a>>,
    deferred: blaze_consteval::code_id::DeferredReads<'a>,
    reflected: core::sync::atomic::AtomicBool,
    unlisted: core::sync::atomic::AtomicBool,
}

impl<'a> CodeCrate<'a> {
    fn new(key: ContentId, alloc: Alloc<'a>) -> Self {
        Self {
            key, digest: None, links: Buffer::new_in(alloc),
            data: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            deferred: blaze_consteval::code_id::DeferredReads::new(alloc),
            reflected: core::sync::atomic::AtomicBool::new(false),
            unlisted: core::sync::atomic::AtomicBool::new(false),
        }
    }
}

/// The same file number and written path the body host receives. The file
/// index is local to this compilation and never enters a persisted digest.
fn include_site(file: u32, written: &str) -> ContentId {
    let mut h = blaze_ids::Hasher::new("blaze-bootstrap include site 1");
    h.update(&file.to_le_bytes()).part(written.as_bytes());
    h.finish()
}

/// Each unit's source already covers mutually recursive items. Visit each
/// unit once, including cycles through implicitly linked runtime crates.
fn reachable_code<'a>(
    units: &[CodeCrate<'_>],
    mut pending: Buffer<'a, usize>,
    alloc: Alloc<'a>,
    failed_unit: &core::cell::Cell<Option<usize>>,
) -> Option<Buffer<'a, (ContentId, ContentId)>> {
    let mut seen = Buffer::from_elem_in(false, units.len(), alloc);
    let mut rows = Buffer::new_in(alloc);
    let mut deferred = blaze_consteval::code_id::DeferredReads::new(alloc);
    while let Some(k) = pending.pop() {
        let unit = units.get(k)?;
        let visited = seen.get_mut(k)?;
        if *visited {
            continue;
        }
        *visited = true;
        let Some(digest) = unit.digest else {
            failed_unit.set(Some(k));
            return None;
        };
        rows.push((unit.key, digest));
        deferred.merge(&unit.deferred)?;
        unit.reflected.store(true, core::sync::atomic::Ordering::SeqCst);
        if unit.unlisted.load(core::sync::atomic::Ordering::SeqCst) {
            failed_unit.set(Some(k));
            return None;
        }
        pending.extend_from_slice(&unit.links);
    }
    deferred.complete()?;
    Some(rows)
}

#[cfg(test)]
#[test]
fn reflected_closure_tracks_shared_cycles_but_symbols_stay_local() {
    let arena = blaze_own::HeapArena::new();
    let alloc = arena.alloc();
    let unit = |tag: u8, links: &[usize]| {
        let mut unit = CodeCrate::new(ContentId([tag; 32]), alloc);
        unit.digest = Some(ContentId([tag + 10; 32]));
        unit.links.extend_from_slice(links);
        unit
    };
    let mut units = [unit(1, &[2]), unit(2, &[2, 4]), unit(3, &[3]), unit(4, &[2]), unit(5, &[])];
    let failed_unit = core::cell::Cell::new(None);
    let reflect = |graph: &[CodeCrate<'_>], root: usize| {
        let mut rows = reachable_code(graph, Buffer::from_slice_in(&[root], alloc), alloc, &failed_unit)?;
        blaze_consteval::code_id::closure(ItemKey(7), "fn root() {}", graph[root].key, &mut rows, alloc)
    };
    let names = crate::must_some(reflect(&units, 0), "reflect names");
    let emit = crate::must_some(reflect(&units, 1), "reflect emitted code");
    assert_ne!(names, item_symbol_id(ItemKey(7)));
    units[4].digest = Some(ContentId([25; 32]));
    assert_eq!(reflect(&units, 0), Some(names));
    let changed = crate::must_some(reflect(&units, 1), "reflect changed code");
    assert_ne!(changed, emit);
    units[3].digest = Some(ContentId([30; 32]));
    assert_ne!(crate::must_some(reflect(&units, 0), "reflect updated names"), names);
    assert_ne!(crate::must_some(reflect(&units, 1), "reflect updated code"), changed);
    units[3].digest = None;
    assert_eq!(reflect(&units, 0), None);
    assert_eq!(failed_unit.take(), Some(3));
    assert_eq!(reflect(&units, 1), None);
    assert_eq!(failed_unit.take(), Some(3));
    units[3].digest = Some(ContentId([30; 32]));
    units[4].unlisted.store(true, core::sync::atomic::Ordering::SeqCst);
    assert!(reflect(&units, 0).is_some());
    assert_eq!(failed_unit.get(), None);
    assert_eq!(reflect(&units, 1), None);
    assert_eq!(failed_unit.take(), Some(4));
    crate::must_some(units[0].deferred.body(["load", "!", "(", ")"].into_iter()), "record deferred body");
    crate::must_some(units[2].deferred.alias("read_file", "load"), "record deferred alias");
    let tokens = ["include_bytes", "!", "(", "$", "path", ")"];
    crate::must_some(units[3].deferred.template("read_file", tokens.into_iter()), "record deferred template");
    assert_eq!(reflect(&units, 0), None);
    assert_eq!(failed_unit.get(), None);
}

fn blocking_code_note<'a, 'n>(
    c: &'a blaze_scope::resolve::CrateNames<'n>,
) -> Option<&'a blaze_scope::resolve::NamesNote<'n>> {
    use blaze_scope::resolve::{MadeNote, NamesNote};
    for note in c.notes.iter() {
        match note {
            NamesNote::Made { note: MadeNote::CfgOff, .. }
            // Missing implicit externs are checked against the actual prelude
            // in linked_crates. A dependency may supply the name itself.
            | NamesNote::ExternDropped { .. }
            | NamesNote::Expand { note: blaze_scope::resolve::ExpandNote::Diagnostic { .. }, .. } => {}
            NamesNote::Made { .. } | NamesNote::Expand { .. }
            | NamesNote::DeclsRecord { .. } | NamesNote::Root(_) | NamesNote::Lower(_)
            | NamesNote::PreludeImportOutsideRoot { .. } => return Some(note),
        }
    }
    None
}

/// The offline solver has already digested each complete file (including
/// bodies, const and static initializers, impls and type definitions) and
/// macro output. Keep those digests independent of the demand-driven
/// checked-body cache. A partially filled cache cannot prove reachability.
fn crate_code_inputs<'n>(
    c: &blaze_scope::resolve::CrateNames<'n>,
    env: &CrateEnv<'_>,
    extra_envs: &ExtraCrateEnvs<'n>,
    k: usize,
    sources: &dyn SourceTexts<'n>,
    locations: &crate::scope::BodyLocations<'_>,
    code: &mut CodeCrate<'_>,
) -> Option<blaze_consteval::code_id::CrateInputs> {
    use blaze_consteval::code_id::MacroInput;
    use blaze_scope::resolve::Found;
    use blaze_scope::task::MacroBody;
    use blaze_surface::ProcKind;
    if !c.tree.notes.is_empty() || !c.bodies.is_empty() || c.tree.modules.first()?.key != c.root {
        return None;
    }
    for module in c.tree.modules.iter() {
        c.files.get(crate::index(module.file))?;
        c.decls.get(&module.key)?;
        c.done.get(&module.key)?;
    }
    for module in c.made.values() {
        c.outline_at(module.at)?;
    }
    if blocking_code_note(c).is_some() {
        return None;
    }
    let mut inputs = blaze_consteval::code_id::CrateInputs::new(c.key.0, c.cfg.atoms())?;
    inputs.edition(c.edition.byte());
    if let Some(blaze) = c.implicit.std.blaze_edition() {
        inputs.environment("blaze-edition", blaze.manifest());
    }
    inputs.environment("crate", c.name);
    inputs.environment("prelude", c.implicit.prelude.module());
    if let Some(runner) = c.proc_key {
        inputs.external("proc-macro runner", runner.0);
    }
    let environment = inputs.environment_inventory(env.vars(), env.unknown());
    for &(name, value) in extra_envs.vars_of(k)? {
        inputs.environment(name, value);
    }
    for file in c.files.iter() {
        inputs.digested_file(file.package.as_str(), file.id);
    }
    let arena = blaze_own::HeapArena::new();
    let mut expansions: Buffer<'_, (ContentId, ContentId)> =
        Buffer::try_with_capacity_in(c.expansions.len(), arena.alloc()).ok()?;
    for (&call, expansion) in c.expansions.iter() {
        if expansion.refusal.is_some() {
            return None;
        }
        if let Some(made) = expansion.made {
            let output = blaze_scope::expansion_origins::code_identity(made)?;
            expansions.push((call.0, output));
        }
    }
    inputs.expansions(&mut expansions, arena.alloc())?;
    let deferred = &mut code.deferred;
    let edition = blaze_zir::parser_edition(c.edition);
    for mac in c.tables.macros.values() {
        match mac.body {
            MacroBody::Rules(text) | MacroBody::Macro2 { body: text, .. } => {
                if !mac.body.accepts_fn_like(c.edition, arena.alloc()) {
                    continue;
                }
                let lexed = parser::LexedStr::new(edition, text);
                let tokens = (0..lexed.len()).filter(|&i| !lexed.kind(i).is_trivia()).map(|i| lexed.text(i));
                deferred.template(mac.name, tokens)?;
            }
            MacroBody::Proc { kind: ProcKind::FnLike, .. } => deferred.opaque(mac.name)?,
            MacroBody::Proc { kind: ProcKind::Attr | ProcKind::Derive, .. }
            | MacroBody::BuiltinFn(_) | MacroBody::BuiltinDerive { .. } | MacroBody::BuiltinOther(_) => {}
        }
    }
    for decls in c.decls.values().map(|(_, decls)| decls.as_ref())
        .chain(c.made.values().map(|module| module.decls.as_ref()))
        .chain(c.expansions.values().filter_map(|expansion| expansion.decls()))
    {
        for import in decls.uses.iter() {
            if let UseForm::Named { rename: Rename::To(alias), types_only: false } = import.leaf {
                // A bare module root (`use crate as tc;`) cannot rename a macro.
                if let Some(&name) = import.path.segments.last() {
                    deferred.alias(name, alias)?;
                } else {
                    match import.path.kind {
                        PathKind::Plain | PathKind::Abs | PathKind::Super(0) => return None,
                        PathKind::Crate | PathKind::SelfMod | PathKind::Super(_) | PathKind::DollarCrate(_) => {}
                    }
                }
            }
        }
    }
    // Scope does not read every expression-level include until lowering.
    // Scan active items (including generated ones), never comments, disabled
    // test modules or unexpanded macro templates. Canonicalize by item key.
    let mut reads: Buffer<'_, (ContentId, ContentId)> = Buffer::new_in(arena.alloc());
    let mut requests = |text: &str| {
        let lexed = parser::LexedStr::new(edition, text);
        let tokens = || (0..lexed.len()).filter(|&i| !lexed.kind(i).is_trivia()).map(|i| lexed.text(i));
        deferred.body_with_environment(tokens(), environment)?;
        blaze_consteval::code_id::macro_inputs(tokens(), arena.alloc())
    };
    let mut checked_sources: Map<ContentId, (), FixedState, Alloc<'_>> =
        Map::new(MapOpts { hasher: FixedState, alloc: arena.alloc(), capacity: None });
    let mut scan = |key: ScopeItemKey, text: &str, at: At| -> Option<()> {
        if !text.contains('!') && !text.contains("include") {
            return Some(());
        }
        let mut hash = blaze_ids::Hasher::new("blaze-bootstrap body includes 1");
        let mut any = false;
        for read in requests(text)?.iter() {
            let written = match read {
                MacroInput::Env(_) => continue,
                MacroInput::Source(path) | MacroInput::Include(path) => path.as_str(),
            };
            let file = match locations.source_at(at)? {
                At::File(index) => index,
                At::Expansion(call) => c.tables.calls.get(&call)?.loc.file,
            };
            let from = c.files.get(crate::index(file))?;
            let path = blaze_scope::included::included_file(
                env.read_folder(), Some(env.seen()), from.path, written, arena.alloc(),
            )?;
            let local = include_site(file, written);
            let source = matches!(read, MacroInput::Source(_));
            let cached = code.data.get(&local).filter(|_| !source || checked_sources.contains_key(&local));
            let digest = if let Some(&digest) = cached {
                digest
            } else {
                let Found::Known(bytes) = sources.source_data(k, from.path, path.as_str()) else {
                    return None;
                };
                if source {
                    if !requests(core::str::from_utf8(bytes).ok()?)?.is_empty() {
                        return None;
                    }
                    checked_sources.insert(local, ());
                }
                // Recorder::include in blaze-expand records exactly this digest.
                let digest = ContentId::of("blaze v2 expand included file 1", bytes);
                if code.data.insert(local, digest).map_or(false, |old| old != digest) {
                    return None;
                }
                digest
            };
            hash.part(from.package.as_str().as_bytes()).part(written.as_bytes()).id(&digest);
            any = true;
        }
        if any {
            reads.push((key.0, hash.finish()));
        }
        Some(())
    };
    for (item, at) in c.tables.texts.values() {
        let detail = c.outline_at(*at)?.1.items().get(item.item.at())?.detail;
        if matches!(detail, ItemDetail::Mod { .. } | ItemDetail::MacroRules { .. }
            | ItemDetail::MacroDef | ItemDetail::MacroCall { .. } | ItemDetail::Use { .. })
        {
            continue;
        }
        scan(item.key, item.text, *at)?;
        if let Some(members) = c.tables.members.get(&item.key) {
            for member in members.iter() {
                if let Some(call) = member.written_by {
                    scan(member.key, member.text, At::Expansion(call))?;
                }
            }
        }
    }
    inputs.expansions(&mut reads, arena.alloc())?;
    Some(inputs)
}

/// Restrict lang items and impls to the selected binary's link graph. In particular
/// a proc macro's target has its own copy of the sysroot.
fn linked_crates<'a>(
    names: &Names<'a>,
    locations: &mut crate::scope::BodyLocations<'a>,
    crates: &UnitCrates<'_>,
    sources: &dyn SourceTexts<'a>,
    extra_envs: &ExtraCrateEnvs<'a>,
    root: usize,
    alloc: Alloc<'a>,
) -> Result<(Buffer<'a, bool>, Buffer<'a, CodeCrate<'a>>), BootstrapError<'a>> {
    let mut linked = Buffer::new_in(alloc);
    linked.resize(names.crates().len(), false);
    let mut code = Buffer::with_capacity_in(linked.len(), alloc);
    for c in names.crates().iter() {
        code.push(CodeCrate::new(c.key.0, alloc));
    }
    if crates.crates.len() != linked.len() {
        return Err(BootstrapError::Front(fmt_msg(format_args!("crate input and name counts differ"), alloc)));
    }
    if root >= linked.len() {
        return Err(BootstrapError::Front(fmt_msg(
            format_args!("no binary crate at index {root}"), alloc,
        )));
    }
    let mut visited = Buffer::from_elem_in(false, linked.len(), alloc);
    // Each list starts with edges the binary really links. Only reflection
    // follows the remaining nameable (possibly deferred) sysroot edges.
    let mut runtime_edges = Buffer::from_elem_in(0usize, linked.len(), alloc);
    let mut pending = Buffer::new_in(alloc);
    let missing = |k: usize| BootstrapError::Front(fmt_msg(
        format_args!("missing linked crate {k}"), alloc,
    ));
    pending.push(root);
    while let Some(k) = pending.pop() {
        let c = *names.crates().get(k).ok_or_else(|| missing(k))?;
        let seen = visited.get_mut(k).ok_or_else(|| missing(k))?;
        if *seen {
            continue;
        }
        *seen = true;
        let current = code.get_mut(k).ok_or_else(|| missing(k))?;
        locations.index_files(c)?;
        let mut inputs = sources.crate_env(k)
            .and_then(|env| crate_code_inputs(c, env, extra_envs, k, sources, locations, current));
        // std requests a panic runtime implicitly. Match Adts::panic and
        // include the selected runtime's own dependency closure as well.
        if crates.sysroot.std.map_or(false, |id| id.index() == k) {
            let toolchain = crates.crates.get(..crates.toolchain).ok_or_else(|| BootstrapError::Front(fmt_msg(
                format_args!("invalid toolchain crate count {}", crates.toolchain), alloc,
            )))?;
            for (id, unit) in toolchain.iter().enumerate() {
                if unit.name == "panic_abort" {
                    current.links.push(id);
                    if let Some(h) = &mut inputs {
                        h.external("panic_abort", names.krate(id).key.0);
                    }
                }
            }
        }
        let graph = names.graph();
        let Some(unit) = graph.crates().get(k) else {
            return Err(BootstrapError::Front(fmt_msg(
                format_args!("missing crate graph entry for {}", c.name), alloc,
            )));
        };
        if unit.name != c.name || unit.edition != c.edition || unit.implicit != c.implicit {
            inputs = None;
        }
        let id = u32::try_from(k).map_err(|_| BootstrapError::Front(fmt_msg(
            format_args!("crate index exceeds u32 for {}", c.name), alloc,
        )))?;
        let externs = graph.externs(blaze_scope::graph::CrateId(id), c.root_attrs);
        for (left, right) in externs.deps.iter().zip(externs.deps.iter().skip(1)) {
            if left.name == right.name {
                return Err(BootstrapError::Front(fmt_msg(
                    format_args!("duplicate extern name `{}` in {}", left.name, c.name), alloc,
                )));
            }
        }
        let mut wanted: Map<&str, (), FixedState, Alloc<'_>> =
            Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
        let dependency = |index: usize| names.crates().get(index).copied().ok_or_else(|| {
            BootstrapError::Front(fmt_msg(format_args!("missing dependency {index} of {}", c.name), alloc))
        });
        for dep in externs.prelude.iter() {
            wanted.insert(dep.name, ());
            if let Some(h) = &mut inputs {
                h.external(dep.name, dependency(dep.krate.index())?.key.0);
            }
        }
        for missing in externs.dropped.iter() {
            if missing.why == blaze_scope::graph::ExternGone::NotInGraph
                && !wanted.contains_key(&missing.name)
            {
                inputs = None;
            }
        }
        if let Some(h) = &mut inputs {
            h.environment("externs", "nameable");
        }
        for decls in c.decls.values().map(|(_, decls)| decls.as_ref())
            .chain(c.made.values().map(|module| module.decls.as_ref()))
            .chain(c.expansions.values().filter_map(|expansion| expansion.decls()))
        {
            for decl in decls.extern_crates.iter() {
                if let blaze_surface::ExternTarget::Dep(name) = &decl.target {
                    wanted.insert(*name, ());
                }
            }
        }
        // Externs are sorted by the name visible in this crate. Rebinding
        // an alias changes the input even if the reachable set is unchanged.
        let mut unresolved = wanted.len();
        for dep in externs.deps.iter() {
            let target = dependency(dep.krate.index())?;
            if let Some(h) = &mut inputs {
                h.external(dep.name, target.key.0);
            }
            if wanted.contains_key(&dep.name) {
                unresolved = unresolved.checked_sub(1).ok_or_else(|| BootstrapError::Front(fmt_msg(
                    format_args!("duplicate dependency {} of {}", dep.name, c.name), alloc,
                )))?;
                current.links.push(dep.krate.index());
            }
        }
        *runtime_edges.get_mut(k).ok_or_else(|| missing(k))? = current.links.len();
        for dep in externs.deps.iter() {
            if !wanted.contains_key(&dep.name) {
                current.links.push(dep.krate.index());
            }
        }
        if unresolved == 0 {
            current.digest = inputs.and_then(blaze_consteval::code_id::CrateInputs::finish);
        }
        pending.extend_from_slice(&current.links);
    }
    // Proc-macro implementations and their dependencies affect reflection,
    // but their host-side lang items must never enter the binary's tables.
    pending.push(root);
    while let Some(k) = pending.pop() {
        let is_linked = linked.get_mut(k).ok_or_else(|| missing(k))?;
        if *is_linked || names.krate(k).implicit.proc_macro {
            continue;
        }
        *is_linked = true;
        let count = *runtime_edges.get(k).ok_or_else(|| missing(k))?;
        let unit = code.get(k).ok_or_else(|| missing(k))?;
        pending.extend_from_slice(unit.links.get(..count).ok_or_else(|| BootstrapError::Front(fmt_msg(
            format_args!("invalid runtime edge count {count} for crate {k}"), alloc,
        )))?);
    }
    Ok((linked, code))
}

fn lookup_lang(
    items: &Map<LangItem, ItemKey, FixedState, Alloc<'_>>,
    buckets: &ImplBuckets<'_>,
    item: LangItem,
) -> Option<ItemKey> {
    if let Some((parent, name)) = item.assoc_type() {
        let key = *items.get(&parent)?;
        return buckets.assoc_items.get(&(key, Name::of(name))).map(|a| a.item);
    }
    items.get(&item).copied()
}

impl<'s, 'n> BootstrapWorld<'s, 'n> {
    fn reflected_definition(&self, item: ItemKey) -> Option<&IndexedItem<'n>> {
        let info = self.items.get(&item)?;
        (self.fn_sigs.get(&item)?.has_body && info.foreign_abi.is_none()).then_some(info)
    }

    fn reflected_id(
        &self,
        item: ItemKey,
        dependencies: &[ItemKey],
        alloc: Alloc<'_>,
        failed_unit: &core::cell::Cell<Option<usize>>,
    ) -> Option<ContentId> {
        let info = self.reflected_definition(item)?;
        // Use the function's defining crate as the root, never the binary
        // that asked for its identity. Every linked unit is expanded once.
        let mut pending = Buffer::new_in(alloc);
        pending.push(info.krate);
        // A concrete type can supply an impl in a crate downstream of
        // the generic function. Synthetic owners point back at real items.
        for &key in dependencies {
            let owner = if let Some(&(owner, _)) = self.opaque_hidden.get(&key) {
                owner
            } else if let Some(&(adt, _)) = self.ctor_fns.get(&key) {
                adt
            } else if let Some(&(owner, _)) = self.anon_consts.get(&key) {
                owner
            } else {
                key
            };
            pending.push(self.items.get(&owner)?.krate);
        }
        let mut rows = reachable_code(&self.code_crates, pending, alloc, failed_unit)?;
        blaze_consteval::code_id::closure(
            item, info.text, self.names.krate(info.krate).key.0, &mut rows, alloc,
        )
    }

    // Move the index, including its backing storage, out of the borrow cell for
    // selection queries. No declaration can settle during the scoped dispatch.
    fn freeze_heads(&mut self) -> Option<()> {
        if self.frozen_heads.is_some() { return None; }
        let empty = Map::new(MapOpts { hasher: FixedState, alloc: self.alloc, capacity: None });
        self.frozen_heads = Some(core::mem::replace(self.pending_signatures.get_mut(), empty));
        Some(())
    }

    fn thaw_heads(&mut self) -> Option<()> {
        *self.pending_signatures.get_mut() = self.frozen_heads.take()?;
        Some(())
    }

    /// Only explicit raw imports bind individual symbols to a DLL.
    fn foreign_name(&self, item: ItemKey, symbol: &'n str) -> Result<&'n str, BootstrapError<'n>> {
        let Some(&declaration) = self.raw_dylibs.get(&item) else { return Ok(symbol) };
        let invalid = |why: &str| BootstrapError::Front(fmt_msg(
            format_args!("raw-dylib import `{symbol}`: {why}"), self.alloc,
        ));
        let dll = blaze_scope::attr_values::raw_dylib_name(declaration, self.bump).map_err(invalid)?;
        if symbol.is_empty() {
            return Err(invalid("expected a nonempty symbol"));
        }
        let qualified = fmt_msg(format_args!("{dll}!{symbol}"), self.alloc);
        Ok(self.bump.alloc_str(qualified.as_str()))
    }

    fn build(
        names: &'n Names<'n>,
        crates: &'n UnitCrates<'n>,
        bin_krate: usize,
        sources: &'s dyn SourceTexts<'n>,
        extra_envs: &'s ExtraCrateEnvs<'n>,
        bump: Bump<'n>,
        alloc: Alloc<'n>,
    ) -> Result<Self, BootstrapError<'n>> {
        let mut locations = crate::scope::BodyLocations::new(names);
        let (linked, code_crates) = linked_crates(
            names, &mut locations, crates, sources, extra_envs, bin_krate, alloc,
        )?;
        Self::from_linked(names, bin_krate, sources, extra_envs, bump, alloc, locations, &linked, code_crates)
    }

    fn from_linked(
        names: &'n Names<'n>,
        bin_krate: usize,
        sources: &'s dyn SourceTexts<'n>,
        extra_envs: &'s ExtraCrateEnvs<'n>,
        bump: Bump<'n>,
        alloc: Alloc<'n>,
        mut locations: crate::scope::BodyLocations<'n>,
        linked: &[bool],
        code_crates: Buffer<'n, CodeCrate<'n>>,
    ) -> Result<Self, BootstrapError<'n>> {
        let sysroot = names.graph().sysroot();
        let mut items = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(4096) });
        let mut raw_dylibs = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(64) });
        let mut langs_by_name = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(128) });
        let mut panic_langs = Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
        let mut panic_declarations = Buffer::new_in(alloc);
        let mut core_lang_items = Map::new(MapOpts {
            hasher: FixedState, alloc, capacity: Some(LangItem::ALL.len()),
        });
        let mut lang_of_item = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(128) });
        let mut variant_parents = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(1024) });
        let mut struct_ctors = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(512) });

        // Pass 1 includes file and expansion rows from the pinned libraries.
        let is_linked = |k: usize| linked.get(k).copied().ok_or_else(|| BootstrapError::Front(fmt_msg(
            format_args!("missing link status for crate {k}"), alloc,
        )));
        let mut crate_extensions = Buffer::with_capacity_in(names.crates().len(), alloc);
        let mut crate_envs = Buffer::with_capacity_in(names.crates().len(), alloc);
        let mut needs_call_metadata = false;
        for (k, c) in names.crates().iter().enumerate() {
            let include = is_linked(k)?;
            crate_envs.push(if include { sources.crate_env(k) } else { None });
            let mut extensions = c.implicit.std.default_extensions();
            if let Some(root) = c.files.first() {
                extensions = edition::default_extensions_for_path(root.path, extensions)
                    .with(blaze_zir::detect_blaze_extensions(root.text));
            }
            crate_extensions.push(extensions);
            if !include {
                continue;
            }
            needs_call_metadata |= c.implicit.std.blaze_edition().is_some();
            for lang in c.tables.langs.iter() {
                let key = to_tc_key(lang.key);
                if matches!(
                    lang.name,
                    "panic" | "panic_fmt" | "const_panic_fmt" | "panic_display" | "panic_str_2015"
                        | "panic_nounwind" | "panic_explicit" | "panic_bounds_check"
                        | "panic_misaligned_pointer_dereference"
                ) || lang.name.starts_with("panic_const_") {
                    panic_langs.insert(key, ());
                }
                // The builder calls this hook "drop_in_place". The pinned core marks
                // the compiler-generated helper, not its public raw-pointer wrapper.
                let name = if lang.name == "drop_glue" { "drop_in_place" } else { lang.name };
                if let Some(first) = langs_by_name.insert(name, key).filter(|&first| first != key) {
                    return Err(BootstrapError::Front(fmt_msg(
                        format_args!(
                            "duplicate lang item `{}` in `{}` ({:032x} and {:032x})",
                            lang.name, c.name, first.0, key.0,
                        ),
                        alloc,
                    )));
                }
            }

            // Foreign declaration validation reports the first malformed item.
            // Sort references so this is independent of the text table's layout.
            let item_arena = blaze_own::HeapArena::new();
            let mut declarations: Buffer<'_, &(blaze_scope::task::ItemText<'_>, At)> =
                Buffer::with_capacity_in(c.tables.texts.len(), item_arena.alloc());
            for declaration in c.tables.texts.values() {
                declarations.push(declaration);
            }
            declarations.sort_unstable_by_key(|row| row.0.key);
            for &declaration in declarations.iter() {
                let it = &declaration.0;
                let origin = declaration.1;
                let scope_key = it.key;
                let Some((text, outline)) = names.outline_at(k, origin) else {
                    continue;
                };
                let row = outline.items().get(it.item.at()).ok_or_else(|| BootstrapError::Front(fmt_msg(
                    format_args!("missing outline row for {}::{:?}", c.name, it.name), alloc,
                )))?;
                let detail = row.detail;
                if matches!(detail, ItemDetail::Fn { .. } | ItemDetail::Static { .. } | ItemDetail::Const { .. }) {
                    locations.index(k, scope_key, scope_key, it.text);
                }
                let tc_key = to_tc_key(scope_key);
                // A declaration emitted by a macro inherits its caller's extern
                // block. Follow the source outlines without serializing records.
                let mut foreign_abi = None;
                if matches!(detail, ItemDetail::Fn { .. } | ItemDetail::Static { .. } | ItemDetail::TypeAlias) {
                    let mut at = origin;
                    let mut idx = it.item;
                    let malformed = || BootstrapError::Front(fmt_msg(
                        format_args!("invalid foreign declaration {}::{:?}", c.name, it.name), alloc,
                    ));
                    for depth in 0..=c.expansions.len() {
                        let (whole, tree) = names.outline_at(k, at).ok_or_else(malformed)?;
                        if let Some(parent) = tree.items().get(idx.at()).ok_or_else(malformed)?.parent {
                            let block = tree.items().get(parent.at()).ok_or_else(malformed)?;
                            if let ItemDetail::ExternBlock { abi } = block.detail {
                                if let Some(dll) = blaze_scope::task::item_attrs(&c.cfg, tree, block, whole, alloc).raw_dylib {
                                    raw_dylibs.insert(tc_key, dll);
                                }
                                let written = abi.map_or("", |range| block.text(whole, range));
                                foreign_abi = Some(extern_block_abi(written, c.edition, alloc).ok_or_else(|| {
                                    BootstrapError::Front(fmt_msg(format_args!(
                                        "invalid ABI {written:?} for {}::{:?}", c.name, it.name,
                                    ), alloc))
                                })?);
                            }
                            break;
                        }
                        let At::Expansion(call) = at else { break };
                        let Some(src) = c.tables.calls.get(&call).and_then(|s| s.place) else { break };
                        let Some(next) = src.text else { break };
                        if depth == c.expansions.len() { return Err(malformed()); }
                        at = next;
                        idx = src.item;
                    }
                }
                // A weak foreign declaration is a use, not a duplicate definition.
                // Keep its signature for checking and bind its call at monomorphization.
                if matches!(detail, ItemDetail::Fn { .. }) && foreign_abi.is_some()
                    && blaze_scope::task::item_attrs(&c.cfg, outline, row, text, alloc).lang
                        == Some("panic_impl")
                {
                    panic_declarations.push(tc_key);
                }
                items.insert(
                    tc_key,
                    IndexedItem {
                        scope_key,
                        krate: k,
                        module: it.module,
                        detail,
                        foreign_abi,
                        name: it.name,
                        text: it.text,
                        container: None,
                        written_by: None,
                        local_marks: None,
                        local_location: None,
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
                            foreign_abi: None,
                            name: None,
                            text,
                            container: None,
                            written_by: None,
                            local_marks: None,
                            local_location: None,
                        },
                    );
                }
            }

            for (&owner_scope_key, member_list) in c.tables.members.iter() {
                let owner_tc = to_tc_key(owner_scope_key);
                let owner_mod = items
                    .get(&owner_tc)
                    .map_or(names.root(k), |o| o.module);
                for (i, member) in member_list.iter().enumerate() {
                    locations.index_member(k, owner_scope_key, member_list, i, member);
                    let m_tc = to_tc_key(member.key);
                    items.insert(
                        m_tc,
                        IndexedItem {
                            scope_key: member.key,
                            krate: k,
                            module: owner_mod,
                            detail: member.detail,
                            foreign_abi: None,
                            name: member.name,
                            text: member.text,
                            container: Some(owner_tc),
                            written_by: member.written_by,
                            local_marks: None,
                            local_location: None,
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
                        (enum_tc, u32::try_from(vi).map_err(|_| BootstrapError::Front(fmt_msg(
                            format_args!("variant index {vi} exceeds u32 in {enum_tc:?}"), alloc,
                        )))?, kind),
                    );
                }
            }

            for &ctor_scope_key in c.tables.ctors.keys() {
                struct_ctors.insert(to_tc_key(ctor_scope_key), CtorKind::Unit);
            }
        }

        // Build both directions from one exhaustive mapping. Explicit lang declarations
        // take precedence over the diagnostic-item paths in the pinned core.
        for &item in LangItem::ALL.iter() {
            if let Some(&key) = lang_item_attr_name(item).and_then(|name| langs_by_name.get(name)) {
                core_lang_items.insert(item, key);
                lang_of_item.insert(key, item);
            }
        }
        let linked_core = match sysroot.core {
            Some(core) if is_linked(core.index())? => Some(core),
            Some(_) | None => None,
        };
        if let Some(core) = linked_core {
            let root = names.root(core.index());
            for &(item, segments) in CORE_LANG_PATHS {
                if core_lang_items.get(&item).is_some() {
                    continue;
                }
                let (ns, kind) = if item == LangItem::MemForget {
                    (Namespace::Values, DefKind::Other)
                } else {
                    (Namespace::Types, DefKind::Trait)
                };
                let path = Written { kind: PathKind::Crate, segments };
                let Ok(answer) = names.path(root, ns, path, alloc) else { continue };
                if let Some(def) = answer.whole(segments.len()).filter(|def| def.kind == kind) {
                    let key = to_tc_key(def.key);
                    core_lang_items.insert(item, key);
                    lang_of_item.insert(key, item);
                }
            }
        }

        let library_type = |root: ScopeItemKey, segments: &[&str]| -> Result<Option<ItemKey>, BootstrapError<'n>> {
            let path = Written { kind: PathKind::Crate, segments };
            match names.path(root, Namespace::Types, path, alloc) {
                Ok(answer) => Ok(answer.whole(segments.len()).map(|def| to_tc_key(def.key))),
                Err(err) if err.why == blaze_scope::names::Why::NotFound => Ok(None),
                Err(err) => Err(BootstrapError::Front(fmt_msg(
                    format_args!("resolving library type {segments:?}: {err}"), alloc,
                ))),
            }
        };
        // Result has no constructor lang item. Resolve its identity once in the linked core.
        let result_adt = match linked_core {
            Some(core) => library_type(names.root(core.index()), &["result", "Result"])?,
            None => None,
        };
        let mut receivers = ReceiverItems {
            pin: langs_by_name.get("pin").copied(),
            owned_box: langs_by_name.get("owned_box").copied(),
            ..ReceiverItems::default()
        };
        if let Some(library) = sysroot.alloc {
            if is_linked(library.index())? {
                let root = names.root(library.index());
                receivers.rc = library_type(root, &["rc", "Rc"])?;
                receivers.arc = library_type(root, &["sync", "Arc"])?;
                receivers.global_alloc = library_type(root, &["alloc", "Global"])?;
            }
        }

        let mut world = Self {
            locations,
            code_crates,
            crate_extensions,
            crate_envs,
            extra_envs,
            bump,
            sources,
            prepared: Prepares::new_in(bump),
            names,
            alloc,
            items,
            raw_dylibs,
            fn_sigs: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(2048) }),
            has_bounded_fn_ptrs: false,
            callback_phase: core::cell::Cell::new(callbacks::Phase::Exact),
            needs_call_metadata,
            head_defaults: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(128) }),
            settling_signatures: Buffer::new_in(alloc),
            frozen_heads: None,
            lowering_revision: 0,
            pending_signatures: core::cell::RefCell::new(Map::new(MapOpts {
                hasher: FixedState, alloc, capacity: Some(32),
            })),
            adts: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(1024) }),
            field_errors: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(16) }),
            field_names: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(1024) }),
            impl_paths: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(512) }),
            inherent_vis: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            type_aliases: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(512) }),
            predicates: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(2048) }),
            const_params: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(1024) }),
            item_attrs: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(2048) }),
            variant_parents,
            struct_ctors,
            ctor_fns: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(512) }),
            statics: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(128) }),
            darwin: names.krate(bin_krate).cfg.atoms().binary_search(&("target_os", Some("macos"))).is_ok(),
            exports: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            export_roots: None,
            buckets: ImplBuckets::new_in(alloc),
            langs_by_name,
            panic_langs,
            receivers,
            std_linked: match crates.sysroot.std {
                Some(id) => is_linked(id.index())?,
                None => false,
            },
            panic_declarations,
            runtime_declarations: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(16) }),
            runtime_definitions: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(16) }),
            core_lang_items,
            result_adt,
            lang_of_item,
            tys: PortableTys::new_in(alloc),
            checked_bodies: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(512) }),
            active_checking: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(32) }),
            opaque_hidden: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(128) }),
            method_opaques: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(128) }),
            const_store: ConstStore::new_in(alloc),
            discriminant_items: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            anon_consts: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(256) }),
            item_param_names: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(2048) }),
            container_self_ty: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(1024) }),
            active_owner: None,
            active_names: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(256) }),
            active_paths: Buffer::new_in(alloc),
            enclosing_blocks: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            block_parents: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            block_values: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            block_value_names: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            module_traits: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            block_traits: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            block_imports: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
        };

        // Partition top-level item keys deterministically by kind so every pass runs in
        // topological dependency order:
        //   Pass 2: Type aliases
        //   Pass 3: Traits (+ trait members)
        //   Pass 4: ADTs (structs, enums, unions) + tuple constructors
        //   Pass 5: Impls (+ impl members) + finalize impl buckets
        //   Pass 6: Top-level fns, statics, consts
        let mut trait_keys = Buffer::new_in(alloc);
        let mut alias_keys = Buffer::new_in(alloc);
        let mut adt_keys = Buffer::new_in(alloc);
        let mut impl_keys = Buffer::new_in(alloc);
        let mut fn_keys = Buffer::new_in(alloc);
        let mut static_keys = Buffer::new_in(alloc);
        let mut const_keys = Buffer::new_in(alloc);

        for (&tc_key, info) in world.items.iter() {
            if info.container.is_some() {
                continue;
            }
            match info.detail {
                ItemDetail::Trait | ItemDetail::TraitAlias => trait_keys.push(tc_key),
                ItemDetail::TypeAlias => alias_keys.push(tc_key),
                ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union => adt_keys.push(tc_key),
                ItemDetail::Impl => impl_keys.push(tc_key),
                ItemDetail::Fn { .. } => fn_keys.push(tc_key),
                ItemDetail::Static { .. } => static_keys.push(tc_key),
                ItemDetail::Const { .. } => const_keys.push(tc_key),
                ItemDetail::Mod { .. }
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

        // Index declared defaults before any field can refer to a later ADT.
        // These signatures span the defaults and members passes only.
        let heads = blaze_own::HeapArena::new();
        let mut adt_heads = Buffer::with_capacity_in(adt_keys.len(), heads.alloc());
        for &key in adt_keys.iter() {
            let info = world.indexed_item(key)?;
            let (zir, marks) = world.signature(info, heads.alloc())?;
            let view = zir.view();
            if !view.cfg_out() {
                let scope = world.head_parameters(key, info, &view, marks)?;
                adt_heads.push(Some((key, zir, marks, scope)));
            }
        }

        // A supertrait can use defaults from a later declaration, including
        // cyclic references such as Try: FromResidual<<Self as Try>::Residual>.
        let mut trait_heads = Buffer::with_capacity_in(trait_keys.len(), heads.alloc());
        let mut trait_alias_heads = Buffer::new_in(heads.alloc());
        for &key in trait_keys.iter() {
            let info = world.indexed_item(key)?;
            let (zir, marks) = world.signature(info, heads.alloc())?;
            if !zir.view().cfg_out() {
                let scope = world.head_parameters(key, info, &zir.view(), marks)?;
                if info.detail == ItemDetail::TraitAlias {
                    trait_alias_heads.push(Some((key, zir, marks, scope)));
                    continue;
                }
                let flags = *zir.view().head.get(head::FLAGS).ok_or_else(|| BootstrapError::Front(fmt_msg(
                    format_args!("missing trait flags for {key:?}"), alloc,
                )))?;
                if flags & sig::AUTO != 0 {
                    world.buckets.auto_traits.insert(key, ());
                }
                for &member in world.collect_member_keys(info.krate, info.scope_key).iter() {
                    let Some(m) = world.items.get(&member) else { continue };
                    if !matches!(m.detail, ItemDetail::TypeAlias) { continue; }
                    if let Some(name) = m.name {
                        world.buckets.insert_assoc(key, member, Name::of(name), AssocKind::Type, None)?;
                    }
                }
                trait_heads.push(Some((key, zir, marks, scope)));
            }
        }
        // Follow alias dependencies before interning the referring alias.
        // Sorting by item key alone can leave a type alias in an ADT slot.
        let alias_arena = blaze_own::HeapArena::new();
        let mut pending = Buffer::new_in(alias_arena.alloc());
        let mut visiting: Map<ItemKey, (), FixedState, Alloc<'_>> = Map::new(MapOpts {
            hasher: FixedState, alloc: alias_arena.alloc(), capacity: Some(alias_keys.len()),
        });
        for &tc_key in alias_keys.iter() {
            visiting.insert(tc_key, ());
            pending.push(tc_key);
            while let Some(&key) = pending.last() {
                if world.type_aliases.get(&key).is_some() {
                    visiting.remove(&key);
                    pending.pop();
                    continue;
                }
                let info = world.indexed_item(key)?;
                if let Some(dep) = world.lower_type_alias_head(key, info)? {
                    if visiting.insert(dep, ()).is_some() {
                        return Err(BootstrapError::Front(fmt_msg(
                            format_args!("recursive type alias in {:?}", info.name), alloc,
                        )));
                    }
                    pending.push(dep);
                } else {
                    visiting.remove(&key);
                    pending.pop();
                    if !pending.is_empty() && world.type_aliases.get(&key).is_none() {
                        return Err(BootstrapError::Front(fmt_msg(
                            format_args!("cannot expand alias {:?}", info.name), alloc,
                        )));
                    }
                }
            }
        }

        // Resolve trait alias predicates before lowering any use in an ordinary
        // trait. An alias itself has no members or nominal trait definition.
        for row in trait_alias_heads.iter_mut() {
            let (key, zir, marks, scope) = row.take().ok_or_else(|| BootstrapError::Front(fmt_msg(
                format_args!("missing unprocessed trait alias"), alloc,
            )))?;
            let info = world.indexed_item(key)?;
            world.lower_trait_head(key, info, zir.view(), marks, scope)?;
        }
        // A member may name a type inherited through a later trait. Index the
        // declaration names and all supertrait edges before lowering members.
        let mut member_scopes = Buffer::with_capacity_in(trait_heads.len(), heads.alloc());
        for row in trait_heads.iter_mut() {
            let (tc_key, zir, marks, scope) = row.take().ok_or_else(|| BootstrapError::Front(fmt_msg(
                format_args!("missing unprocessed trait"), alloc,
            )))?;
            let info = world.indexed_item(tc_key)?;
            let scope = world.lower_trait_head(tc_key, info, zir.view(), marks, scope)?;
            member_scopes.push(Some((tc_key, scope)));
        }
        for row in member_scopes.iter_mut() {
            let (tc_key, scope) = row.take().ok_or_else(|| BootstrapError::Front(fmt_msg(
                format_args!("missing unprocessed trait members"), alloc,
            )))?;
            world.lower_trait_members(tc_key, scope)?;
        }
        drop((member_scopes, trait_heads, trait_alias_heads));

        // Pass 4: ADTs (structs, enums, unions).
        for row in adt_heads.iter_mut() {
            let (tc_key, zir, marks, mut scope) = row.take().ok_or_else(|| BootstrapError::Front(fmt_msg(
                format_args!("missing unprocessed ADT"), alloc,
            )))?;
            let info = world.indexed_item(tc_key)?;
            world.lower_adt_head(tc_key, info, zir.view(), marks, &mut scope)?;
        }

        drop(adt_heads);
        drop(heads);

        // Pass 5: Trait and inherent impls + their associated types, fns, and consts.
        for &tc_key in impl_keys.iter() {
            let info = world.indexed_item(tc_key)?;
            world.lower_impl_head(tc_key, info)?;
        }
        world.buckets.finalize();

        // Pass 6: Top-level functions, statics, and constants.
        for &tc_key in fn_keys.iter() {
            let info = world.indexed_item(tc_key)?;
            let mut scope = ParamScope::empty(alloc);
            world.lower_fn_head(tc_key, info, &mut scope, &[])?;
        }
        for &tc_key in static_keys.iter() {
            let info = world.indexed_item(tc_key)?;
            world.lower_static_head(tc_key, info)?;
        }
        for &tc_key in const_keys.iter() {
            let info = world.indexed_item(tc_key)?;
            let mut scope = ParamScope::empty(alloc);
            world.lower_const_head(tc_key, info, &mut scope, &[])?;
        }

        Ok(world)
    }

    fn indexed_item(&self, key: ItemKey) -> Result<IndexedItem<'n>, BootstrapError<'n>> {
        self.items.get(&key).copied().ok_or_else(|| BootstrapError::Front(fmt_msg(
            format_args!("missing indexed declaration {key:?}"), self.alloc,
        )))
    }

    fn lang_item_raw(&self, item: LangItem) -> Option<ItemKey> {
        lookup_lang(&self.core_lang_items, &self.buckets, item)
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
        if scope.entries().is_empty() {
            return;
        }
        let mut names = Buffer::with_capacity_in(scope.entries().len(), self.alloc);
        for e in scope.entries().iter() {
            names.push((e.name, e.index, e.is_const));
        }
        self.item_param_names.insert(item, names);
    }

    fn item_context(&self, info: IndexedItem<'n>) -> ItemContext {
        match info.container.and_then(|key| self.items.get(&key)) {
            Some(owner) if owner.detail == ItemDetail::Trait => ItemContext::Trait,
            Some(_) | None => ItemContext::TopLevel,
        }
    }

    fn item_extensions(&self, info: IndexedItem<'n>) -> Result<edition::Extensions, BootstrapError<'n>> {
        self.extensions_for(info.krate, Some(self.item_owner(info)?)).ok_or_else(|| BootstrapError::Front(fmt_msg(
            format_args!("missing language extensions for crate {}", info.krate), self.alloc,
        )))
    }

    /// Parse heads and bodies with the same grammar and cfg. Signature ZIR keeps
    /// slices of the original text, so type resolution can read their token marks.
    fn signature<'z>(
        &self,
        info: IndexedItem<'n>,
        output: Alloc<'z>,
    ) -> Result<(blaze_zir::body::ZirBody<'z, 'n>, Option<TextMarks<'n>>), BootstrapError<'n>> {
        let extensions = self.item_extensions(info)?;
        let scratch = blaze_own::HeapArena::new();
        let zir = lower_signature_in_context_with_extensions_and_scratch(
            info.text,
            self.names.edition(info.krate),
            self.item_context(info),
            extensions,
            &mut self.crate_cfg(info.krate),
            output,
            scratch.alloc(),
        )
        .map_err(|need| {
            BootstrapError::Front(fmt_msg(
                format_args!(
                    "unresolved cfg atoms in signature of {}::{:?} at {:?}",
                    self.names.krate(info.krate).name, info.name, need.atoms,
                ),
                self.alloc,
            ))
        })?;
        Ok((zir, self.text_marks_for(info)?))
    }

    fn object_trait(&self, key: ItemKey) -> Option<blaze_build::vtable::ObjectTrait<'_>> {
        self.buckets.object_trait(key, self.tys.view())
    }

    fn lower_trait_head(
        &mut self,
        tc_key: ItemKey,
        info: IndexedItem<'n>,
        view: ZirBodyView<'_>,
        marks: Option<TextMarks<'n>>,
        mut scope: ParamScope<'n>,
    ) -> Result<ParamScope<'n>, BootstrapError<'n>> {
        let flags_bits = *view.head.get(head::FLAGS).ok_or_else(|| BootstrapError::Front(fmt_msg(
            format_args!("missing trait flags for {tc_key:?}"), self.alloc,
        )))?;
        scope.const_container = crate::lower::ConstContainer::read(
            &view, flags_bits, blaze_zir::parser_edition(self.names.edition(info.krate)), self.bump,
        ).map_err(|why| BootstrapError::Front(fmt_msg(
            format_args!("const trait stability for {tc_key:?}: {why:?}"), self.alloc,
        )))?;
        let trait_flags = parse_trait_flags(&view, flags_bits).map_err(|why| BootstrapError::Front(fmt_msg(
            format_args!("trait attributes for {tc_key:?}: {why:?}"), self.alloc,
        )))?;
        let lang = self.lang_of_item.get(&tc_key).copied();

        let self_ty = scope.self_ty.ok_or_else(|| BootstrapError::Front(fmt_msg(
            format_args!("missing Self for {tc_key:?}"), self.alloc,
        )))?;
        let (supertraits, preds) = {
            let ctx = head_ctx!(self, marks, tc_key, &[]);
            let mut supertraits = Buffer::new_in(self.alloc);
            let bounds = lower_supertraits(
                &view,
                self_ty,
                info.module,
                &ctx,
                &mut scope,
                &mut self.tys,
                &mut supertraits,
                self.alloc,
            );

            let mut preds = Buffer::new_in(self.alloc);
            preds.extend_from_slice(&supertraits);
            let predicates = lower_predicates(
                &view,
                tc_key,
                info.module,
                &ctx,
                &mut scope,
                &mut self.tys,
                &mut preds,
                self.alloc,
            );
            if info.detail == ItemDetail::TraitAlias {
                for result in [bounds, predicates] {
                    result.map_err(|why| BootstrapError::Front(fmt_msg(
                        format_args!("trait alias {:?}: {why:?}", info.name), self.alloc,
                    )))?;
                }
            }
            // A direct `where Self: Base` is also a supertrait edge. Self
            // is Param(0) here, so exclude bounds on other parameters and projections.
            for &clause in preds.iter().skip(supertraits.len()) {
                if let PClause::Trait { args, .. } = clause {
                    if ArgsAfterSelf::split(self.tys.view(), args, self_ty).is_ok()
                        && !supertraits.contains(&clause)
                    {
                        supertraits.push(clause);
                    }
                }
            }
            (supertraits, preds)
        };

        self.defer_signature_const(tc_key, &scope)?;
        let generics = scope.total_count();
        if info.detail == ItemDetail::TraitAlias {
            self.buckets.trait_aliases.insert(tc_key, (generics, preds));
            return Ok(scope);
        }
        self.container_self_ty.insert(tc_key, self_ty);
        self.record_param_names(tc_key, &scope);

        let mut object_supers = Buffer::new_in(self.alloc);
        for &clause in supertraits.iter() {
            // A nested bound on an associated type is not an edge from Self.
            if let PClause::Trait { trait_, args } = clause {
                if let Ok(rest) = ArgsAfterSelf::split(self.tys.view(), args, self_ty) {
                    object_supers.push(blaze_build::vtable::ObjectSuper { trait_, args: rest.list() });
                }
            }
        }

        let mut const_params = Buffer::with_capacity_in(scope.const_params.len(), self.alloc);
        const_params.extend_from_slice(&scope.const_params);
        let mut stored_preds = Buffer::with_capacity_in(preds.len(), self.alloc);
        stored_preds.extend_from_slice(&preds);
        self.predicates.insert(tc_key, stored_preds);
        let defaults = self.head_defaults.remove(&tc_key).ok_or_else(|| BootstrapError::Front(fmt_msg(
            format_args!("missing defaults for {tc_key:?}"), self.alloc,
        )))?;
        self.buckets.insert_trait(
            tc_key,
            info.scope_key,
            LoweredTraitDef {
                generics,
                flags: trait_flags,
                lang,
                supertraits,
                assoc_types: Buffer::new_in(self.alloc),
                members: Buffer::new_in(self.alloc),
                object_methods: Buffer::new_in(self.alloc),
                object_supers,
                object_shape: None,
                defaults,
                predicates: preds,
                const_params,
            },
        )?;
        Ok(scope)
    }

    fn lower_trait_members(
        &mut self,
        tc_key: ItemKey,
        scope: ParamScope<'n>,
    ) -> Result<(), BootstrapError<'n>> {
        let info = self.indexed_item(tc_key)?;
        let generics = scope.total_count();
        let lang = self.lang_of_item.get(&tc_key).copied();
        // Lower trait's associated types, methods, and associated constants.
        // A default body can call other members through its implicit Self: Trait
        // assumption. Keep it out of the trait's own supertrait requirements.
        let mut member_preds = Buffer::new_in(self.alloc);
        let predicates = self.predicates.get(&tc_key).ok_or_else(|| BootstrapError::Front(fmt_msg(
            format_args!("missing trait predicates for {tc_key:?}"), self.alloc,
        )))?;
        member_preds.extend_from_slice(predicates);
        // The default for a trait's Self is one step below Sized. It belongs
        // in the members' environment and must not add a vtable supertrait.
        let sized_trait = self.lang_item_raw(LangItem::Sized);
        if let (Some(sized), Some(meta)) = (sized_trait, self.lang_item_raw(LangItem::MetaSized)) {
            let pointee = self.lang_item_raw(LangItem::PointeeSized);
            let self_ty = scope.self_ty.ok_or_else(|| BootstrapError::Front(fmt_msg(
                format_args!("missing Self for {tc_key:?}"), self.alloc,
            )))?;
            let self_args = self.tys.intern_list(&[self_ty]).map_err(|e| BootstrapError::Front(
                fmt_msg(format_args!("trait Self sizedness: {e:?}"), self.alloc),
            ))?;
            let mut stated = tc_key == sized || tc_key == meta || Some(tc_key) == pointee;
            for &clause in member_preds.iter() {
                if let PClause::Trait { trait_, args } = clause {
                    if args == self_args
                        && (trait_ == sized || trait_ == meta || Some(trait_) == pointee) {
                        stated = true;
                        break;
                    }
                }
            }
            if !stated {
                member_preds.push(PClause::Trait { trait_: meta, args: self_args });
            }
        }
        let mut identity = Buffer::with_capacity_in(crate::index(generics), self.alloc);
        for i in 0..generics {
            let node = scope.identity_param(i);
            identity.push(self.tys.intern(node).map_err(|e| BootstrapError::Front(
                fmt_msg(format_args!("trait parameter {i}: {e:?}"), self.alloc),
            ))?);
        }
        let args = self.tys.intern_list(&identity).map_err(|e| BootstrapError::Front(
            fmt_msg(format_args!("trait identity: {e:?}"), self.alloc),
        ))?;
        member_preds.push(PClause::Trait { trait_: tc_key, args });
        let mut assoc_types = Buffer::new_in(self.alloc);
        let mut member_facts = Buffer::new_in(self.alloc);
        let mut object_methods = Buffer::new_in(self.alloc);
        let member_keys = self.collect_member_keys(info.krate, info.scope_key);

        for &m_tc in member_keys.iter() {
            let Some(&m_info) = self.items.get(&m_tc) else {
                continue;
            };
            let m_name = Name::of(m_info.name.unwrap_or(""));
            match m_info.detail {
                ItemDetail::TypeAlias => {
                    let mut own_gat_params = 0u32;
                    let mut has_any_generics = false;
                    let mut default_ty = None;
                    {
                        let signature = blaze_own::HeapArena::new();
                        let (m_zir, marks) = self.signature(m_info, signature.alloc())?;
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
                            {
                                let mut m_scope = ParamScope::child_of(&scope, self.alloc);
                                m_scope.signature_owner = Some(m_tc);
                                let ctx = head_ctx!(self, marks, tc_key, &[]);
                                collect_generic_params(
                                    &m_view,
                                    m_info.module,
                                    &ctx,
                                    &mut m_scope,
                                    &mut self.tys,
                                    self.alloc,
                                )
                                .map_err(|why| BootstrapError::Front(fmt_msg(
                                    format_args!("associated type parameters for {m_tc:?}: {why:?}"), self.alloc,
                                )))?;
                                let bounds = crate::lower::lower_assoc_bounds(
                                    &m_view, m_info.module, &ctx, &mut m_scope, tc_key,
                                    m_name, m_tc, &mut self.tys, self.alloc,
                                ).map_err(|why| BootstrapError::Front(fmt_msg(
                                    format_args!("associated type bounds of {:?}: {why:?}", m_info.name),
                                    self.alloc,
                                )))?;
                                self.predicates.insert(m_tc, bounds);
                                if let Some(tid) = m_view.head_opt(head::TY) {
                                    m_scope.begin_pointer_bounds();
                                    if let Ok(dt) = lower_component(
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
                                    finish_pointer_bounds(&mut m_scope, m_tc, self.alloc)?;
                                }
                                self.defer_signature_const(m_tc, &m_scope)?;
                                self.const_params.insert(m_tc, m_scope.const_params);
                            }
                        }
                    }
                    assoc_types.push(AssocTyDef { name: m_name, item: m_tc, default: default_ty });
                    member_facts.push(MemberFacts {
                        name: m_name,
                        shape: MemberShape::Type { generic: has_any_generics },
                    });
                    self.buckets.insert_assoc_generics(
                        tc_key,
                        m_name,
                        AssocGenerics { parent: generics, own: own_gat_params },
                    );
                }
                ItemDetail::Fn { .. } => {
                    // Signature replay can change or remove this method's range.
                    self.method_opaques.remove(&m_tc);
                    let mut m_scope = ParamScope::child_of(&scope, self.alloc);
                    m_scope.const_container = scope.const_container;
                    if let Some((self_param, receiver, m_flags)) =
                        self.lower_fn_head(m_tc, m_info, &mut m_scope, &member_preds)?
                    {
                        self.buckets.insert_assoc(
                            tc_key,
                            m_tc,
                            m_name,
                            AssocKind::Fn { self_param },
                            None,
                        )?;
                        // Only opaques placed in the output become associated
                        // types. An opaque inside another's bounds has no
                        // corresponding position in the impl signature.
                        let method = self.fn_sigs.get(&m_tc).ok_or_else(|| BootstrapError::Front(fmt_msg(
                            format_args!("missing trait method {m_tc:?}"), self.alloc,
                        )))?;
                        if !m_scope.return_bounds.is_empty() {
                            // rpitit_opaques appends directly to a blaze-build output vector.
                            let mut placed = blaze_own::Vec::new_in(self.alloc);
                            blaze_build::instance::rpitit_opaques(
                                self.tys.view(), method.output, &mut placed, self.alloc,
                            ).map_err(|why| BootstrapError::Front(fmt_msg(
                                format_args!("trait method {m_tc:?} return type: {why}"), self.alloc,
                            )))?;
                            let start = assoc_types.len();
                            for (item, ty, _) in placed {
                                if !m_scope.return_bounds.iter().any(|&(key, _)| key == item) {
                                    continue;
                                }
                                let name = blaze_build::instance::rpitit_name(item);
                                let default = method.has_body.then_some(ty);
                                assoc_types.push(AssocTyDef { name, item, default });
                                self.buckets.insert_assoc(tc_key, item, name, AssocKind::Type, None)?;
                                self.buckets.insert_assoc_generics(tc_key, name, AssocGenerics {
                                    parent: generics, own: method.own_count,
                                });
                            }
                            if start != assoc_types.len() {
                                self.method_opaques.insert(m_tc, (start, assoc_types.len()));
                            }
                        }
                        let m_clauses = self.predicates.get(&m_tc).map(|v| v.as_slice()).unwrap_or(&[]);
                        let facts = trait_fn_member_facts(
                            m_name,
                            receiver,
                            method.own_count,
                            m_flags,
                            !m_scope.return_bounds.is_empty(),
                            method.inputs.as_slice(),
                            method.output,
                            m_clauses,
                            sized_trait,
                            self.tys.view(),
                        );
                        object_methods.push(crate::buckets::object_method(m_tc, &facts, lang));
                        member_facts.push(facts);
                    }
                }
                ItemDetail::Const { .. } => {
                    let mut m_scope = ParamScope::child_of(&scope, self.alloc);
                    self.lower_const_head(m_tc, m_info, &mut m_scope, &member_preds)?;
                    self.buckets.insert_assoc(tc_key, m_tc, m_name, AssocKind::Const, None)?;
                    member_facts.push(MemberFacts { name: m_name, shape: MemberShape::Const });
                }
                ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union | ItemDetail::Trait
                | ItemDetail::TraitAlias | ItemDetail::Impl | ItemDetail::Static { .. } | ItemDetail::Mod { .. }
                | ItemDetail::Use { .. } | ItemDetail::ExternCrate { .. } | ItemDetail::ExternBlock { .. }
                | ItemDetail::MacroRules { .. } | ItemDetail::MacroDef | ItemDetail::MacroCall { .. }
                | ItemDetail::Variant { .. } | ItemDetail::Field { .. } | ItemDetail::Error
                | ItemDetail::Unhandled { .. } => {}
            }
        }

        let row = self.buckets.traits.get_mut(&tc_key).ok_or_else(|| BootstrapError::Front(fmt_msg(
            format_args!("missing trait head for {tc_key:?}"), self.alloc,
        )))?;
        row.assoc_types = assoc_types;
        row.members = member_facts;
        row.object_methods = object_methods;
        Ok(())
    }

    fn lower_type_alias_head(
        &mut self,
        tc_key: ItemKey,
        info: IndexedItem<'n>,
    ) -> Result<Option<ItemKey>, BootstrapError<'n>> {
        let signature = blaze_own::HeapArena::new();
        let (zir, marks) = self.signature(info, signature.alloc())?;
        let view = zir.view();
        if view.cfg_out() {
            return Ok(None);
        }
        let mut scope = ParamScope::empty(self.alloc);
        scope.signature_owner = Some(tc_key);
        scope.begin_pointer_bounds();
        let (defaults, ty) = if info.foreign_abi.is_some() {
            // The outline classifies `extern { type T; }` as an alias with no RHS.
            // Give both signature expansion and body lookup the same nominal
            // foreign type. Its pointers are thin and it has no ADT definition.
            let ty = self.tys.intern(PNode::Foreign(tc_key)).map_err(|why| {
                BootstrapError::Front(fmt_msg(
                    format_args!("foreign type {:?}: {why:?}", info.name), self.alloc,
                ))
            })?;
            (Buffer::<Option<PTy>>::new_in(self.alloc), ty)
        } else {
            let Some(tid) = view.head_opt(head::TY) else {
                return Ok(None);
            };
            let ctx = head_ctx!(self, marks, tc_key, &[]);
            collect_generic_params(&view, info.module, &ctx, &mut scope, &mut self.tys, self.alloc)
                .map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("alias parameters for {tc_key:?}: {why:?}"), self.alloc,
                )))?;
            let defaults =
                lower_generic_defaults(&view, info.module, &ctx, &mut scope, &mut self.tys, self.alloc)
                    .map_err(|why| BootstrapError::Front(fmt_msg(
                        format_args!("alias defaults for {tc_key:?}: {why:?}"), self.alloc,
                    )))?;
            // Shorthand projections in the RHS (such as T::Residual) use
            // the alias parameters’ bounds, not those of the call site.
            let mut bounds = Buffer::new_in(self.alloc);
            lower_predicates(&view, tc_key, info.module, &ctx, &mut scope, &mut self.tys, &mut bounds, self.alloc)
                .map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("alias bounds of {:?}: {why:?}", info.name), self.alloc,
                )))?;
            // Like a return type, the alias owns a distinct opaque per written
            // `impl Trait`. Its defining body is named separately by define_opaque.
            scope.return_owner = Some(tc_key);
            let lowered = lower_type_ref(
                &view, TypeId(tid), info.module, &ctx, &mut scope, None, &mut self.tys, self.alloc,
            );
            finish_pointer_bounds(&mut scope, tc_key, self.alloc)?;
            let Ok(ty) = lowered else {
                return Ok(None);
            };
            if let Some(missing) = ctx.missing_alias.get() {
                return Ok(Some(missing));
            }
            (defaults, ty)
        };
        self.defer_signature_const(tc_key, &scope)?;
        let generics = scope.total_count();
        let mut opaques = Buffer::with_capacity_in(scope.return_bounds.len(), self.alloc);
        for (opaque, bounds) in scope.return_bounds.iter_mut() {
            self.predicates.insert(*opaque, core::mem::replace(bounds, Buffer::new_in(self.alloc)));
            opaques.push(*opaque);
        }
        let pointer_bound = scope.alias_pointer_bound(&view, self.tys.view(), ty, &defaults)
            .map_err(|why| BootstrapError::Front(fmt_msg(
                format_args!("alias pointer bound for {tc_key:?}: {why:?}"), self.alloc,
            )))?;
        if pointer_bound.is_some() {
            self.enable_call_metadata()?;
        }
        self.type_aliases.insert(
            tc_key,
            LoweredTypeAlias { generics, defaults, ty, opaques, pointer_bound },
        );
        // Alias::method() allocates fresh arguments before substituting the
        // alias body. An array length must receive a const variable here.
        self.const_params.insert(tc_key, scope.const_params);
        Ok(None)
    }

    fn head_parameters(
        &mut self,
        tc_key: ItemKey,
        info: IndexedItem<'n>,
        view: &ZirBodyView<'_>,
        marks: Option<TextMarks<'n>>,
    ) -> Result<ParamScope<'n>, BootstrapError<'n>> {
        let mut scope = ParamScope::empty(self.alloc);
        scope.signature_owner = Some(tc_key);
        if matches!(info.detail, ItemDetail::Trait | ItemDetail::TraitAlias) {
            scope.push_trait_self(tc_key, &mut self.tys).map_err(|e| {
                BootstrapError::Front(fmt_msg(format_args!("trait Self: {e:?}"), self.alloc))
            })?;
        }
        let (defaults, missing) = {
            let ctx = head_ctx!(self, marks, tc_key, &[]);
            collect_generic_params(view, info.module, &ctx, &mut scope, &mut self.tys, self.alloc)
                .map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("generic parameters for {tc_key:?}: {why:?}"), self.alloc,
                )))?;
            let defaults = lower_generic_defaults(view, info.module, &ctx, &mut scope, &mut self.tys, self.alloc)
                .map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("generic defaults of {:?}: {why:?}", info.name), self.alloc,
                )))?;
            (defaults, ctx.missing_alias.get())
        };
        // Defaults are indexed before aliases and can be copied by later
        // heads before the declaration's fields or members are lowered.
        if let Some(alias) = missing {
            if self.settling_signatures.contains(&tc_key) {
                return Err(BootstrapError::Front(fmt_msg(
                    format_args!("missing default alias {alias:?} in {:?}", info.name), self.alloc,
                )));
            }
            self.pending_signatures.get_mut().insert(tc_key, PendingHead::Dependency(alias));
        }
        self.defer_signature_const(tc_key, &scope)?;
        // Alias arguments need their declared sort before ADT fields and
        // trait members are lowered. A bare name may denote a type or a const.
        if !scope.const_params.is_empty() {
            let mut params = Buffer::with_capacity_in(scope.const_params.len(), self.alloc);
            params.extend_from_slice(&scope.const_params);
            self.const_params.insert(tc_key, params);
        }
        if info.detail == ItemDetail::Trait || defaults.iter().any(|d| d.is_some()) {
            self.head_defaults.insert(tc_key, defaults);
        }
        Ok(scope)
    }

    fn advance_lowering_revision(&mut self) -> Result<(), BootstrapError<'n>> {
        self.lowering_revision = self.lowering_revision.checked_add(1).ok_or_else(|| BootstrapError::Front(fmt_msg(
            format_args!("body lowering revision overflow"), self.alloc,
        )))?;
        Ok(())
    }

    fn register_anon_const(
        &mut self,
        tc_key: ItemKey,
        owner: ItemKey,
        source: AnonSource<'n>,
        output: PTy,
        parent_count: u32,
    ) -> Result<(), BootstrapError<'n>> {
        self.advance_lowering_revision()?;
        self.anon_consts.insert(tc_key, (owner, source));
        let mut attrs = TypeAttrs::default();
        attrs.0 |= TypeAttrs::CONST_BODY | TypeAttrs::CONST_INITIALIZER;
        self.item_attrs.insert(tc_key, attrs);
        let mut sig = LoweredFnSig::value(output, None, true, self.alloc);
        sig.parent_count = parent_count;
        self.fn_sigs.insert(tc_key, sig);
        Ok(())
    }

    /// Resolve the restriction once at the definition. A block's anonymous
    /// module is skipped when counting written `self` and `super` steps.
    fn member_visibility(
        &self,
        info: IndexedItem<'n>,
        view: &ZirBodyView<'_>,
        vis: form::Vis,
    ) -> Result<Visibility, BootstrapError<'n>> {
        let krate = self.names.krate(info.krate);
        let invalid = || BootstrapError::Front(fmt_msg(
            format_args!("invalid member visibility {vis:?} in {:?}", info.name), self.alloc,
        ));
        let ancestor = |up: u8| blaze_scope::names::written_module::<&'n str, _>(self.names, info.module, up)
            .map_err(|why| BootstrapError::Front(fmt_msg(
                format_args!("member visibility {vis:?} in {:?}: {why:?}", info.name), self.alloc,
            )));
        let home = match vis {
            form::Vis::Pub => return Ok(Visibility::Public),
            form::Vis::Crate => return Ok(Visibility::Crate(krate.key)),
            form::Vis::Private | form::Vis::SelfMod => ancestor(0)?,
            form::Vis::Super => ancestor(1)?,
            form::Vis::In(id) => {
                let range = view.path_range(id).map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("member visibility {vis:?} in {:?} (path range): {why:?}", info.name), self.alloc,
                )))?;
                let text = view.text_at(range).map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("member visibility {vis:?} in {:?} (path text): {why:?}", info.name), self.alloc,
                )))?;
                let mark = view.mark_of_path(id).map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("member visibility {vis:?} in {:?} (path mark): {why:?}", info.name), self.alloc,
                )))?;
                let path = blaze_scope::task::parse_path_marked(text, krate.key, &|_| mark, self.alloc)
                    .ok_or_else(invalid)?;
                if path.segments.is_empty() {
                    match path.kind {
                        PathKind::Crate => krate.root,
                        PathKind::SelfMod => ancestor(0)?,
                        PathKind::Super(up) => ancestor(up)?,
                        PathKind::DollarCrate(key) if key == krate.key => krate.root,
                        PathKind::DollarCrate(_) | PathKind::Plain | PathKind::Abs => return Err(invalid()),
                    }
                } else {
                    let written = Written { kind: path.kind, segments: path.segments.as_slice() };
                    let found = self.names.path(info.module, Namespace::Types, written, self.alloc)
                        .map_err(|why| BootstrapError::Front(fmt_msg(
                            format_args!("member visibility {text} in {:?}: {why:?}", info.name), self.alloc,
                        )))?;
                    let def = found.whole(path.segments.len()).ok_or_else(invalid)?;
                    let chain = krate.chains.get(&info.module).ok_or_else(invalid)?;
                    if def.kind != DefKind::Module || !chain.contains(&def.key) {
                        return Err(invalid());
                    }
                    def.key
                }
            }
        };
        Ok(if home == krate.root { Visibility::Crate(krate.key) } else { Visibility::Restricted(home) })
    }

    // Child scopes inherit the trait or trait impl. Only inherent members
    // carry an independent visibility, read from the already lowered signature.
    fn index_inherent_visibility(
        &mut self,
        info: IndexedItem<'n>,
        scope: &ParamScope<'n>,
        view: &ZirBodyView<'_>,
    ) -> Result<(), BootstrapError<'n>> {
        let Some(container) = info.container else { return Ok(()) };
        if scope.self_trait.is_none() && scope.self_impl.is_none() {
            let vis = self.member_visibility(info, view, view.vis())?;
            self.inherent_vis.insert((container, Name::of(info.name.unwrap_or(""))), vis);
        }
        Ok(())
    }

    fn index_field_name(
        &mut self,
        key: (ItemKey, u32, u32),
        info: IndexedItem<'n>,
        view: &ZirBodyView<'_>,
        name: Option<NameIdx>,
    ) {
        let Some(name) = name else { return };
        let Ok(range) = view.name_range(name) else { return };
        let Ok(written) = view.text_at(range) else { return };
        let text = match view.item_relative(range) {
            Some(r) => info.text.get(crate::index(r.start)..crate::index(r.end))
                .unwrap_or_else(|| self.bump.alloc_str(written)),
            None => self.bump.alloc_str(written),
        };
        self.field_names.insert(key, blaze_scope::task::unraw(text));
    }

    fn lower_adt_head(
        &mut self,
        tc_key: ItemKey,
        info: IndexedItem<'n>,
        view: ZirBodyView<'_>,
        marks: Option<TextMarks<'n>>,
        scope: &mut ParamScope<'n>,
    ) -> Result<(), BootstrapError<'n>> {
        let kind = match info.detail {
            ItemDetail::Struct => AdtKind::Struct,
            ItemDetail::Enum => AdtKind::Enum,
            ItemDetail::Union => AdtKind::Union,
            ItemDetail::Fn { .. } | ItemDetail::Trait | ItemDetail::TraitAlias | ItemDetail::Impl
            | ItemDetail::Const { .. } | ItemDetail::Static { .. } | ItemDetail::TypeAlias
            | ItemDetail::Mod { .. } | ItemDetail::Use { .. } | ItemDetail::ExternCrate { .. }
            | ItemDetail::ExternBlock { .. } | ItemDetail::MacroRules { .. } | ItemDetail::MacroDef
            | ItemDetail::MacroCall { .. } | ItemDetail::Variant { .. } | ItemDetail::Field { .. }
            | ItemDetail::Error | ItemDetail::Unhandled { .. } => return Ok(()),
        };

        let mut preds = Buffer::new_in(self.alloc);
        let (repr, valid_range, attrs) = parse_adt_attrs(&view, kind == AdtKind::Enum)
            .map_err(|e| BootstrapError::Front(fmt_msg(format_args!("{e} on {:?}", info.name), self.alloc)))?;
        let mut variants = Buffer::new_in(self.alloc);
        let mut fields = Buffer::new_in(self.alloc);
        let mut field_vis = Map::new(MapOpts { hasher: FixedState, alloc: self.alloc, capacity: None });
        let mut defaults: Buffer<'n, (usize, form::ConstIdx)> = Buffer::new_in(self.alloc);
        let mut ctor_records: Buffer<'n, (ItemKey, u32, u32, u32)> = Buffer::new_in(self.alloc);

        // Fields may reference Self through a pointer or function signature.
        // The type used there is the same instantiation returned by a constructor.
        let generics = scope.total_count();
        let mut param_tys = Buffer::with_capacity_in(crate::index(generics), self.alloc);
        let alloc = self.alloc;
        let bad = |err| BootstrapError::Front(fmt_msg(
            format_args!("constructing Self for {:?}: {err:?}", info.name), alloc,
        ));
        for i in 0..generics {
            let node = scope.identity_param(i);
            param_tys.push(self.tys.intern(node).map_err(bad)?);
        }
        let adt_args = self.tys.intern_list(&param_tys).map_err(bad)?;
        let adt_out = self.tys.intern(PNode::Adt(tc_key, adt_args)).map_err(bad)?;
        scope.self_ty = Some(adt_out);
        scope.signature_owner = Some(tc_key);

        {
            let ctx = head_ctx!(self, marks, tc_key, &[]);
            lower_predicates(&view, tc_key, info.module, &ctx, scope, &mut self.tys, &mut preds, self.alloc)
                .map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("ADT predicates for {tc_key:?}: {why:?}"), self.alloc,
                )))?;
        }
        let ordinal = |index: usize| u32::try_from(index).map_err(|_| BootstrapError::Front(fmt_msg(
            format_args!("field or variant index {index} exceeds u32 in {tc_key:?}"), alloc,
        )));
        let field_rows = view.rows(view.list(head::FIELDS)).unwrap_or(&[]);
        match kind {
            AdtKind::Struct | AdtKind::Union => {
                let start = ordinal(fields.len())?;
                for (fi, &node) in field_rows.iter().enumerate() {
                    let Ok(f) = ZirField::decode(node) else {
                        continue;
                    };
                    let fi = ordinal(fi)?;
                    self.index_field_name((tc_key, 0, fi), info, &view, f.name);
                    let field_name = match f.name {
                        Some(idx) => Name::of(view.name_text(idx).unwrap_or("")),
                        None => Name::of_index(fi),
                    };
                    let field_ty = {
                        let ctx = head_ctx!(self, marks, tc_key, &[]);
                        lower_component(
                            &view,
                            f.ty,
                            info.module,
                            &ctx,
                            scope,
                            None,
                            &mut self.tys,
                            self.alloc,
                        )
                        .unwrap_or_else(|why| {
                            self.field_errors.insert((tc_key, fields.len() as u32), why);
                            self.tys.intern(PNode::Error).unwrap_or(PTy(0))
                        })
                    };
                    if let Some(default) = f.default {
                        defaults.push((fields.len(), default));
                    }
                    fields.push(Field { name: field_name, ty: field_ty });
                    field_vis.insert(field_name, self.member_visibility(info, &view, f.vis)?);
                }
                let len = ordinal(fields.len())? - start;
                let shape = *view.head.get(head::SHAPE).ok_or_else(|| BootstrapError::Front(fmt_msg(
                    format_args!("missing constructor shape for {tc_key:?}"), alloc,
                )))?;
                let ctor = match shape {
                    1 => CtorKind::Tuple,
                    2 => CtorKind::Unit,
                    0 => CtorKind::Braces,
                    other => return Err(BootstrapError::Front(fmt_msg(
                        format_args!("invalid ADT shape {other} for {tc_key:?}"), self.alloc,
                    ))),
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
                    is_cold: false,
                    fields: List { start, len },
                });
            }
            AdtKind::Enum => {
                let scope_variants = self.names.variants(info.scope_key).unwrap_or(&[]);
                let variant_arena = blaze_own::HeapArena::new();
                let mut by_name = Map::new(MapOpts {
                    hasher: FixedState, alloc: variant_arena.alloc(), capacity: Some(scope_variants.len()),
                });
                // First declaration wins, including duplicate names in erroneous input.
                for variant in scope_variants.iter().rev() {
                    by_name.insert(variant.name, variant);
                }
                for (vi, &node) in field_rows.iter().enumerate() {
                    let Ok(var) = ZirVariant::decode(node) else {
                        continue;
                    };
                    let vi_u32 = ordinal(vi)?;
                    let vname = view.name_text(var.name).map_err(|why| BootstrapError::Front(fmt_msg(
                        format_args!("variant {vi} name in {tc_key:?}: {why:?}"), self.alloc,
                    )))?;
                    let start = ordinal(fields.len())?;
                    if let Ok(vfields) = view.rows(var.fields) {
                        for (fi, &fnode) in vfields.iter().enumerate() {
                            let Ok(f) = ZirField::decode(fnode) else {
                                continue;
                            };
                            let fi = ordinal(fi)?;
                            self.index_field_name((tc_key, vi_u32, fi), info, &view, f.name);
                            let fname = match f.name {
                                Some(idx) => Name::of(view.name_text(idx).unwrap_or("")),
                                None => Name::of_index(fi),
                            };
                            let fty = {
                                let ctx = head_ctx!(self, marks, tc_key, &[]);
                                lower_component(
                                    &view,
                                    f.ty,
                                    info.module,
                                    &ctx,
                                    scope,
                                    None,
                                    &mut self.tys,
                                    self.alloc,
                                )
                                .unwrap_or_else(|why| {
                                    self.field_errors.insert((tc_key, fields.len() as u32), why);
                                    self.tys.intern(PNode::Error).unwrap_or(PTy(0))
                                })
                            };
                            if let Some(default) = f.default {
                                defaults.push((fields.len(), default));
                            }
                            fields.push(Field { name: fname, ty: fty });
                            field_vis.insert(fname, Visibility::Public);
                        }
                    }
                    let len = ordinal(fields.len())? - start;
                    let ctor = match var.shape {
                        form::Shape::Record => CtorKind::Braces,
                        form::Shape::Tuple => CtorKind::Tuple,
                        form::Shape::Unit => CtorKind::Unit,
                    };
                    let vkey = by_name.get(vname).copied()
                        .or_else(|| scope_variants.get(vi))
                        .map_or_else(|| anon_const_key(tc_key, 2, vi_u32), |v| to_tc_key(v.key));
                    self.variant_parents.insert(vkey, (tc_key, vi_u32, ctor));
                    if ctor == CtorKind::Tuple {
                        ctor_records.push((vkey, vi_u32, start, len));
                    }
                    // Register explicit discriminant anonymous constant (`Variant = expr`).
                    let discriminant = match var.discriminant {
                        None => None,
                        Some(cid) => Some(view.const_range(cid).map_err(|why| BootstrapError::Front(fmt_msg(
                            format_args!("discriminant range for {vname}: {why:?}"), self.alloc,
                        )))?),
                    };
                    if let Some(br) = discriminant {
                        let source = if br.in_expansion() {
                            let marks = self.expansion_source(info, &view, br)?;
                            let call = view.site(br).map_err(|why| BootstrapError::Front(fmt_msg(
                                format_args!("discriminant site for {vname}: {why:?}"), self.alloc,
                            )))?.start;
                            AnonSource::Expanded {
                                marks, range: blaze_surface::Range::new(0, br.len()), call, module: info.module,
                            }
                        } else {
                            AnonSource::Written(view.item_relative(br).ok_or_else(|| BootstrapError::Front(fmt_msg(
                                format_args!("invalid discriminant range {br:?} for {vname}"), self.alloc,
                            )))?)
                        };
                        let discr_key = anon_const_key(tc_key, 3, vi_u32);
                        self.const_store.explicit_discr_items.insert((tc_key, vi_u32), discr_key);
                        self.discriminant_items.insert(discr_key, (tc_key, vi_u32, repr.int));
                        use blaze_build::layout::IntRepr;
                        let node = match repr.int {
                            Some(IntRepr::Signed(i)) => PNode::Int(i),
                            Some(IntRepr::Unsigned(u)) => PNode::Uint(u),
                            None => PNode::Int(blaze_typeck::IntTy::Isize),
                        };
                        let output = self.tys.intern(node).map_err(|err| BootstrapError::Front(
                            fmt_msg(format_args!("enum discriminant type: {err:?}"), self.alloc),
                        ))?;
                        self.register_anon_const(discr_key, tc_key, source, output, 0)?;
                        let trimmed = view.text_at(br).map_err(|why| BootstrapError::Front(fmt_msg(
                            format_args!("discriminant text for {vname}: {why:?}"), self.alloc,
                        )))?.trim();
                        let (neg, mag) = match trimmed.strip_prefix('-') {
                            Some(rest) => (true, rest.trim()),
                            None => (false, trimmed),
                        };
                        if let Some(value) = parse_int_literal(mag) {
                            // Larger unsigned values still go through the registered constant.
                            if neg && value == (1u128 << 127) {
                                self.const_store.discriminants.insert((tc_key, vi_u32), i128::MIN);
                            } else if let Ok(signed) = i128::try_from(value) {
                                let dval = if neg { -signed } else { signed };
                                self.const_store.discriminants.insert((tc_key, vi_u32), dval);
                            }
                        }
                    }
                    variants.push(Variant {
                        key: vkey,
                        name: Name::of(vname),
                        ctor,
                        is_cold: view.variant_is_cold(var).map_err(|err| BootstrapError::Front(fmt_msg(
                            format_args!("reading attributes of variant {vname}: {err:?}"), self.alloc,
                        )))?,
                        fields: List { start, len },
                    });
                }
            }
        }

        self.defer_signature_const(tc_key, scope)?;
        // Defaults are constants over the ADT's parameters. Use the flat
        // field index across variants, including fields without a default.
        let mut field_defaults: Buffer<'n, Option<ItemKey>> = Buffer::new_in(self.alloc);
        if !defaults.is_empty() {
            self.container_self_ty.insert(tc_key, adt_out);
            field_defaults.resize(fields.len(), None);
            for &(index, default) in defaults.iter() {
                let ordinal = u32::try_from(index).map_err(|_| BootstrapError::Front(fmt_msg(
                    format_args!("field index {index} exceeds u32 in {:?}", info.name), self.alloc,
                )))?;
                let site = view.const_range(default).map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("field {index} default in {:?}: {why:?}", info.name), self.alloc,
                )))?;
                let range = view.item_relative(site).ok_or_else(|| BootstrapError::Front(fmt_msg(
                    format_args!("field {index} default outside declaration {:?}", info.name), self.alloc,
                )))?;
                let key = anon_const_key(tc_key, 12, ordinal);
                let invalid = || BootstrapError::Front(fmt_msg(
                    format_args!("missing field {index} for default in {tc_key:?}"), alloc,
                ));
                let field = fields.get(index).ok_or_else(invalid)?;
                let slot = field_defaults.get_mut(index).ok_or_else(invalid)?;
                self.register_anon_const(key, tc_key, AnonSource::Written(range), field.ty, generics)?;
                self.record_param_names(key, scope);
                let mut inherited = Buffer::with_capacity_in(preds.len(), self.alloc);
                inherited.extend_from_slice(&preds);
                self.predicates.insert(key, inherited);
                let mut params = Buffer::with_capacity_in(scope.const_params.len(), self.alloc);
                params.extend_from_slice(&scope.const_params);
                self.const_params.insert(key, params);
                *slot = Some(key);
            }
        }
        // Synthesize constructor `FnSig`s for tuple structs and tuple enum variants.

        for &(ckey, vidx, fstart, flen) in ctor_records.iter() {
            let mut c_inputs = Buffer::with_capacity_in(crate::index(flen), self.alloc);
            let lo = crate::index(fstart);
            let slice = fields.get(lo..).and_then(|tail| tail.get(..crate::index(flen)))
                .ok_or_else(|| BootstrapError::Front(fmt_msg(
                    format_args!("invalid constructor field range for {ckey:?}"), alloc,
                )))?;
            for f in slice {
                c_inputs.push(f.ty);
            }
            self.ctor_fns.insert(ckey, (tc_key, vidx));
            let mut sig = LoweredFnSig::value(adt_out, None, false, self.alloc);
            sig.own_count = generics;
            sig.declared_count = generics;
            sig.inputs = c_inputs;
            sig.is_nounwind = true;
            self.fn_sigs.insert(ckey, sig);
            let mut cpreds = Buffer::with_capacity_in(preds.len(), self.alloc);
            cpreds.extend_from_slice(&preds);
            self.predicates.insert(ckey, cpreds);
            let mut ccp = Buffer::with_capacity_in(scope.const_params.len(), self.alloc);
            ccp.extend_from_slice(&scope.const_params);
            self.const_params.insert(ckey, ccp);
        }

        self.predicates.insert(tc_key, preds);
        self.item_attrs.insert(tc_key, attrs);
        self.adts.insert(
            tc_key,
            LoweredAdt { kind, generics, variants, fields, field_vis, field_defaults, repr, valid_range },
        );
        Ok(())
    }

    fn lower_impl_head(
        &mut self,
        tc_key: ItemKey,
        info: IndexedItem<'n>,
    ) -> Result<(), BootstrapError<'n>> {
        let signature = blaze_own::HeapArena::new();
        let (zir, marks) = self.signature(info, signature.alloc())?;
        let view = zir.view();
        if view.cfg_out() {
            return Ok(());
        }
        let Some(self_tid) = view.head_opt(head::SELF_TY) else {
            return Ok(());
        };

        let flags_bits = *view.head.get(head::FLAGS).ok_or_else(|| BootstrapError::Front(fmt_msg(
            format_args!("missing impl flags for {tc_key:?}"), self.alloc,
        )))?;
        let const_container = crate::lower::ConstContainer::read(
            &view, flags_bits, blaze_zir::parser_edition(self.names.edition(info.krate)), self.bump,
        ).map_err(|why| BootstrapError::Front(fmt_msg(
            format_args!("const impl stability for {tc_key:?}: {why:?}"), self.alloc,
        )))?;
        let mut polarity = if (flags_bits & sig::NEGATIVE) != 0 {
            ImplPolarity::Negative
        } else {
            ImplPolarity::Positive
        };
        if let Ok(attr_rows) = view.rows(view.list(head::ATTRS)) {
            for &anode in attr_rows {
                let Ok(attr) = view.attr(anode) else { continue };
                if let Ok("rustc_reservation_impl") = view.text_at(attr.path) {
                    polarity = ImplPolarity::Reservation;
                }
            }
        }

        let mut scope = ParamScope::empty(self.alloc);
        scope.signature_owner = Some(tc_key);
        let (self_ty, self_shape, trait_key, trait_args, preds) = {
            let ctx = head_ctx!(self, marks, tc_key, &[]);
            collect_generic_params(&view, info.module, &ctx, &mut scope, &mut self.tys, self.alloc)
                .map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("impl parameters for {tc_key:?}: {why:?}"), self.alloc,
                )))?;

            // A receiver such as ControlFlow<R, R::Output> needs R's bounds
            // before Self exists. Rebuild the actual predicates below once
            // Self and the implemented trait arguments are available.
            if !scope.entries().is_empty() {
                let mut preliminary = Buffer::new_in(self.alloc);
                lower_predicates(
                    &view, tc_key, info.module, &ctx, &mut scope, &mut self.tys,
                    &mut preliminary, self.alloc,
                ).map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("impl parameter bounds {tc_key:?}: {why:?}"), self.alloc,
                )))?;
            }
            scope.begin_pointer_bounds();
            let lowered = lower_component(
                &view,
                TypeId(self_tid),
                info.module,
                &ctx,
                &mut scope,
                None,
                &mut self.tys,
                self.alloc,
            );
            finish_pointer_bounds(&mut scope, tc_key, self.alloc)?;
            let Ok(self_ty) = lowered else {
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
                    resolve_trait_path_key(&view, tr_pid, None, info.module, &ctx, self.alloc)
                        .map_err(|why| BootstrapError::Front(fmt_msg(
                            format_args!("impl trait path {tc_key:?}: {why:?}"), self.alloc,
                        )))?
                else {
                    // Never downgrade an unresolved explicit trait impl into an inherent impl.
                    return Ok(());
                };
                trait_key = Some(tr);
                let mut full_args = Buffer::new_in(self.alloc);
                full_args.push(self_ty);
                crate::lower::collect_positional_generic_args(
                    &view,
                    tr_seg.args,
                    Some(tr),
                    0,
                    None,
                    info.module,
                    &ctx,
                    &mut scope,
                    None,
                    &mut self.tys,
                    &mut full_args,
                    self.alloc,
                )
                .map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("impl trait arguments for {tc_key:?}: {why:?}"), self.alloc,
                )))?;
                // Fill omitted trailing trait arguments from the trait's declared defaults
                // (e.g. `impl Add for T` fills `Rhs = Self`).
                if let Some(tr_def) = ctx.buckets.traits.get(&tr) {
                    let expected = crate::index(tr_def.generics);
                    while full_args.len() < expected {
                        let def_idx = full_args.len().saturating_sub(1);
                        let Some(Some(def_ty)) = tr_def.defaults.get(def_idx).copied() else {
                            break;
                        };
                        ctx.record_dependency(tr);
                        match self.tys.subst(def_ty, &full_args) {
                            Ok(filled) => full_args.push(filled),
                            Err(_) => break,
                        }
                    }
                }
                if let Ok(with_self) = self.tys.intern_list(&full_args) {
                    if let Ok(split) = ArgsAfterSelf::split(self.tys.view(), with_self, self_ty) {
                        trait_args = split;
                        scope.self_impl = Some((tr, split.list()));
                    }
                }
            }

            // Earlier predicates can name projections from later bounds, e.g.
            // `I: Iterator<Item = U::Item>, U: Iterator`. Keep preliminary
            // bounds with only the subject argument, since other arguments
            // may refer to the impl's previously unknown Self.
            scope.retain_preliminary_bounds();
            let mut preds = Buffer::new_in(self.alloc);
            lower_predicates(
                &view, tc_key, info.module, &ctx, &mut scope, &mut self.tys, &mut preds, self.alloc,
            ).map_err(|why| BootstrapError::Front(fmt_msg(
                format_args!("impl predicates {tc_key:?}: {why:?}"), self.alloc,
            )))?;
            scope.remove_preliminary_bounds();
            (self_ty, self_shape, trait_key, trait_args, preds)
        };

        self.defer_signature_const(tc_key, &scope)?;
        let generics = scope.total_count();
        self.container_self_ty.insert(tc_key, self_ty);
        self.record_param_names(tc_key, &scope);

        let inherent_shape = if trait_key.is_none() { Some(self_shape) } else { None };
        let mut assoc_types = Buffer::new_in(self.alloc);
        let member_keys = self.collect_member_keys(info.krate, info.scope_key);

        for &m_tc in member_keys.iter() {
            let Some(&m_info) = self.items.get(&m_tc) else {
                continue;
            };
            let m_name = Name::of(m_info.name.unwrap_or(""));
            match m_info.detail {
                ItemDetail::TypeAlias => {
                    {
                        let signature = blaze_own::HeapArena::new();
                        let (m_zir, marks) = self.signature(m_info, signature.alloc())?;
                        let m_view = m_zir.view();
                        if !m_view.cfg_out() {
                            self.index_inherent_visibility(m_info, &scope, &m_view)?;
                            if let Some(rhs_tid) = m_view.head_opt(head::TY) {
                                let mut m_scope = ParamScope::child_of(&scope, self.alloc);
                                m_scope.signature_owner = Some(m_tc);
                                let ctx = head_ctx!(self, marks, tc_key, &[]);
                                collect_generic_params(
                                    &m_view,
                                    m_info.module,
                                    &ctx,
                                    &mut m_scope,
                                    &mut self.tys,
                                    self.alloc,
                                )
                                .map_err(|why| BootstrapError::Front(fmt_msg(
                                    format_args!("associated type parameters for {m_tc:?}: {why:?}"), self.alloc,
                                )))?;
                                m_scope.begin_pointer_bounds();
                                if let Ok(rhs_ty) = lower_component(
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
                                finish_pointer_bounds(&mut m_scope, m_tc, self.alloc)?;
                                self.defer_signature_const(m_tc, &m_scope)?;
                            }
                        } else {
                            continue;
                        }
                    }
                    self.buckets.insert_assoc(
                        tc_key,
                        m_tc,
                        m_name,
                        AssocKind::Type,
                        inherent_shape,
                    )?;
                }
                ItemDetail::Fn { .. } => {
                    let mut m_scope = ParamScope::child_of(&scope, self.alloc);
                    m_scope.const_container = const_container;
                    if let Some((self_param, _, _)) =
                        self.lower_fn_head(m_tc, m_info, &mut m_scope, &preds)?
                    {
                        let alloc = self.alloc;
                        let missing = || BootstrapError::Front(fmt_msg(
                            format_args!("incomplete method metadata for {m_tc:?}"), alloc,
                        ));
                        // A trait's hidden caller-location parameter is inherited by overrides.
                        if let Some(tr) = trait_key {
                            if let Some(decl) = self.buckets.assoc_items.get(&(tr, m_name)) {
                                if let Some(signature) = self.fn_sigs.get(&decl.item) {
                                    let method = self.fn_sigs.get(&m_tc).ok_or_else(missing)?;
                                    method.check_callback_override(signature, m_tc, alloc)?;
                                    // All trait members are indexed before impls. Each
                                    // synthetic type takes the corresponding part of
                                    // this override's output in the impl's own binder.
                                    let types = self.tys.view();
                                    if let Some(&(start, end)) = self.method_opaques.get(&decl.item) {
                                        let rows = self.buckets.traits.get(&tr)
                                            .and_then(|t| t.assoc_types.get(start..end)).ok_or_else(missing)?;
                                        for row in rows {
                                            let place = blaze_build::instance::rpitit_place(
                                                types, signature.output, types, method.output, row.item, self.alloc,
                                            ).map_err(|why| BootstrapError::Front(fmt_msg(
                                                format_args!("impl method {:?} return type: {why}", m_info.name), self.alloc,
                                            )))?;
                                            assoc_types.push((row.name, place));
                                        }
                                    }
                                    if signature.is_track_caller {
                                        let method = self.fn_sigs.get_mut(&m_tc).ok_or_else(missing)?;
                                        method.is_track_caller = true;
                                    }
                                }
                            }
                        }
                        self.buckets.insert_assoc(
                            tc_key,
                            m_tc,
                            m_name,
                            AssocKind::Fn { self_param },
                            inherent_shape,
                        )?;
                    }
                }
                ItemDetail::Const { .. } => {
                    let mut m_scope = ParamScope::child_of(&scope, self.alloc);
                    self.lower_const_head(m_tc, m_info, &mut m_scope, &preds)?;
                    // A cfg-disabled declaration has neither a signature nor visibility.
                    let Some(value) = self.fn_sigs.get(&m_tc) else { continue };
                    if let Some(signature) = trait_key
                        .and_then(|tr| self.buckets.assoc_items.get(&(tr, m_name)))
                        .and_then(|decl| self.fn_sigs.get(&decl.item))
                    {
                        value.check_callback_override(signature, m_tc, self.alloc)?;
                    }
                    self.buckets.insert_assoc(
                        tc_key,
                        m_tc,
                        m_name,
                        AssocKind::Const,
                        inherent_shape,
                    )?;
                }
                ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union | ItemDetail::Trait
                | ItemDetail::TraitAlias | ItemDetail::Impl | ItemDetail::Static { .. } | ItemDetail::Mod { .. }
                | ItemDetail::Use { .. } | ItemDetail::ExternCrate { .. } | ItemDetail::ExternBlock { .. }
                | ItemDetail::MacroRules { .. } | ItemDetail::MacroDef | ItemDetail::MacroCall { .. }
                | ItemDetail::Variant { .. } | ItemDetail::Field { .. } | ItemDetail::Error
                | ItemDetail::Unhandled { .. } => {}
            }
        }

        let mut stored_preds = Buffer::with_capacity_in(preds.len(), self.alloc);
        stored_preds.extend_from_slice(&preds);
        let mut stored_cp = Buffer::with_capacity_in(scope.const_params.len(), self.alloc);
        stored_cp.extend_from_slice(&scope.const_params);
        let mut header_cp = Buffer::with_capacity_in(scope.const_params.len(), self.alloc);
        header_cp.extend_from_slice(&scope.const_params);

        self.predicates.insert(tc_key, stored_preds);
        self.const_params.insert(tc_key, stored_cp);
        // Replay updates the spelling together with the resolved impl header.
        let path = self.impl_path(&view, TypeId(self_tid), self_ty, trait_key, signature.alloc());
        self.impl_paths.insert(tc_key, path);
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
        )?;
        Ok(())
    }

    /// Connect an alias's opaque keys to the body that supplies their hidden
    /// types. Resolve the attribute in the function's module, like a type path.
    fn bind_alias_opaques(
        &mut self,
        owner: ItemKey,
        info: IndexedItem<'n>,
        view: &ZirBodyView<'_>,
        marks: Option<TextMarks<'_>>,
    ) -> Result<(), Refused> {
        for &row in view.rows(view.list(head::ATTRS))? {
            let attr = view.attr(row)?;
            if view.text_at(attr.path)? != "define_opaque" {
                continue;
            }
            let range = view.site(attr.args)?;
            let invalid = || Refused::Form { what: "expected an opaque type alias in define_opaque", range };
            let args = view.text_at(attr.args)?.trim();
            let paths = args.strip_prefix('(').and_then(|s| s.strip_suffix(')')).ok_or_else(invalid)?.trim();
            if paths.is_empty() {
                return Err(invalid());
            }
            for text in blaze_scope::task::SplitTop::new(paths) {
                let mark = match marks {
                    Some(marks) => marks.mark_of(text.trim()).map_err(|_| invalid())?,
                    None => None,
                };
                let krate = self.names.krate(info.krate);
                let path = blaze_scope::task::parse_path_marked(text, krate.key, &|_| mark, self.alloc)
                    .ok_or_else(invalid)?;
                let written = Written { kind: path.kind, segments: path.segments.as_slice() };
                let found = self.names.path(info.module, Namespace::Types, written, self.alloc)
                    .map_err(|_| invalid())?;
                let key = to_tc_key(found.whole(path.segments.len()).ok_or_else(invalid)?.key);
                let alias = self.type_aliases.get(&key).ok_or_else(invalid)?;
                if alias.opaques.is_empty() {
                    return Err(invalid());
                }
                for &opaque in alias.opaques.iter() {
                    if let Some(&(previous, _)) = self.opaque_hidden.get(&opaque) {
                        // Signature replay must preserve an already checked hidden type.
                        if previous != owner {
                            return Err(Refused::Form { what: "multiple defining functions for an opaque alias", range });
                        }
                    } else {
                        self.opaque_hidden.insert(opaque, (owner, None));
                    }
                }
            }
        }
        Ok(())
    }

    // A legacy graph can first reveal a mark on a later declaration, even a
    // block item. Fill earlier labels once, without taxing unmarked Rust.
    fn enable_call_metadata(&mut self) -> Result<(), BootstrapError<'n>> {
        if self.needs_call_metadata {
            return Ok(());
        }
        for (&key, &info) in self.items.iter() {
            if !matches!(info.detail, ItemDetail::Fn { .. }) || !self.fn_sigs.contains_key(&key) {
                continue;
            }
            let scratch = blaze_own::HeapArena::new();
            let (zir, _) = self.signature(info, scratch.alloc())?;
            let params = ParamLabels::from_signature(&zir.view(), self.alloc).map_err(|why| BootstrapError::Front(
                fmt_msg(format_args!("parameter labels for {key:?}: {why:?}"), self.alloc),
            ))?;
            let sig = self.fn_sigs.get_mut(&key).ok_or_else(|| BootstrapError::Front(fmt_msg(
                format_args!("missing signature for {key:?}"), self.alloc,
            )))?;
            sig.params = Some(params);
        }
        self.needs_call_metadata = true;
        Ok(())
    }

    fn lower_fn_head(
        &mut self,
        tc_key: ItemKey,
        info: IndexedItem<'n>,
        scope: &mut ParamScope<'n>,
        parent_preds: &[PClause],
    ) -> Result<Option<(bool, blaze_typeck::dyn_compat::Receiver, u32)>, BootstrapError<'n>> {
        let signature = blaze_own::HeapArena::new();
        let (zir, marks) = self.signature(info, signature.alloc())?;
        let view = zir.view();
        if view.cfg_out() {
            return Ok(None);
        }
        self.index_inherent_visibility(info, scope, &view)?;
        let flags = *view.head.get(head::FLAGS).ok_or_else(|| BootstrapError::Front(fmt_msg(
            format_args!("missing function flags for {tc_key:?}"), self.alloc,
        )))?;
        // The ZIR decoder requires a valid two-bit mode. Reject its reserved encoding.
        if flags & sig::FN_MODE_MASK == sig::FN_MODE_MASK {
            return Err(BootstrapError::Front(fmt_msg(
                format_args!("invalid function mode in {tc_key:?}"), self.alloc,
            )));
        }
        let fn_mode = view.fn_mode();
        let explicit = self.names.krate(info.krate).implicit.std.blaze_edition()
            .is_some_and(edition::BlazeEdition::forces_explicit_effects);
        if explicit && flags & sig::ASYNC != 0 {
            // Declarations have no body to check. Diagnose before looking up Future.
            let code = blaze_typeck::DiagCode::BlazeEditionAsyncDenied.code();
            return Err(BootstrapError::Front(fmt_msg(
                format_args!("{code} in {:?}: use the suspend effect in place of async fn", info.name),
                self.alloc,
            )));
        }
        let has_body = (flags & sig::HAS_BODY) != 0;
        // A foreign declaration defaults to unsafe unless it says `safe`.
        let safety = if (flags & sig::UNSAFE) != 0
            || (info.foreign_abi.is_some() && (flags & sig::SAFE) == 0)
        {
            blaze_typeck::Safety::Unsafe
        } else {
            blaze_typeck::Safety::Safe
        };
        let c_variadic = (flags & sig::VARIADIC) != 0;
        let explicit_empty_using = (flags & sig::EXPLICIT_EMPTY_USING) != 0;
        let abi = match info.foreign_abi {
            Some(abi) => abi,
            None => parse_fn_abi(&view, flags, self.alloc).map_err(|why| {
                BootstrapError::Front(fmt_msg(format_args!("ABI of {:?}: {why:?}", info.name), self.alloc))
            })?,
        };
        scope.begin_pointer_bounds();
        let meta = parse_fn_meta(
            &view, flags, signature.alloc(), blaze_zir::parser_edition(self.names.edition(info.krate)),
            self.bump, scope.const_container,
        ).map_err(|why| BootstrapError::Front(fmt_msg(
            format_args!("function attributes for {tc_key:?}: {why:?}"), self.alloc,
        )))?;
        if meta.extern_weak {
            return Err(BootstrapError::Front(fmt_msg(
                format_args!("extern_weak requires a foreign static: {:?}", info.name), self.alloc,
            )));
        }
        if let Some(name) = info.name.filter(|name| meta.internal_symbol && name.starts_with("__")) {
            if has_body {
                let panic_entry = matches!(name, "__rust_start_panic" | "__rust_panic_cleanup");
                if (!panic_entry || self.names.krate(info.krate).name == "panic_abort")
                    && self.runtime_definitions.insert(name, tc_key).map_or(false, |previous| previous != tc_key)
                {
                    return Err(BootstrapError::Front(fmt_msg(
                        format_args!("duplicate Rust runtime definition for {name}"), self.alloc,
                    )));
                }
            } else if info.foreign_abi == Some(blaze_typeck::Abi::Rust) {
                self.runtime_declarations.insert(tc_key, name);
            }
        }
        let symbol = self.declaration_symbol(tc_key, info, &meta, has_body)?;
        let legacy_const_generics = legacy_const_positions(&view, self.alloc).map_err(|why| {
            BootstrapError::Front(fmt_msg(
                format_args!("legacy const arguments of {:?}: {why:?}", info.name), self.alloc,
            ))
        })?;
        self.bind_alias_opaques(tc_key, info, &view, marks).map_err(|why| {
            BootstrapError::Front(fmt_msg(
                format_args!("define_opaque on {:?}: {why:?}", info.name), self.alloc,
            ))
        })?;

        let mut preds = Buffer::with_capacity_in(parent_preds.len(), self.alloc);
        preds.extend_from_slice(parent_preds);

        scope.signature_owner = Some(tc_key);
        scope.signature_block = self.enclosing_blocks.get(&tc_key).copied();
        let (inputs, using_params, self_param, receiver, using_caps, fn_ptr_effects, output) = {
            let ctx = head_ctx!(self, marks, tc_key, self.declaration_imports(tc_key)?);
            collect_generic_params(&view, info.module, &ctx, scope, &mut self.tys, self.alloc)
                .map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("function parameters for {tc_key:?}: {why:?}"), self.alloc,
                )))?;
            // Resolve shorthand projections in the inputs and return type against the declared bounds.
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
            .map_err(|why| BootstrapError::Front(fmt_msg(
                format_args!("function predicates for {tc_key:?}: {why:?}"), self.alloc,
            )))?;

            let (inputs, using_params, self_param, receiver, using_caps, fn_ptr_effects) = lower_fn_params(
                &view,
                info.module,
                &ctx,
                self.receivers,
                scope,
                &mut preds,
                &mut self.tys,
                self.alloc,
            )
            .map_err(|err| {
                BootstrapError::Front(fmt_msg(
                    format_args!(
                        "parameter lowering failed for {}::{:?}: {err:?}",
                        self.names.krate(info.krate).name, info.name,
                    ),
                    self.alloc,
                ))
            })?;

            let output = lower_fn_output(
                &view, tc_key, info.module, &ctx, scope, &mut self.tys, self.alloc,
            ).map_err(|err| BootstrapError::Front(fmt_msg(
                format_args!("return type lowering failed for {:?}: {err:?}", info.name), self.alloc,
            )))?;
            (inputs, using_params, self_param, receiver, using_caps, fn_ptr_effects, output)
        };
        let output_pointer_bound = scope.output_pointer_bound(&view);
        let effect_marks = scope.effect_marks.take().unwrap_or_default();
        let effects = crate::effects::declaration(&view, explicit, flags & sig::PURE != 0, effect_marks)
            .map_err(|why| BootstrapError::Front(fmt_msg(
                format_args!("effect declaration for {tc_key:?}: {why:?}"), self.alloc,
            )))?;
        self.has_bounded_fn_ptrs |= !fn_ptr_effects.is_empty() || output_pointer_bound.is_some();
        if self.has_bounded_fn_ptrs || effects.declared.is_some() || matches!(effects.effective, EffectRow::Poly { .. })
            || explicit_empty_using || !using_params.is_empty()
        {
            self.enable_call_metadata()?;
        }
        let params = if self.needs_call_metadata {
            Some(ParamLabels::from_signature(&view, self.alloc).map_err(|why| BootstrapError::Front(fmt_msg(
                format_args!("parameter labels for {tc_key:?}: {why:?}"), self.alloc,
            )))?)
        } else {
            None
        };

        self.defer_signature_const(tc_key, scope)?;
        for (opaque, bounds) in scope.return_bounds.iter_mut() {
            // Replaying a method's container also visits siblings whose
            // checked bodies may already have supplied their hidden types.
            if self.opaque_hidden.get(opaque).is_none() {
                self.opaque_hidden.insert(*opaque, (tc_key, None));
            }
            self.predicates.insert(*opaque, core::mem::replace(bounds, Buffer::new_in(self.alloc)));
        }
        let parent_count = scope.parent_count;
        let own_count = scope.own_count;
        let declared_count = scope.declared_count;

        let mut cp = Buffer::with_capacity_in(scope.const_params.len(), self.alloc);
        cp.extend_from_slice(&scope.const_params);

        self.record_param_names(tc_key, scope);
        self.predicates.insert(tc_key, preds);
        self.const_params.insert(tc_key, cp);
        self.item_attrs.insert(tc_key, meta.type_attrs);
        self.fn_sigs.insert(
            tc_key,
            LoweredFnSig {
                fn_mode,
                parent_count,
                own_count,
                declared_count,
                self_param,
                header: FnPtrHeader { abi, safety, c_variadic },
                c_variadic: if c_variadic {
                    Some(u32::try_from(inputs.len()).map_err(|_| BootstrapError::Front(fmt_msg(
                        format_args!("variadic input count exceeds u32 in {tc_key:?}"), self.alloc,
                    )))?)
                } else {
                    None
                },
                legacy_const_generics,
                params,
                inputs,
                output,
                using_params,
                using_caps: effects.declared.map_or(using_caps, |row| const_using_caps(row, using_caps)),
                effects: effects.effective,
                fn_ptr_effects,
                output_pointer_bound,
                explicit_empty_using,
                has_body,
                is_const: meta.is_const,
                stability: meta.stability,
                // Optional intrinsics supply their semantics in core (for
                // example is_val_statically_known). Use that body when there
                // is no table entry. Declarations still require an intrinsic.
                is_intrinsic: meta.is_intrinsic
                    && (!has_body || info.name.map_or(false, |n| BuiltinIntrinsic::named(n).is_ok())),
                is_nounwind: meta.is_nounwind || abi == blaze_typeck::Abi::LlvmIntrinsic,
                is_track_caller: meta.is_track_caller,
                symbol,
                fn_attrs: meta.fn_attrs,
            },
        );
        Ok(Some((self_param, receiver, flags)))
    }

    fn intrinsic(&self, item: ItemKey) -> Option<BuildIntrinsic> {
        if self.runtime_declarations.get(&item).copied() == Some("__rust_no_alloc_shim_is_unstable_v2") {
            return Some(BuildIntrinsic::Table(BuiltinIntrinsic::AllocShimMarker));
        }
        let sig = self.fn_sigs.get(&item)?;
        if sig.header.abi == blaze_typeck::Abi::LlvmIntrinsic {
            let &Ok(Some(symbol)) = &sig.symbol else { return None };
            return blaze_build::intrinsics::target::named(symbol.raw).ok().map(BuildIntrinsic::Target);
        }
        if !sig.is_intrinsic {
            return None;
        }
        let name = self.items.get(&item)?.name?;
        BuiltinIntrinsic::named(name).ok().map(BuildIntrinsic::Table)
    }

    /// A global allocator expands to the four __rust_* definitions. In its
    /// absence std provides the C ABI __rdl_* functions. alloc supplies the
    /// default allocation error handler independently of that selection.
    fn runtime_definition(&self, item: ItemKey) -> Option<ItemKey> {
        let &name = self.runtime_declarations.get(&item)?;
        let global = self.langs_by_name.get("global_allocator").is_some();
        let target = match name {
            "__rust_alloc" if !global => "__rdl_alloc",
            "__rust_dealloc" if !global => "__rdl_dealloc",
            "__rust_realloc" if !global => "__rdl_realloc",
            "__rust_alloc_zeroed" if !global => "__rdl_alloc_zeroed",
            "__rust_alloc_error_handler" => "__rdl_alloc_error_handler",
            _ => name,
        };
        self.runtime_definitions.get(target).copied()
    }

    fn declaration_symbol(
        &mut self,
        key: ItemKey,
        info: IndexedItem<'n>,
        meta: &crate::lower::ParsedFnMeta<'_, '_>,
        has_body: bool,
    ) -> Result<Result<Option<&'n NativeName<'n>>, Text<'n>>, BootstrapError<'n>> {
        let foreign = info.foreign_abi.is_some();
        let raw = match meta.symbol {
            Some((attr, written)) if foreign || attr == "export_name" => {
                match self.symbol_value(key, info, attr, written) {
                    Ok(name) => name,
                    Err(why) if foreign => return Ok(Err(why)),
                    Err(why) => return Err(BootstrapError::Front(why)),
                }
            }
            Some(_) | None => {
                if !foreign && !meta.no_mangle { return Ok(Ok(None)); }
                let Some(name) = info.name else { return Ok(Ok(None)); };
                blaze_scope::task::unraw(name)
            }
        };
        // Compute the lookup key on the coordinator. Frozen workers never allocate
        // in the shared arena when selecting a foreign call's local definition.
        let native = native_name(self.darwin, raw, self.bump);
        let symbol = Symbol::of_name(native);
        if !foreign && has_body {
            if self.export_roots.is_some() && !self.exports.contains_key(&symbol) {
                return Err(BootstrapError::Front(fmt_msg(
                    format_args!("native export {native:?} discovered after binding began in {key:?}"), self.alloc,
                )));
            }
            let first = *self.exports.entry(symbol).or_insert(key);
            if first != key {
                return Err(BootstrapError::Front(fmt_msg(
                    format_args!("duplicate native export {native:?} from {first:?} and {key:?}"), self.alloc,
                )));
            }
        }
        let name: &'n NativeName<'n> = self.bump.alloc_val(NativeName { raw, symbol });
        Ok(Ok(Some(name)))
    }

    fn symbol_value(
        &self,
        item: ItemKey,
        info: IndexedItem<'n>,
        attr: &str,
        written: &str,
    ) -> Result<&'n str, Text<'n>> {
        let krate = self.names.krate(info.krate);
        let row = if blaze_scope::attr_values::is_call(written) && item == to_tc_key(info.scope_key) {
            blaze_scope::attr_values::row(&krate.values, info.scope_key, attr)
        } else {
            None
        };
        let symbol = if let Some(row) = row {
            row.value.map_err(|why| fmt_msg(format_args!("{why}"), self.alloc))?
        } else {
            blaze_expand::attr_literal(written, krate.edition, self.bump).map_err(|why| fmt_msg(
                format_args!("{attr} = {written} on {:?}: {why:?}", info.name), self.alloc,
            ))?
        };
        if symbol.is_empty() || symbol == "\x01" || symbol.as_bytes().contains(&0) {
            return Err(fmt_msg(format_args!("invalid {attr} = {written} on {:?}", info.name), self.alloc));
        }
        Ok(symbol)
    }

    fn const_output(&mut self, owner: ItemKey, context: ConstContext) -> Result<PTy, BootstrapError<'n>> {
        match context {
            ConstContext::Argument(ty) => Ok(ty),
            ConstContext::ArrayLength => self.tys.intern(PNode::Uint(blaze_typeck::UintTy::Usize)).map_err(|why| {
                BootstrapError::Front(fmt_msg(format_args!("array length type in {owner:?}: {why:?}"), self.alloc))
            }),
        }
    }

    /// Replaying a head can expose another nested constant. Never publish a
    /// provisional function signature to the type checker.
    fn defer_signature_const(
        &mut self,
        owner: ItemKey,
        scope: &ParamScope<'n>,
    ) -> Result<(), BootstrapError<'n>> {
        if scope.pending_exprs.is_empty() && scope.pending_bound.is_none() {
            return Ok(());
        }
        let scratch = blaze_own::HeapArena::new();
        let mut keys = Buffer::new_in(scratch.alloc());
        for &(key, range, _, output) in scope.pending_exprs.iter() {
            let output = self.const_output(owner, output)?;
            self.register_anon_const(key, owner, AnonSource::Written(range.raw()), output, 0)?;
            // A bound in a local item's signature is checked as a separate body.
            // It sees the declaration block, including sibling constants and imports.
            if let Some(block) = scope.signature_block {
                self.enclosing_blocks.insert(key, block);
            }
            keys.push(key);
        }
        if let Some(key) = scope.pending_bound {
            keys.push(key);
        }
        let batch = self.bump.alloc_slice_copy(&keys);
        self.pending_signatures.get_mut().insert(owner, PendingHead::Constants(batch));
        Ok(())
    }

    fn settle_signature(
        &mut self,
        item: ItemKey,
        ground: &mut PortableTys<'n>,
        layouts: &mut Layouts<Alloc<'n>>,
        codes: &mut Codes<Alloc<'n>>,
    ) -> Result<(), BootstrapError<'n>> {
        if self.pending_signatures.get_mut().get(&item).is_none() {
            return Ok(());
        }
        if self.settling_signatures.contains(&item) {
            return Err(BootstrapError::Front(fmt_msg(
                format_args!("cyclic signature dependency in {:?} ({item:?})", self.items.get(&item).and_then(|info| info.name)),
                self.alloc,
            )));
        }
        self.settling_signatures.push(item);
        let result = self.settle_signature_inner(item, ground, layouts, codes);
        self.settling_signatures.pop();
        result
    }

    fn settle_signature_inner(
        &mut self,
        item: ItemKey,
        ground: &mut PortableTys<'n>,
        layouts: &mut Layouts<Alloc<'n>>,
        codes: &mut Codes<Alloc<'n>>,
    ) -> Result<(), BootstrapError<'n>> {
        while let Some(pending) = self.pending_signatures.get_mut().get(&item).copied() {
            match pending {
                PendingHead::Dependency(dep) => self.settle_signature(dep, ground, layouts, codes)?,
                PendingHead::ConstParam(decl, index) => {
                    if self.const_param_ty(decl, index).is_none() {
                        return Err(BootstrapError::Front(fmt_msg(
                            format_args!("missing const parameter {index} on {decl:?} in {item:?}"), self.alloc,
                        )));
                    }
                }
                PendingHead::Constants(keys) => {
                    for &key in keys {
                        if self.eval_const_bits(key).is_none() {
                            self.eval_const_settled(key, List::EMPTY, ground, layouts, codes)?;
                        }
                        if self.eval_const_bits(key).is_none() {
                            return Err(BootstrapError::Front(fmt_msg(
                                format_args!("non-scalar bound {key:?} in {item:?}"), self.alloc,
                            )));
                        }
                    }
                }
            }
            self.pending_signatures.get_mut().remove(&item);
            self.advance_lowering_revision()?;
            // Associated declarations inherit Self, parameter bounds, and
            // method attributes from the container. Replay them together.
            let owner = self.indexed_item(item)?.container.unwrap_or(item);
            let info = self.indexed_item(owner)?;
            match info.detail {
                ItemDetail::Impl => self.lower_impl_head(owner, info)?,
                ItemDetail::Trait | ItemDetail::TraitAlias | ItemDetail::Struct
                | ItemDetail::Enum | ItemDetail::Union => {
                    let signature = blaze_own::HeapArena::new();
                    let (zir, marks) = self.signature(info, signature.alloc())?;
                    let mut scope = self.head_parameters(owner, info, &zir.view(), marks)?;
                    if matches!(info.detail, ItemDetail::Trait | ItemDetail::TraitAlias) {
                        let frozen = self.buckets.traits.get(&owner).and_then(|t| t.object_shape);
                        let scope = self.lower_trait_head(owner, info, zir.view(), marks, scope)?;
                        if info.detail == ItemDetail::Trait {
                            self.lower_trait_members(owner, scope)?;
                            // Settling a value signature rebuilds its entire trait.
                            // Supertrait types have already settled before freezing.
                            if let Some(previous) = frozen {
                                let arena = blaze_own::HeapArena::new();
                                let shape = self.buckets.object_digest(owner, self.tys.view(), arena.alloc());
                                if shape != Some(previous) {
                                    return Err(BootstrapError::Front(fmt_msg(
                                        format_args!("settling {item:?} changed frozen trait shape {owner:?}"),
                                        self.alloc,
                                    )));
                                }
                                self.buckets.traits.get_mut(&owner).ok_or_else(|| BootstrapError::Front(fmt_msg(
                                    format_args!("missing replayed trait for {owner:?}"), self.alloc,
                                )))?.object_shape = shape;
                            }
                        }
                    } else {
                        self.lower_adt_head(owner, info, zir.view(), marks, &mut scope)?;
                    }
                }
                ItemDetail::TypeAlias => {
                    if let Some(missing) = self.lower_type_alias_head(owner, info)? {
                        return Err(BootstrapError::Front(fmt_msg(
                            format_args!("missing alias {missing:?} in {:?}", info.name), self.alloc,
                        )));
                    }
                }
                ItemDetail::Static { .. } => self.lower_static_head(owner, info)?,
                ItemDetail::Fn { .. } => {
                    self.lower_fn_head(owner, info, &mut ParamScope::empty(self.alloc), &[])?;
                }
                ItemDetail::Const { .. } => {
                    self.lower_const_head(owner, info, &mut ParamScope::empty(self.alloc), &[])?;
                }
                ItemDetail::Mod { .. } | ItemDetail::Use { .. } | ItemDetail::ExternCrate { .. }
                | ItemDetail::ExternBlock { .. } | ItemDetail::MacroRules { .. } | ItemDetail::MacroDef
                | ItemDetail::MacroCall { .. } | ItemDetail::Variant { .. } | ItemDetail::Field { .. }
                | ItemDetail::Error | ItemDetail::Unhandled { .. } => return Err(BootstrapError::Front(fmt_msg(
                    format_args!("invalid deferred signature {:?}", info.detail), self.alloc,
                ))),
            }
        }
        Ok(())
    }

    fn lower_const_head(
        &mut self,
        tc_key: ItemKey,
        info: IndexedItem<'n>,
        scope: &mut ParamScope<'n>,
        parent_preds: &[PClause],
    ) -> Result<(), BootstrapError<'n>> {
        let signature = blaze_own::HeapArena::new();
        let (zir, marks) = self.signature(info, signature.alloc())?;
        let view = zir.view();
        if view.cfg_out() {
            return Ok(());
        }
        self.index_inherent_visibility(info, scope, &view)?;
        let mut preds = Buffer::with_capacity_in(parent_preds.len(), self.alloc);
        preds.extend_from_slice(parent_preds);
        scope.signature_owner = Some(tc_key);
        scope.signature_block = self.enclosing_blocks.get(&tc_key).copied();
        let value_ty = {
            let ctx = head_ctx!(self, marks, tc_key, self.declaration_imports(tc_key)?);
            collect_generic_params(&view, info.module, &ctx, scope, &mut self.tys, self.alloc)
                .map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("constant parameters for {tc_key:?}: {why:?}"), self.alloc,
                )))?;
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
                .map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("constant type for {tc_key:?}: {why:?}"), self.alloc,
                )))?,
                None => self.tys.intern(PNode::Error).map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("missing constant type for {tc_key:?}, cannot intern error type: {why:?}"), self.alloc,
                )))?,
            };
            lower_predicates(&view, tc_key, info.module, &ctx, scope, &mut self.tys, &mut preds, self.alloc)
                .map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("constant predicates for {tc_key:?}: {why:?}"), self.alloc,
                )))?;
            vty
        };
        self.defer_signature_const(tc_key, scope)?;
        let mut cp = Buffer::with_capacity_in(scope.const_params.len(), self.alloc);
        cp.extend_from_slice(&scope.const_params);
        let mut attrs = TypeAttrs::default();
        attrs.0 |= TypeAttrs::CONST_BODY | TypeAttrs::CONST_INITIALIZER;
        let flags = *view.head.get(head::FLAGS).ok_or_else(|| BootstrapError::Front(fmt_msg(
            format_args!("missing constant flags for {tc_key:?}"), self.alloc,
        )))?;
        let meta = parse_fn_meta(
            &view, flags, signature.alloc(), blaze_zir::parser_edition(self.names.edition(info.krate)),
            self.bump, None,
        ).map_err(|why| BootstrapError::Front(fmt_msg(
            format_args!("constant attributes for {tc_key:?}: {why:?}"), self.alloc,
        )))?;
        attrs.0 |= meta.type_attrs.0 & TypeAttrs::DO_NOT_CONST_CHECK;
        let has_body = (flags & sig::HAS_BODY) != 0;
        self.record_param_names(tc_key, scope);
        self.predicates.insert(tc_key, preds);
        self.const_params.insert(tc_key, cp);
        self.item_attrs.insert(tc_key, attrs);
        let bound = scope.output_pointer_bound(&view);
        if bound.is_some() {
            self.has_bounded_fn_ptrs = true;
            self.enable_call_metadata()?;
        }
        let mut sig = LoweredFnSig::value(value_ty, bound, has_body, self.alloc);
        sig.stability = meta.stability;
        sig.parent_count = scope.parent_count;
        sig.own_count = scope.own_count;
        sig.declared_count = scope.declared_count;
        self.fn_sigs.insert(tc_key, sig);
        Ok(())
    }

    fn lower_static_head(
        &mut self,
        tc_key: ItemKey,
        info: IndexedItem<'n>,
    ) -> Result<(), BootstrapError<'n>> {
        let signature = blaze_own::HeapArena::new();
        let (zir, marks) = self.signature(info, signature.alloc())?;
        let view = zir.view();
        if view.cfg_out() {
            return Ok(());
        }
        let flags = *view.head.get(head::FLAGS).ok_or_else(|| BootstrapError::Front(fmt_msg(
            format_args!("missing static flags for {tc_key:?}"), self.alloc,
        )))?;
        let mutable = (flags & sig::MUT) != 0;
        let has_body = (flags & sig::HAS_BODY) != 0;
        let meta = parse_fn_meta(
            &view, flags, signature.alloc(), blaze_zir::parser_edition(self.names.edition(info.krate)),
            self.bump, None,
        ).map_err(|why| BootstrapError::Front(fmt_msg(
            format_args!("static attributes for {tc_key:?}: {why:?}"), self.alloc,
        )))?;
        let symbol = self.declaration_symbol(tc_key, info, &meta, has_body)?;
        let mut scope = ParamScope::empty(self.alloc);
        scope.signature_owner = Some(tc_key);
        scope.signature_block = self.enclosing_blocks.get(&tc_key).copied();
        let value_ty = {
            let ctx = head_ctx!(self, marks, tc_key, self.declaration_imports(tc_key)?);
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
                .map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("static type for {tc_key:?}: {why:?}"), self.alloc,
                )))?,
                None => self.tys.intern(PNode::Error).map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("missing static type for {tc_key:?}, cannot intern error type: {why:?}"), self.alloc,
                )))?,
            }
        };
        self.defer_signature_const(tc_key, &scope)?;
        let mut attrs = TypeAttrs(meta.type_attrs.0 & TypeAttrs::DO_NOT_CONST_CHECK);
        if has_body {
            attrs.0 |= TypeAttrs::CONST_BODY | TypeAttrs::CONST_INITIALIZER;
        }
        self.item_attrs.insert(tc_key, attrs);
        self.statics.insert(tc_key, StaticItem {
            thread_local: meta.thread_local, mutable, extern_weak: meta.extern_weak,
        });
        let bound = scope.output_pointer_bound(&view);
        if mutable && bound.is_some() {
            return Err(BootstrapError::Front(fmt_msg(
                format_args!("cannot enforce callback bounds on writes to mutable static {tc_key:?}"), self.alloc,
            )));
        }
        if bound.is_some() {
            self.has_bounded_fn_ptrs = true;
            self.enable_call_metadata()?;
        }
        let mut sig = LoweredFnSig::value(value_ty, bound, has_body, self.alloc);
        sig.is_const = has_body;
        sig.stability = meta.stability;
        sig.symbol = symbol;
        self.fn_sigs.insert(tc_key, sig);
        Ok(())
    }

    fn collect_member_keys(&self, krate: usize, owner_scope_key: ScopeItemKey) -> Buffer<'n, ItemKey> {
        let mut out = Buffer::new_in(self.alloc);
        if let Some(members) = self.names.krate(krate).tables.members.get(&owner_scope_key) {
            for m in members.iter() {
                out.push(to_tc_key(m.key));
            }
        }
        out
    }

    fn signature_pending(&self, item: ItemKey) -> bool {
        match &self.frozen_heads {
            Some(heads) => heads.get(&item).is_some(),
            None => self.pending_signatures.borrow().get(&item).is_some(),
        }
    }

    fn const_kind(&self, item: ItemKey) -> FnKind {
        if let Some(&(adt, variant)) = self.ctor_fns.get(&item) {
            return FnKind::Ctor { adt, variant };
        }
        if self.signature_pending(item) {
            return FnKind::Missing(blaze_consteval::Fact::Signature);
        }
        if let Some(sig) = self.fn_sigs.get(&item) {
            if self.panic_langs.contains_key(&item) {
                return FnKind::Panic;
            }
            // Read the declared marker, including optional intrinsics with a Rust body.
            if self.item_attrs.get(&item).is_some_and(|a| a.0 & TypeAttrs::INTRINSIC != 0) {
                let Some(name) = self.items.get(&item).and_then(|i| i.name) else {
                    return FnKind::Missing(blaze_consteval::Fact::IntrinsicName);
                };
                match BuiltinIntrinsic::named(name) {
                    Ok(which) => return FnKind::Intrinsic(which),
                    Err(_) if !sig.has_body => return FnKind::UnknownIntrinsic,
                    Err(_) => {}
                }
            }
            if sig.is_const {
                return FnKind::Const;
            }
        }
        FnKind::NotConst
    }

    /// Both the checker and evaluator ask against the caller's crate and signature.
    fn unstable_feature(&self, owner: ItemKey, callee: ItemKey) -> Option<Name> {
        let gate = self.fn_sigs.get(&callee)?.stability.unstable?;
        let feature = Name::of(gate.feature);
        let caller = self.fn_sigs.get(&owner);
        if self.item_attrs.get(&owner).is_some_and(|a| a.do_not_const_check()) {
            return None;
        }
        if let Some(sig) = caller {
            let allowed = &sig.stability.allowed;
            if allowed.contains(&feature) || gate.implied_by.is_some_and(|by| allowed.contains(&Name::of(by))) {
                return None;
            }
        }
        let declaration = self.anon_consts.get(&owner).map_or(owner, |&(parent, _)| parent);
        if let Some(info) = self.items.get(&declaration) {
            let root = self.names.krate(info.krate).crate_root.as_ref();
            let enabled = |name: &str| root.features.binary_search(&name).is_ok();
            if enabled(gate.feature) || gate.implied_by.is_some_and(enabled) {
                return None;
            }
            if enabled("staged_api") {
                let same_crate = self.items.get(&callee).is_some_and(|i| i.krate == info.krate);
                let same_gate = caller.and_then(|s| s.stability.unstable).is_some_and(|g| g.feature == gate.feature);
                if same_crate || same_gate {
                    return None;
                }
            }
        }
        Some(feature)
    }

    // Reads::fn_facts can reuse the rooted signature only if all four
    // optional metadata columns are absent. Gate before the map lookup.
    fn call_metadata(&self, item: ItemKey) -> Option<&LoweredFnSig<'n>> {
        if !self.needs_call_metadata {
            return None;
        }
        self.fn_sigs.get(&item)
    }

    fn fn_sig_view(&self, item: ItemKey) -> Option<FnSig<'_>> {
        let s = self.fn_sigs.get(&item)?;
        let FnSigMeta { fn_mode, c_variadic, legacy_const_generics } = s.sig_meta();
        Some(FnSig {
            fn_mode,
            parent_count: s.parent_count,
            own_count: s.own_count,
            declared_count: s.declared_count,
            self_param: s.self_param,
            header: s.header,
            c_variadic: c_variadic.is_some(),
            legacy_const_generics,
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
    fn find_main(&self, bin_krate: usize) -> Result<ItemKey, BootstrapError<'n>> {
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
        self.fn_sigs.get(&main_key).filter(|_| {
            self.items.get(&main_key).is_some_and(|info| matches!(info.detail, ItemDetail::Fn { .. }))
        }).ok_or_else(|| {
            BootstrapError::Front(fmt_msg(
                format_args!(
                    "resolved `main` in `{}` is not a lowered function item",
                    self.names.krate(bin_krate).name
                ),
                self.alloc,
            ))
        })?;
        Ok(main_key)
    }

    /// Keep both entry roots on the ordinary instance walk. A Rust aggregate
    /// return may require a hidden result pointer even when its size is one byte.
    fn windows_entry(
        &self,
        item: ItemKey,
        output: PTy,
        ground: &mut PortableTys<'n>,
        seen: &mut Reachability<'_, 'n>,
        alloc: Alloc<'n>,
    ) -> Result<Entry, BootstrapError<'n>> {
        let refuse = |why: &str| BootstrapError::Front(fmt_msg(format_args!("invalid `main`: {why}"), alloc));
        let sig = self.fn_sigs.get(&item).ok_or_else(|| refuse("missing signature"))?;
        if !sig.has_body || sig.parent_count != 0 || sig.own_count != 0 || sig.header.c_variadic
            || !sig.using_params.is_empty() || sig.is_track_caller
        {
            return Err(refuse("expected a non-generic definition without variadic or implicit parameters"));
        }
        let callees = Callees::new(alloc);
        let row = seen.enqueue(self, Instance { item, args: List::EMPTY }, ground, &callees)?;
        let (key, _) = seen.queue[row];
        let main = Symbol(key.0.0);
        let scratch = seen.scratch.alloc();
        let node = ground.view().node(output).map_err(|_| refuse("missing ground return type"))?;
        use blaze_typeck::Abi;
        match sig.header.abi {
            Abi::C | Abi::CUnwind | Abi::System | Abi::SystemUnwind => {
                if !matches!(node, PNode::Int(blaze_typeck::IntTy::I32) | PNode::Never) {
                    return Err(refuse("C entry must return i32 or !"));
                }
                return Ok(Entry::CMain { main });
            }
            Abi::Rust => {}
            Abi::RustCall | Abi::LlvmIntrinsic | Abi::Swift | Abi::Aapcs | Abi::AapcsUnwind
            | Abi::AvrInterrupt | Abi::AvrNonBlockingInterrupt | Abi::Cdecl | Abi::CdeclUnwind
            | Abi::CmseNonsecureCall | Abi::CmseNonsecureEntry | Abi::Custom | Abi::EfiApi | Abi::Fastcall
            | Abi::FastcallUnwind | Abi::GpuKernel | Abi::Msp430Interrupt | Abi::PtxKernel | Abi::RiscvInterruptM
            | Abi::RiscvInterruptS | Abi::RustCold | Abi::RustInvalid | Abi::RustPreserveNone | Abi::Stdcall
            | Abi::StdcallUnwind | Abi::SysV64 | Abi::SysV64Unwind | Abi::RustTail | Abi::Thiscall
            | Abi::ThiscallUnwind | Abi::Vectorcall | Abi::VectorcallUnwind | Abi::Win64 | Abi::Win64Unwind
            | Abi::X86Interrupt => return Err(refuse("unsupported entry ABI")),
        }
        if !sig.inputs.is_empty() || sig.header.safety != blaze_typeck::Safety::Safe {
            return Err(refuse("expected a safe Rust function with no arguments"));
        }
        if !self.std_linked {
            if matches!(node, PNode::Tuple(fields) if fields.len == 0) || matches!(node, PNode::Never) {
                return Ok(Entry::RustMain { main });
            }
            return Err(refuse("Rust entry without std must return () or !"));
        }
        let start = self.langs_by_name.get("start").copied()
            .ok_or_else(|| refuse("linked std has no `start` lang item"))?;
        let termination = self.langs_by_name.get("termination").copied()
            .ok_or_else(|| refuse("linked std has no `termination` lang item"))?;
        if !holds(self, termination, &[output], ground, scratch).map_err(|error| {
            BootstrapError::Typeck(fmt_msg(format_args!("checking `main` return type for Termination: {error:?}"), alloc))
        })? {
            return Err(refuse("return type does not implement std::process::Termination"));
        }
        let args = ground.intern_list(&[output]).map_err(|error| BootstrapError::Build(fmt_msg(
            format_args!("interning lang_start arguments: {error:?}"), alloc,
        )))?;
        let row = seen.enqueue(self, Instance { item: start, args }, ground, &callees)?;
        let (key, _) = seen.queue[row];
        let lang_start = Symbol(key.0.0);
        Ok(Entry::LangStart { lang_start, main })
    }

    /// Foreign declarations bind in the surrounding block, including its
    /// nested functions. Lower each head once with the enclosing ABI.
    fn register_local_externs(
        &mut self,
        item: ItemKey,
        info: IndexedItem<'n>,
        view: &ZirBodyView<'_>,
        local: form::LocalItem,
        scope: ScopeId,
        module: ScopeItemKey,
    ) -> Result<(), BootstrapError<'n>> {
        let alloc = self.alloc;
        let c = self.names.krate(info.krate);
        let malformed = || BootstrapError::Front(fmt_msg(
            format_args!("invalid local extern block in {:?} at {:?}", info.name, local.range), alloc,
        ));
        let (block, local_marks) = self.local_item_source(info, view, local)?;
        let outline = blaze_zir::file_items::outline_item(block, c.edition, alloc);
        let mut top = outline.children(None);
        let Some((block_idx, parent)) = top.next() else { return Err(malformed()) };
        let ItemDetail::ExternBlock { abi } = parent.detail else { return Err(malformed()) };
        if !outline.errors().is_empty() || top.next().is_some() {
            return Err(malformed());
        }
        let block_attrs = blaze_scope::task::item_attrs(&c.cfg, &outline, parent, block, alloc);
        if !block_attrs.cfg_ok {
            return Ok(());
        }
        let written = abi.map_or("", |range| parent.text(block, range));
        let abi = extern_block_abi(written, c.edition, alloc).ok_or_else(|| {
            BootstrapError::Front(fmt_msg(format_args!(
                "invalid local ABI {written:?} in {:?} at {:?}", info.name, local.range,
            ), alloc))
        })?;
        let block_key = local_value_key(item, local);
        let scope_key = self.item_owner(info)?;
        for (_, child) in outline.children(Some(block_idx)) {
            let attrs = blaze_scope::task::item_attrs(&c.cfg, &outline, child, block, alloc);
            if !attrs.cfg_ok || !matches!(child.detail, ItemDetail::Fn { .. } | ItemDetail::Static { .. }) {
                continue;
            }
            let spelling = child.text(block, child.name.ok_or_else(malformed)?);
            let name = blaze_scope::task::unraw(spelling);
            let text = block.get(crate::index(child.range.start)..crate::index(child.range.end)).ok_or_else(malformed)?;
            let key = anon_const_key(block_key, 11, child.range.start);
            if self.items.get(&key).is_some() {
                // The export pass filed this declaration and its lexical binding.
                continue;
            }
            if let Some(dll) = block_attrs.raw_dylib {
                self.raw_dylibs.insert(key, dll);
            }
            let decl = IndexedItem {
                scope_key,
                krate: info.krate,
                module,
                detail: child.detail,
                foreign_abi: Some(abi),
                name: Some(name),
                text,
                container: None,
                written_by: info.written_by,
                local_marks,
                local_location: None,
            };
            self.enclosing_blocks.insert(key, (item, scope));
            if matches!(child.detail, ItemDetail::Static { .. }) {
                self.lower_static_head(key, decl)?;
            } else {
                let mut params = ParamScope::empty(alloc);
                if self.lower_fn_head(key, decl, &mut params, &[])?.is_none() {
                    self.enclosing_blocks.remove(&key);
                    continue;
                }
                if attrs.lang == Some("panic_impl") {
                    self.panic_declarations.push(key);
                }
            }
            self.items.insert(key, decl);
            self.block_value_names.insert(Name::of(name), name);
            self.block_values.insert((item, scope.0, Name::of(name)), key);
        }
        Ok(())
    }

    /// Names is immutable. Only the module part of a body's trait set is shared.
    fn module_traits(
        &mut self,
        module: ScopeItemKey,
        glob_caller: Option<ScopeItemKey>,
        scratch: Alloc<'_>,
    ) -> Result<&'n [ItemKey], blaze_scope::names::PathError> {
        let key = (module, glob_caller);
        if let Some(&traits) = self.module_traits.get(&key) {
            return Ok(traits);
        }
        let scope_keys = match glob_caller {
            None => self.names.traits_in_scope(module, scratch)?,
            Some(caller) => self.names.traits_exported_for(module, caller, scratch)?,
        };
        let mut traits = Buffer::with_capacity_in(scope_keys.len(), scratch);
        for &item in scope_keys.iter() {
            traits.push(to_tc_key(item));
        }
        traits.sort_unstable();
        traits.dedup();
        let frozen: &'n [ItemKey] = self.bump.alloc_slice_copy(&traits);
        self.module_traits.insert(key, frozen);
        Ok(frozen)
    }

    /// A `use` alone does not give a block a module in Names. Read its leaves
    /// at the block's site, retaining macro marks and the enclosing block's
    /// traits. Sibling scopes must not see each other's imports.
    fn index_block_imports(
        &mut self,
        owner: ItemKey,
        info: IndexedItem<'n>,
        modules: &[ScopeItemKey],
        view: &ZirBodyView<'_>,
        uses: &mut BlockUses<'n>,
    ) -> Result<(), BootstrapError<'n>> {
        let alloc = self.alloc;
        let invalid = || BootstrapError::Front(fmt_msg(
            format_args!("invalid trait scope in {:?}", info.name), alloc,
        ));
        let arena = blaze_own::HeapArena::new();
        let scratch = arena.alloc();
        let mut outer_traits: &'n [ItemKey] = &[];
        let mut outer_imports: &'n [BlockImport<'n>] = &[];
        if let Some(&(outer, block)) = self.enclosing_blocks.get(&owner) {
            outer_traits = *self.block_traits.get(&outer)
                .and_then(|sets| sets.get(crate::index(block.0))).ok_or_else(invalid)?;
            outer_imports = *self.block_imports.get(&outer)
                .and_then(|sets| sets.get(crate::index(block.0))).ok_or_else(invalid)?;
        }
        let traits = self.module_traits(info.module, None, scratch).map_err(|why| {
            BootstrapError::Front(fmt_msg(
                format_args!("traits in module of {:?}: {why:?}", info.name), alloc,
            ))
        })?;
        let root: &'n [ItemKey] = if outer_traits.is_empty() {
            traits
        } else if traits.is_empty() || outer_traits == traits {
            outer_traits
        } else {
            let mut base = Buffer::with_capacity_in(outer_traits.len() + traits.len(), scratch);
            base.extend_from_slice(outer_traits);
            base.extend_from_slice(traits);
            base.sort_unstable();
            base.dedup();
            self.bump.alloc_slice_copy(&base)
        };
        let mut sets: Buffer<'n, &'n [ItemKey]> = Buffer::with_capacity_in(modules.len(), alloc);
        let mut imports: Buffer<'n, &'n [BlockImport<'n>]> = Buffer::with_capacity_in(modules.len(), alloc);
        for (i, &site) in modules.iter().enumerate() {
            let id = ScopeId(u32::try_from(i).map_err(|_| invalid())?);
            let block = view.scope(id).map_err(|why| BootstrapError::Front(fmt_msg(
                format_args!("trait scope in {:?} (scope): {why:?}", info.name), alloc,
            )))?;
            let inherited = match block.parent {
                Some(p) => *sets.get(crate::index(p.0)).ok_or_else(invalid)?,
                None => root,
            };
            let mut added = Buffer::new_in(scratch);
            let parent_imports = match block.parent {
                Some(p) => *imports.get(crate::index(p.0)).ok_or_else(invalid)?,
                None => outer_imports,
            };
            let mut declarations = Buffer::new_in(scratch);
            let mut named = Buffer::new_in(scratch);
            let mut globs = Buffer::new_in(scratch);
            for &row in view.rows(block.items).map_err(|why| BootstrapError::Front(fmt_msg(
                format_args!("trait scope in {:?} (items): {why:?}", info.name), alloc,
            )))? {
                let local = view.local_item(row).map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("trait scope in {:?} (local item): {why:?}", info.name), alloc,
                )))?;
                let syntax = blaze_zir::syntax_kind(local.syntax);
                if declares_block_type(syntax) {
                    // A block module knows the declaration, but not the depth at
                    // which to prefer it over imports. Keep it in lexical order.
                    let raw = view.name_text(local.name.ok_or_else(invalid)?).map_err(|why| BootstrapError::Front(fmt_msg(
                        format_args!("trait scope in {:?} (name): {why:?}", info.name), alloc,
                    )))?;
                    let name: &'n str = self.bump.alloc_str(blaze_scope::task::unraw(raw));
                    let path = Written { kind: PathKind::Plain, segments: &[name] };
                    let types_only = if syntax == parser::SyntaxKind::STRUCT {
                        let ty = self.names.path(site, Namespace::Types, path, scratch).map_err(|why| BootstrapError::Front(fmt_msg(
                            format_args!("trait scope in {:?} (constructor path): {why:?}", info.name), alloc,
                        )))?;
                        self.names.ctor(ty.def.key).is_none()
                    } else {
                        true
                    };
                    declarations.push(BlockImport {
                        name: Some(Name::of(name)), types_only, site, kind: PathKind::Plain,
                        segments: self.bump.alloc_slice_copy(&[name]),
                    });
                    if syntax == parser::SyntaxKind::TRAIT {
                        let tr = self.names.path(site, Namespace::Types, path, scratch).map_err(|why| BootstrapError::Front(fmt_msg(
                            format_args!("trait scope in {:?} (trait path): {why:?}", info.name), alloc,
                        )))?;
                        if tr.def.kind != DefKind::Trait { return Err(invalid()); }
                        added.push(to_tc_key(tr.def.key));
                    }
                    continue;
                }
                if syntax != parser::SyntaxKind::USE { continue; }
                let text = view.text_at(local.range).map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("trait scope in {:?} (import text): {why:?}", info.name), alloc,
                )))?;
                for &(form, import) in uses.read(view, local.range, site).ok_or_else(invalid)? {
                    let import = uses.expand_head(view, id, Some(modules), import).ok_or_else(|| {
                        BootstrapError::Front(fmt_msg(
                            format_args!("cyclic or invalid block import {text:?} in {:?}", info.name), alloc,
                        ))
                    })?;
                    if import.name.is_some() {
                        named.push(import);
                    } else if matches!(form, UseForm::Glob) {
                        globs.push(import);
                    }
                    // An alias can change the path's starting module, but the
                    // importing block is still the caller for visibility.
                    let caller = site;
                    let site = import.site;
                    let written = Written { kind: import.kind, segments: import.segments };
                    let resolved = match self.names.path(site, Namespace::Types, written, scratch) {
                        Ok(r) => r,
                        Err(why) => {
                            // Value and macro imports do not add candidate traits.
                            if self.names.path(site, Namespace::Values, written, scratch).is_ok()
                                || self.names.path(site, Namespace::Macros, written, scratch).is_ok()
                            {
                                continue;
                            }
                            return Err(BootstrapError::Front(fmt_msg(
                                format_args!("block import {text:?} in {:?}: {why:?}", info.name), alloc,
                            )));
                        }
                    };
                    if resolved.def.kind == DefKind::Enum { continue; }
                    let def = resolved.whole(import.segments.len()).ok_or_else(invalid)?;
                    match (form, def.kind) {
                        (UseForm::Named { .. }, DefKind::Trait) => added.push(to_tc_key(def.key)),
                        (UseForm::Glob, DefKind::Module) => {
                            let exported = self.module_traits(def.key, Some(caller), scratch).map_err(|why| {
                                BootstrapError::Front(fmt_msg(
                                    format_args!("trait exports for {text:?} in {:?}: {why:?}", info.name), alloc,
                                ))
                            })?;
                            added.extend_from_slice(exported);
                        }
                        (UseForm::Glob, DefKind::Enum | DefKind::Trait | DefKind::Macro(_) | DefKind::Other) => {
                            return Err(invalid());
                        }
                        (UseForm::Named { .. }, DefKind::Module | DefKind::Enum | DefKind::Macro(_) | DefKind::Other) => {}
                    }
                }
            }
            if declarations.is_empty() && named.is_empty() && globs.is_empty() {
                imports.push(parent_imports);
            } else {
                declarations.extend_from_slice(&named);
                declarations.extend_from_slice(&globs);
                declarations.extend_from_slice(parent_imports);
                imports.push(self.bump.alloc_slice_copy(&declarations));
            }
            if added.is_empty() {
                sets.push(inherited);
            } else {
                added.extend_from_slice(inherited);
                added.sort_unstable();
                added.dedup();
                sets.push(self.bump.alloc_slice_copy(&added));
            }
        }
        self.block_traits.insert(owner, sets);
        self.block_imports.insert(owner, imports);
        Ok(())
    }

    /// A local item's signature sees the block declaring it, before its own body exists.
    fn declaration_imports(&self, key: ItemKey) -> Result<&'n [BlockImport<'n>], BootstrapError<'n>> {
        let Some(&(owner, scope)) = self.enclosing_blocks.get(&key) else { return Ok(&[]) };
        self.block_imports.get(&owner).and_then(|sets| sets.get(crate::index(scope.0))).copied()
            .ok_or_else(|| BootstrapError::Front(fmt_msg(
                format_args!("missing declaration scope {scope:?} of {key:?} in {owner:?}"), self.alloc,
            )))
    }

    /// Path argument conversion and the checker must select the same definition.
    /// An associated value such as Struct::new begins in the type namespace.
    fn body_name(
        &self,
        owner: ItemKey,
        scope: ScopeId,
        module: ScopeItemKey,
        ns: PathNs,
        written: Written<'_, &str>,
        alloc: Alloc<'_>,
    ) -> Result<blaze_scope::names::Resolved, blaze_scope::names::Why> {
        // A bare value cannot use the type namespace to recover a constructor
        // that a `use ...::{self}` explicitly excluded.
        let (first, second) = match ns {
            PathNs::Type => (Namespace::Types, Namespace::Values),
            PathNs::Value => (Namespace::Values, Namespace::Types),
        };
        let mut first_err = blaze_scope::names::Why::NotFound;
        for namespace in [first, second] {
            match self.path(Some((owner, scope)), module, namespace, written, alloc) {
                Ok(found) => return Ok(found),
                Err(err) => {
                    if first_err == blaze_scope::names::Why::NotFound {
                        first_err = err.why;
                    }
                }
            }
            if ns == PathNs::Value && written.segments.len() == 1 { break; }
        }
        Err(first_err)
    }

    fn set_active_body(
        &mut self,
        owner: ItemKey,
        modules: &[ScopeItemKey],
        view: &ZirBodyView<'_>,
        body: &TypeckBody,
    ) -> Result<(), BootstrapError<'n>> {
        let alloc = self.alloc;
        let invalid = || BootstrapError::Front(fmt_msg(format_args!("invalid path table in {owner:?}"), alloc));
        self.active_owner = Some(owner);
        self.active_names.clear();
        for i in 0..view.names.len() {
            let idx = NameIdx(u32::try_from(i).map_err(|_| invalid())?);
            if let (Ok(raw), Ok(text)) = (view.name(idx), view.name_text(idx)) {
                let spelling = text.strip_prefix("r#").unwrap_or(text);
                if !spelling.is_empty() && Name::of(spelling) == Name(raw) {
                    self.active_names.insert(Name(raw), Text::from_str_in(spelling, self.alloc));
                }
            }
        }
        // Typeck emits paths in conversion order, independently of ZIR's indices.
        self.active_paths.clear();
        for (i, &ns) in body.path_ns.iter().enumerate() {
            // Projected ranges lose the identity of blocks introduced by a macro.
            let path = body.paths.get(i).ok_or_else(invalid)?;
            let site = *modules.get(crate::index(path.scope.0)).ok_or_else(invalid)?;
            let mut local_def = None;
            if ns == PathNs::Value && path.segments.len == 1 && path.anchor.is_none()
                && !path.inferred_enum
            {
                let name = body.segments.get(crate::index(path.segments.start)).ok_or_else(invalid)?.name;
                if let Some(key) = self.block_value(owner, path.scope, name) {
                    local_def = Some(match self.items.get(&key).ok_or_else(invalid)?.detail {
                        ItemDetail::Fn { .. } => Def::Fn(key),
                        ItemDetail::Static { .. } => Def::Static(key, if self.statics.get(&key).ok_or_else(invalid)?.mutable {
                            Mutbl::Mut
                        } else {
                            Mutbl::Not
                        }),
                        ItemDetail::Const { .. } => Def::Const(key),
                        ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union | ItemDetail::Trait
                        | ItemDetail::TraitAlias | ItemDetail::Impl | ItemDetail::TypeAlias
                        | ItemDetail::Mod { .. } | ItemDetail::Use { .. } | ItemDetail::ExternCrate { .. }
                        | ItemDetail::ExternBlock { .. } | ItemDetail::MacroRules { .. } | ItemDetail::MacroDef
                        | ItemDetail::MacroCall { .. } | ItemDetail::Variant { .. } | ItemDetail::Field { .. }
                        | ItemDetail::Error | ItemDetail::Unhandled { .. } => return Err(BootstrapError::Front(fmt_msg(
                            format_args!("invalid block value {key:?}"), self.alloc,
                        ))),
                    });
                }
            }
            self.active_paths.push((ns, *body.path_marks.get(i).ok_or_else(invalid)?, site, local_def));
        }
        Ok(())
    }

    fn build_param_scope_for(
        &self,
        item: ItemKey,
        body_tys: &mut PortableTys<'n>,
    ) -> Result<ParamScope<'n>, BootstrapError<'n>> {
        let mut scope = ParamScope::empty(self.alloc);
        if let Some(params) = self.item_param_names.get(&item) {
            for &(name, index, is_const) in params.iter() {
                scope.push_entry(crate::lower::ParamEntry {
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
        // An explicit type in the body, such as I::IntoIter, can use a
        // parameter bound from the signature. Its arguments live in the
        // signature table, so translate them before resolving projections.
        if let Some(clauses) = self.predicates.get(&item) {
            let source = self.tys.view();
            let bad = |err| BootstrapError::Front(fmt_msg(
                format_args!("copying bounds for {item:?}: {err:?}"), self.alloc,
            ));
            for &clause in clauses.iter() {
                let PClause::Trait { trait_, args } = clause else { continue };
                let params = source.list(args).map_err(bad)?;
                let Some(&first) = params.first() else { continue };
                let PNode::Param(index) = source.node(first).map_err(bad)? else { continue };
                let mut values = Buffer::with_capacity_in(params.len(), self.alloc);
                for &param in params {
                    values.push(body_tys.copy_from(source, param, None).map_err(bad)?);
                }
                scope.push_trait_bound(index, trait_, body_tys.intern_list(&values).map_err(bad)?);
            }
        }
        let declaration = self.anon_consts.get(&item).map_or(item, |&(owner, _)| owner);
        if let Some(info) = self.items.get(&declaration) {
            if let Some(container) = info.container.or_else(|| {
                (declaration != item && self.adts.get(&declaration).is_some()).then_some(declaration)
            }) {
                // A body has its own portable table. The impl's Self index only
                // identifies a node in the shared signature table.
                if let Some(&ty) = self.container_self_ty.get(&container) {
                    scope.self_ty = Some(body_tys.copy_from(self.tys.view(), ty, None).map_err(|err| {
                        BootstrapError::Front(fmt_msg(
                            format_args!("copying Self into {:?}: {err:?}", info.name), self.alloc,
                        ))
                    })?);
                }
                if self.buckets.traits.get(&container).is_some() {
                    scope.self_trait = Some(container);
                } else if let Some(header) = self.buckets.impls.get(&container) {
                    if let Some(trait_) = header.trait_ {
                        let bad = |err| BootstrapError::Front(fmt_msg(
                            format_args!("impl arguments in {:?}: {err:?}", info.name), self.alloc,
                        ));
                        let source = self.tys.view();
                        let mut rest = Buffer::new_in(self.alloc);
                        for &ty in source.list(header.trait_args.list()).map_err(bad)? {
                            rest.push(body_tys.copy_from(source, ty, None).map_err(bad)?);
                        }
                        scope.self_impl = Some((trait_, body_tys.intern_list(&rest).map_err(bad)?));
                    }
                }
            }
        }
        Ok(scope)
    }

    /// Only functions indexed before the body walk can be replayed independently.
    /// Block-local functions carry their enclosing declaration's scope key.
    fn is_checkable_function(&self, key: ItemKey) -> bool {
        let Some(info) = self.items.get(&key) else { return false };
        matches!(info.detail, ItemDetail::Fn { .. })
            && to_tc_key(info.scope_key) == key
            && self.fn_sigs.get(&key).map_or(false, |sig| sig.has_body)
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
        let mut res = self.lower_body(item, ground, layouts, codes, None);
        self.active_checking.remove(&item);
        if let Err(BootstrapError::Typeck(message)) = &mut res {
            if self.is_checkable_function(item) {
                append_msg(message, format_args!("\n  replay with --check-item {:032x}", item.0));
            }
        }
        res
    }

    /// Retry grounding only when checking a new owner can publish missing facts.
    fn unchecked_owner<T>(&self, result: &Result<T, BuildError>) -> Option<ItemKey> {
        if let Err(BuildError::OpaqueOwnerUnchecked { owner, .. }
            | BuildError::CoroutineOwnerUnchecked { owner, .. }) = result
        {
            if self.checked_bodies.get(owner).is_none()
                && self.fn_sigs.get(owner).map_or(false, |sig| sig.has_body)
            {
                return Some(*owner);
            }
        }
        None
    }

    fn crate_cfg(&self, krate: usize) -> CrateCfg<'n> {
        CrateCfg(&self.names.krate(krate).cfg)
    }

    /// A member can be written by a call inside the container, or by the expansion
    /// that wrote the container itself. In both cases use the original token marks.
    fn text_marks_for(
        &self,
        info: IndexedItem<'n>,
    ) -> Result<Option<TextMarks<'n>>, BootstrapError<'n>> {
        use blaze_scope::crate_roots::RootsLost;
        use blaze_scope::expansion_origins::OriginsError;

        if info.local_marks.is_some() {
            return Ok(info.local_marks);
        }
        let owner = self.item_owner(info)?;
        let call = match info.written_by {
            Some(call) => call,
            None => match self.names.place(owner).map(|place| place.at) {
                Some(At::Expansion(call)) => call,
                Some(At::File(_)) => return Ok(None),
                None => return Err(BootstrapError::Front(fmt_msg(
                    format_args!("no source location for item {owner:?}"), self.alloc,
                ))),
            },
        };
        let made = self.names.krate(info.krate).expansions.get(&call)
            .and_then(|expansion| expansion.made)
            .ok_or_else(|| BootstrapError::Front(fmt_msg(
                format_args!("missing expansion text for call {call:?}"), self.alloc,
            )))?;
        let column = match made.column {
            Ok(column) => column,
            // As in the names reader, rewritten block shells and unplaced
            // fragments have no rendered token column.
            Err(RootsLost::NoOrigins {
                error: OriginsError::Rewritten { .. } | OriginsError::Unplaced { .. },
            }) => return Ok(None),
            Err(error) => return Err(BootstrapError::Front(fmt_msg(
                format_args!("expansion marks for {call:?}: {error}"), self.alloc,
            ))),
        };
        Ok(Some(TextMarks { text: made.text, column }))
    }

    fn item_marks(
        &self,
        info: IndexedItem<'n>,
    ) -> Result<Option<ItemMarks<'n>>, BootstrapError<'n>> {
        let Some(marks) = self.text_marks_for(info)? else { return Ok(None) };
        ItemMarks::of(info.text, marks)
            .map(Some)
            .map_err(|error| BootstrapError::Front(fmt_msg(
                format_args!("expansion marks for {:?}: {error}", info.name), self.alloc,
            )))
    }

    fn item_owner(&self, info: IndexedItem<'n>) -> Result<ScopeItemKey, BootstrapError<'n>> {
        match info.container {
            None => Ok(info.scope_key),
            Some(key) => self.items.get(&key).map(|owner| owner.scope_key).ok_or_else(|| {
                BootstrapError::Front(fmt_msg(
                    format_args!("missing container {:032x} for {:?}", key.0, info.name), self.alloc,
                ))
            }),
        }
    }

    /// Resolve nearest block first. A nested item sees enclosing items but
    /// has an independent scope tree and cannot capture local variables.
    fn block_value(&self, mut owner: ItemKey, mut scope: ScopeId, name: Name) -> Option<ItemKey> {
        let spelling = *self.block_value_names.get(&name)?;
        let written = Written { kind: PathKind::Plain, segments: &[spelling] };
        loop {
            if let Some(parents) = self.block_parents.get(&owner) {
                let imports = self.block_imports.get(&owner)?;
                let mut at = Some(scope);
                while let Some(id) = at {
                    if let Some(&value) = self.block_values.get(&(owner, id.0, name)) {
                        return Some(value);
                    }
                    at = *parents.get(crate::index(id.0))?;
                    let visible = *imports.get(crate::index(id.0))?;
                    let inherited = match at {
                        Some(parent) => *imports.get(crate::index(parent.0))?,
                        None => match self.declaration_imports(owner) {
                            Ok(outer) => outer,
                            Err(_) => return None,
                        },
                    };
                    let here = visible.get(..visible.len().checked_sub(inherited.len())?)?;
                    // Imported definitions go through normal path resolution,
                    // which also handles constructors and variants.
                    if imported_path(self.names, here, Namespace::Values, written, self.alloc).is_some() {
                        return None;
                    }
                }
            }
            let &(outer, block) = self.enclosing_blocks.get(&owner)?;
            owner = outer;
            scope = block;
        }
    }

    /// Expanded declarations and anonymous constants outlive this ZIR view.
    fn expansion_source(
        &self,
        owner: IndexedItem<'n>,
        view: &ZirBodyView<'_>,
        range: BodyRange,
    ) -> Result<TextMarks<'n>, BootstrapError<'n>> {
        let alloc = self.alloc;
        let invalid = |stage: &str| BootstrapError::Front(fmt_msg(
            format_args!("invalid expansion ({stage}) in {:?} at {range:?}: {:?}", owner.name, view.text_at(range)),
            alloc,
        ));
        use blaze_expand::origin_column::OriginsRef;
        use blaze_zir::body::mark_site::{column_of_copy, root_mark};
        let source = view.text_at(range).map_err(|why| BootstrapError::Front(fmt_msg(
            format_args!("expansion in {:?} at {range:?} (source): {why:?}", owner.name), alloc,
        )))?;
        let mut marks = with alloc = alloc { view.marks_in(range) }.map_err(|why| BootstrapError::Front(fmt_msg(
            format_args!("expansion in {:?} at {range:?} (marks): {why:?}", owner.name), alloc,
        )))?;
        // A body expansion spells $crate literally. A standalone item uses
        // the crate keyword with an opaque definition-site root mark. Keep
        // byte offsets unchanged for all following tokens.
        let mut rendered = Text::new_in(alloc);
        let mut from = 0;
        for (start, mark) in marks.as_mut_slice().iter_mut() {
            let at = crate::index(*start);
            let rest = source.get(at..).ok_or_else(|| invalid("mark offset"))?;
            if rest.strip_prefix("$crate").map_or(false, |after| after.trim_start().starts_with("::")) {
                rendered.push_str(source.get(from..at).ok_or_else(|| invalid("mark order"))?);
                rendered.push_str("crate ");
                from = at + 6;
                *mark = root_mark(mark.site.krate, mark.edition);
            }
        }
        rendered.push_str(source.get(from..).ok_or_else(|| invalid("mark end"))?);
        let text: &'n str = self.bump.alloc_str(rendered.as_str());
        let bytes = with alloc = alloc { column_of_copy(text, &marks) }.map_err(|why| BootstrapError::Front(fmt_msg(
            format_args!("expansion in {:?} at {range:?} (column): {why:?}", owner.name), alloc,
        )))?;
        let stored = self.bump.alloc_slice_copy(&bytes);
        bytes.drop_with(alloc);
        let (column, _) = OriginsRef::open(stored).map_err(|why| BootstrapError::Front(fmt_msg(
            format_args!("expansion in {:?} at {range:?} (decode): {why:?}", owner.name), alloc,
        )))?;
        Ok(TextMarks { text, column })
    }

    fn local_item_source(
        &self,
        owner: IndexedItem<'n>,
        view: &ZirBodyView<'_>,
        local: form::LocalItem,
    ) -> Result<(&'n str, Option<TextMarks<'n>>), BootstrapError<'n>> {
        if local.range.in_expansion() {
            let marks = self.expansion_source(owner, view, local.range)?;
            return Ok((marks.text, Some(marks)));
        }
        let invalid = || BootstrapError::Front(fmt_msg(
            format_args!("invalid local item in {:?} at {:?}", owner.name, local.range), self.alloc,
        ));
        let range = view.item_relative(local.range).ok_or_else(invalid)?;
        let text = owner.text.get(crate::index(range.start)..crate::index(range.end)).ok_or_else(invalid)?;
        Ok((text, owner.local_marks))
    }

    /// Block items have independent signatures and cannot capture outer generics.
    fn register_local_value(
        &mut self,
        owner: IndexedItem<'n>,
        view: &ZirBodyView<'_>,
        parent_item: ItemKey,
        block: ScopeId,
        modules: &[ScopeItemKey],
        local: form::LocalItem,
    ) -> Result<ItemKey, BootstrapError<'n>> {
        let key = local_value_key(parent_item, local);
        if self.items.get(&key).is_some() { return Ok(key); }
        let alloc = self.alloc;
        let invalid = |stage: &str| BootstrapError::Front(fmt_msg(
            format_args!("invalid local item ({stage}) in {:?} at {:?}", owner.name, local.range), alloc,
        ));
        let krate = self.names.krate(owner.krate);
        let module = *modules.get(crate::index(block.0)).ok_or_else(|| invalid("module"))?;
        let (text, local_marks) = self.local_item_source(owner, view, local)?;
        let outline = blaze_zir::file_items::outline_item(text, krate.edition, self.alloc);
        let mut children = outline.children(None);
        let (_, row) = children.next().ok_or_else(|| invalid("declaration"))?;
        if !matches!(row.detail, ItemDetail::Const { .. } | ItemDetail::Fn { .. } | ItemDetail::Static { .. }) || !outline.errors().is_empty()
            || children.next().is_some()
        {
            return Err(invalid("outline"));
        }
        let scope_key = self.item_owner(owner)?;
        let parent = owner.local_location
            .or_else(|| self.locations.locate(owner.krate, scope_key, owner.text));
        let local_location = match parent {
            Some((mut loc, false)) => {
                let at = view.site(local.range).map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("local item in {:?} at {:?} (caller site): {why:?}", owner.name, local.range), alloc,
                )))?;
                loc.offset = loc.offset.checked_add(at.start).ok_or_else(|| invalid("location overflow"))?;
                Some((loc, local.range.in_expansion()))
            }
            Some((loc, true)) => Some((loc, true)),
            None => None,
        };
        let info = IndexedItem {
            scope_key,
            krate: owner.krate,
            module,
            detail: row.detail,
            foreign_abi: None,
            name: Some(row.text(text, row.name.ok_or_else(|| invalid("name"))?)),
            text,
            container: None,
            written_by: owner.written_by,
            local_marks,
            local_location,
        };
        // A rendered block already supplied this head during the module pass.
        // Its source occurrence and the module copy denote one definition.
        let parent = view.scope(block).map_err(|why| BootstrapError::Front(fmt_msg(
            format_args!("local item in {:?} at {:?} (scope): {why:?}", owner.name, local.range), alloc,
        )))?.parent;
        let inherited = match parent {
            Some(id) => *modules.get(crate::index(id.0)).ok_or_else(|| invalid("parent module"))?,
            None => owner.module,
        };
        if module != inherited {
            if let Some(rendered) = BodyScopes::rendered_value(self, info) {
                let filed = to_tc_key(rendered);
                if self.items.get(&filed).is_some() {
                    return Ok(filed);
                }
            }
        }
        self.enclosing_blocks.insert(key, (parent_item, block));
        let mut scope = ParamScope::empty(alloc);
        if matches!(row.detail, ItemDetail::Fn { .. }) {
            self.lower_fn_head(key, info, &mut scope, &[])?;
        } else if matches!(row.detail, ItemDetail::Static { .. }) {
            self.lower_static_head(key, info)?;
        } else {
            self.lower_const_head(key, info, &mut scope, &[])?;
        }
        self.items.insert(key, info);
        Ok(key)
    }

    /// Scope indexes rendered modules, but a plain block (including one inside
    /// an expression macro) is private to ZIR. Expand potential item writers
    /// before binding any foreign references, even in unreachable functions.
    fn index_block_exports(
        &mut self,
        ground: &mut PortableTys<'n>,
        layouts: &mut Layouts<Alloc<'n>>,
        codes: &mut Codes<Alloc<'n>>,
        work: Alloc<'_>,
    ) -> Result<&'n [ItemKey], BootstrapError<'n>> {
        use blaze_scope::surface::{BodyAt, Plant, file_surface_placed};
        let macro_users = export_macro_users(self.names, &self.code_crates, work)?;
        let mut pending: Buffer<'_, ItemKey> = Buffer::new_in(work);
        for (&item, info) in self.items.iter() {
            if matches!(info.detail, ItemDetail::Fn { .. } | ItemDetail::Const { .. } | ItemDetail::Static { .. })
                && (export_spelling(info.text)
                    || (info.text.contains('!') && (info.text.contains("include")
                        || *macro_users.get(info.krate).ok_or_else(|| BootstrapError::Front(fmt_msg(
                            format_args!("missing macro usage for crate {} in {item:?}", info.krate), self.alloc,
                        )))?)))
                && self.fn_sigs.get(&item).map_or(false, |sig| sig.has_body)
            {
                pending.push(item);
            }
        }
        pending.sort_unstable();
        let mut visited: Set<ItemKey, FixedState, Alloc<'_>> =
            Set::new(SetOpts { hasher: FixedState, alloc: work, capacity: None });
        let mut scratch = blaze_own::HeapArena::new();
        while let Some(item) = pending.pop() {
            if !visited.insert(item) { continue; }
            let info = self.indexed_item(item)?;
            let text = info.text;
            scratch.reset();
            let krate = self.names.krate(info.krate);
            let owner = BodyScopes::block_owner(self, item, info);
            // BodyNames has neither the call range needed to select a
            // rendered block nor the hygiene marks of generated tokens.
            // In those cases only BodyScopes can answer at the actual site.
            let Some(owner) = owner else {
                self.lower_body(item, ground, layouts, codes, Some(&mut pending))?;
                continue;
            };
            let blocks = blaze_scope::task::key_of(krate.key, owner, "blocks", "", 0);
            if krate.expansions.get(&blocks).is_some() || self.item_marks(info)?.is_some() {
                self.lower_body(item, ground, layouts, codes, Some(&mut pending))?;
                continue;
            }
            let read = ExportSurface {
                names: self.names, scratch: scratch.alloc(),
                uncertain: core::cell::Cell::new(false),
            };
            let len = u32::try_from(text.len()).map_err(|_| BootstrapError::Front(fmt_msg(
                format_args!("export scan exceeds the source range for {item:?}"), self.alloc,
            )))?;
            let body = BodyAt { range: blaze_surface::Range::new(0, len), module: info.module };
            let surface = file_surface_placed(
                &read, self.names.root(info.krate), text, &[body.with_owner(owner)], Plant::None, scratch.alloc(),
            );
            if read.uncertain.get() || surface.is_surface(0) {
                self.lower_body(item, ground, layouts, codes, Some(&mut pending))?;
            }
        }
        // Replay of a settled head may confirm an existing name, but cannot
        // introduce a new definition after an alias could have been bound.
        for (_, &item) in self.exports.iter() {
            pending.push(item);
        }
        pending.sort_unstable();
        for &item in pending.iter() {
            let sig = self.fn_sigs.get(&item).ok_or_else(|| BootstrapError::Front(fmt_msg(
                format_args!("missing export signature for {item:?}"), self.alloc,
            )))?;
            if sig.parent_count != 0 || sig.own_count != 0 {
                return Err(BootstrapError::Front(fmt_msg(
                    format_args!("generic item {item:?} has no single native export"), self.alloc,
                )));
            }
        }
        let roots: &'n [ItemKey] = self.bump.alloc_slice_copy(&pending);
        self.export_roots = Some(roots);
        Ok(roots)
    }

    fn lower_body(
        &mut self,
        item: ItemKey,
        ground: &mut PortableTys<'n>,
        layouts: &mut Layouts<Alloc<'n>>,
        codes: &mut Codes<Alloc<'n>>,
        mut declarations: Option<&mut Buffer<'_, ItemKey>>,
    ) -> Result<(), BootstrapError<'n>> {

        if declarations.is_none() {
            self.settle_signature(item, ground, layouts, codes)?;
        }
        let (owner, source) = match self.anon_consts.get(&item) {
            Some(&(owner, source)) => (owner, Some(source)),
            None => (item, None),
        };
        let Some(mut info) = self.items.get(&owner).copied() else {
            return Err(BootstrapError::Front(fmt_msg(
                format_args!("cannot check unknown item {:032x}", owner.0), self.alloc,
            )));
        };
        let anon_range = match source {
            None => None,
            Some(AnonSource::Written(range)) => Some(range),
            Some(AnonSource::Expanded { marks, range, call, module }) => {
                let scope_key = self.item_owner(info)?;
                let location = info.local_location
                    .or_else(|| self.locations.locate(info.krate, scope_key, info.text));
                info.local_location = match location {
                    Some((mut loc, false)) => {
                        loc.offset = loc.offset.checked_add(call).ok_or_else(|| BootstrapError::Front(fmt_msg(
                            format_args!("anonymous constant position overflow in {:?}", info.name), self.alloc,
                        )))?;
                        Some((loc, true))
                    }
                    Some((loc, true)) => Some((loc, true)),
                    None => None,
                };
                info.module = module;
                info.text = marks.text;
                info.local_marks = Some(marks);
                Some(range)
            }
        };
        let (krate, module, text) = (info.krate, info.module, info.text);
        let display_name = info.name.unwrap_or("<anon>");
        let mut cfg = self.crate_cfg(krate);
        let names = self.names.krate(krate);
        let blaze_edition = names.implicit.std.blaze_edition();
        let written = if matches!(source, Some(AnonSource::Expanded { .. })) {
            None
        } else {
            BodyScopes::block_owner(self, owner, info)
        };
        let hand = if let Some(body) = written.filter(|&body| {
            names.expansions.get(&blaze_scope::task::key_of(names.key, body, "blocks", "", 0)).is_some()
        }) {
            let nested = with alloc = self.alloc { blaze_zir::nested::scan(text) };
            let modules = blaze_scope::blocks::block_modules(names.key, body, &nested, self.alloc);
            let head = blaze_scope::blocks::head_call_module(names.key, body);
            Some(BlockText { nested, modules, head: Some(head) })
        } else {
            None
        };
        let scope = Scoped { names: self.names, module, prepared: Some(self.prepared) };
        let macro_owner = Some(written.unwrap_or(info.scope_key));
        let held = crate::scope::held_scope(&scope, macro_owner).map_err(|why| {
            BootstrapError::Front(fmt_msg(format_args!("macro scope of {display_name}: {why:?}"), self.alloc))
        })?;
        let scoped = BodyScopes {
            scope,
            held,
            krate: names,
            alloc: self.alloc,
            hand,
            expanded: core::cell::RefCell::new(Buffer::new_in(self.alloc)),
        };
        let mut outer: BlockAliases<'n> = Map::new(MapOpts { hasher: FixedState, alloc: self.alloc, capacity: None });
        for &alias in self.declaration_imports(item)? {
            if let Some(name) = alias.name {
                outer.entry(name).or_insert(BlockAlias::Expanded(alias));
            }
        }
        let mut uses = BlockUses {
            names: self.names, krate: scoped.krate, module, bump: self.bump, outer,
            cache: Map::new(MapOpts { hasher: FixedState, alloc: self.alloc, capacity: None }),
            aliases: Map::new(MapOpts { hasher: FixedState, alloc: self.alloc, capacity: None }),
        };
        let mut values = ModuleValues {
            scoped: &scoped,
            uses: &mut uses,
            names: self.names,
            module,
            items: &self.items,
            variants: &self.variant_parents,
            ctors: &self.struct_ctors,
        };
        let edition = self.names.edition(krate);

        let zir_body = {
            // ByName keeps placeholder tokens when its host cannot fill a position hole.
            // Such tokens must never reach type checking as real literal values.
            let missing_place: core::cell::Cell<Option<blaze_expand::PlaceOf>> =
                core::cell::Cell::new(None);
            let scope_key = self.item_owner(info)?;
            let location = info.local_location
                .or_else(|| self.locations.locate(krate, scope_key, text));
            let host = crate::scope::BodyHost::new(
                self.names, self.sources, self.extra_envs, krate, module, location, self.alloc,
                &missing_place,
            );
            let mut expand = ByName::with_names(&scoped, host, self.alloc);
            let context = self.item_context(info);
            let extensions = self.item_extensions(info)?;
            let lowered = match anon_range {
                Some(range) => lower_anon_const_expanding_with_marks_and_extensions(
                    text, range, self.item_marks(info)?, edition, extensions,
                    &mut cfg, &mut values, &mut expand, self.alloc,
                ),
                None => match self.item_marks(info)? {
                    Some(marks) => lower_body_expanding_marked_in_context_with_extensions(
                        marks, edition, context, extensions, &mut cfg, &mut values, &mut expand,
                        self.alloc,
                    ),
                    None => lower_body_expanding_in_context_with_extensions(
                        text, edition, context, extensions, &mut cfg, &mut values, &mut expand,
                        self.alloc,
                    ),
                },
            };
            if let Some(finding) = expand.findings().first() {
                return Err(BootstrapError::Front(fmt_msg(
                    format_args!(
                        "macro `{}!` in `{display_name}` at {:?}: {}",
                        finding.path.as_str(), finding.at, finding.why,
                    ),
                    self.alloc,
                )));
            }
            if let Some(place) = missing_place.get() {
                return Err(BootstrapError::Front(fmt_msg(
                    format_args!("cannot resolve {place:?} for a macro in `{display_name}`"),
                    self.alloc,
                )));
            }
            // Macro expansion can manufacture a read that was not a literal
            // in the item. Refuse it on either side of the first reflection.
            use blaze_expand::{ReadAnswer, ReadKind};
            let code = self.code_crates.get(krate).ok_or_else(|| BootstrapError::Front(fmt_msg(
                format_args!("missing crate {krate} for macro reads in `{display_name}`"), self.alloc,
            )))?;
            for read in expand.reads().list() {
                match read.kind {
                    ReadKind::IncludeBytes | ReadKind::IncludeStr => {
                        if let Some((loc, _)) = location {
                            let site = include_site(loc.file, expand.reads().subject(read));
                            if code.data.get(&site).copied().map(ReadAnswer::Digest) == Some(read.answer) {
                                continue;
                            }
                        }
                    }
                    ReadKind::ProcMacro => {}
                    ReadKind::Env | ReadKind::Cfg | ReadKind::Line | ReadKind::Column
                    | ReadKind::File | ReadKind::ModulePath | ReadKind::CrateFeature => continue,
                }
                code.unlisted.store(true, core::sync::atomic::Ordering::SeqCst);
                if code.reflected.load(core::sync::atomic::Ordering::SeqCst) {
                    return Err(BootstrapError::Front(fmt_msg(
                        format_args!("unrecorded macro input in reflected body `{display_name}`"),
                        self.alloc,
                    )));
                }
            }
            lowered.map_err(|need| {
                BootstrapError::Front(fmt_msg(
                    format_args!(
                        "body lowering of `{display_name}` stopped on {} unknown cfg/name atom(s)",
                        need.atoms.len()
                    ),
                    self.alloc,
                ))
            })?
        };

        // Like blaze_typeck::zir's item entry point, inspect the diagnostic columns
        // before conversion drops them. In particular, the feed's expansion budget
        // and depth limits fire before ByName can record a finding.
        let view = zir_body.view();
        if let Some(diag) = view.diags().next() {
            return Err(BootstrapError::Front(fmt_msg(
                format_args!("body lowering failed in `{display_name}`: {diag:?}"), self.alloc,
            )));
        }
        let alloc = self.alloc;
        let bad_block = || BootstrapError::Front(fmt_msg(
            format_args!("invalid block in {display_name}"), alloc,
        ));
        if declarations.is_some() {
            // A macro's conservative surface effect often yields only expressions.
            // Leave their trait lookup and expression diagnostics demand-driven.
            let mut candidate = false;
            for i in 0..view.scopes.len() {
                let scope = view.scope(ScopeId(u32::try_from(i).map_err(|_| bad_block())?)).map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("block in {display_name} (scope): {why:?}"), alloc,
                )))?;
                for &row in view.rows(scope.items).map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("block in {display_name} (items): {why:?}"), alloc,
                )))? {
                    let local = view.local_item(row).map_err(|why| BootstrapError::Front(fmt_msg(
                        format_args!("block in {display_name} (local item): {why:?}"), alloc,
                    )))?;
                    if matches!(blaze_zir::syntax_kind(local.syntax),
                        parser::SyntaxKind::CONST | parser::SyntaxKind::FN | parser::SyntaxKind::STATIC)
                    {
                        let value = view.text_at(local.range).map_err(|why| BootstrapError::Front(fmt_msg(
                            format_args!("block in {display_name} (item text): {why:?}"), alloc,
                        )))?;
                        if export_spelling(value) || value.contains('!') {
                            candidate = true;
                            break;
                        }
                    }
                }
                if candidate { break; }
            }
            if !candidate { return Ok(()); }
        }
        if let Some(form) = view.unhandled().next() {
            return Err(BootstrapError::Front(fmt_msg(
                format_args!(
                    "unhandled {:?} in `{display_name}` at {:?}: {:?}",
                    blaze_zir::syntax_kind(form.syntax), view.site(form.range), form.why,
                ),
                self.alloc,
            )));
        }
        let modules = scoped.modules(&view).map_err(|why| {
            BootstrapError::Front(fmt_msg(
                format_args!("cannot resolve blocks in `{display_name}`: {why}"), self.alloc,
            ))
        })?;
        self.index_block_imports(item, info, &modules, &view, &mut uses)?;
        // A block item's initializer can refer to a sibling or outer item
        // even when the enclosing function never refers to it directly.
        let mut has_items = false;
        for (i, &site) in modules.iter().enumerate() {
            let id = ScopeId(u32::try_from(i).map_err(|_| bad_block())?);
            let block = view.scope(id).map_err(|why| BootstrapError::Front(fmt_msg(
                format_args!("block in {display_name} (scope): {why:?}"), alloc,
            )))?;
            for &row in view.rows(block.items).map_err(|why| BootstrapError::Front(fmt_msg(
                format_args!("block in {display_name} (items): {why:?}"), alloc,
            )))? {
                let local = view.local_item(row).map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("block in {display_name} (local item): {why:?}"), alloc,
                )))?;
                if blaze_zir::syntax_kind(local.syntax) == parser::SyntaxKind::USE {
                    has_items = true;
                    continue;
                }
                if blaze_zir::syntax_kind(local.syntax) == parser::SyntaxKind::EXTERN_BLOCK {
                    self.register_local_externs(item, info, &view, local, id, site)?;
                    has_items = true;
                    continue;
                }
                let Some(idx) = local.name else { continue };
                if declares_block_type(blaze_zir::syntax_kind(local.syntax)) {
                    has_items = true;
                    continue;
                }
                if !matches!(blaze_zir::syntax_kind(local.syntax),
                    parser::SyntaxKind::CONST | parser::SyntaxKind::FN | parser::SyntaxKind::STATIC)
                {
                    continue;
                }
                let name = Name(view.name(idx).map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("block in {display_name} (item name): {why:?}"), alloc,
                )))?);
                let key = self.register_local_value(info, &view, item, id, &modules, local)?;
                if let Some(pending) = &mut declarations {
                    pending.push(key);
                }
                let spelling = self.indexed_item(key)?.name.ok_or_else(bad_block)?;
                self.block_value_names.insert(name, blaze_scope::task::unraw(spelling));
                self.block_values.insert((item, id.0, name), key);
                has_items = true;
            }
        }
        if has_items {
            self.advance_lowering_revision()?;
            let mut parents = Buffer::with_capacity_in(modules.len(), alloc);
            for i in 0..modules.len() {
                parents.push(view.scope(ScopeId(u32::try_from(i).map_err(|_| bad_block())?)).map_err(|_| bad_block())?.parent);
            }
            self.block_parents.insert(item, parents);
        }
        if declarations.is_some() { return Ok(()); }
        let mut body_tys = PortableTys::new_in(self.alloc);
        // A converted body survives checks for missing facts, but a deferred
        // constant invalidates it. Solver and checker state last one round.
        let mut conversion_arena = blaze_own::HeapArena::new();
        let mut infer_arena = blaze_own::HeapArena::new();
        let mut pending: Buffer<'n, PendingConst> = Buffer::new_in(self.alloc);
        let (tc_body, checked, arguments) = loop {
            conversion_arena.reset();
            if !pending.is_empty() {
                // Register the whole batch before evaluating any dependencies.
                for &request in pending.iter() {
                    if let PendingConst::Expression { key, range, scope, output } = request {
                        let output = self.const_output(owner, output)?;
                        let inherited = match source {
                            Some(AnonSource::Expanded { marks, call, .. }) => Some((marks, call)),
                            Some(AnonSource::Written(_)) | None => None,
                        };
                        let site = match scope {
                            Some(block) => *modules.get(crate::index(block.0)).ok_or_else(bad_block)?,
                            None => module,
                        };
                        let origin = if range.in_expansion() {
                            let marks = self.expansion_source(info, &view, range)?;
                            let call = match inherited {
                                Some((_, call)) => call,
                                None => view.site(range).map_err(|why| BootstrapError::Front(fmt_msg(
                                    format_args!("block in {display_name} (caller site): {why:?}"), alloc,
                                )))?.start,
                            };
                            AnonSource::Expanded {
                                marks, range: blaze_surface::Range::new(0, range.len()), call, module: site,
                            }
                        } else {
                            let range = view.item_relative(range).ok_or_else(bad_block)?;
                            match inherited {
                                Some((marks, call)) => AnonSource::Expanded { marks, range, call, module: site },
                                None => AnonSource::Written(range),
                            }
                        };
                        self.register_anon_const(key, owner, origin, output, 0)?;
                        if let Some(block) = scope {
                            self.enclosing_blocks.insert(key, (item, block));
                        }
                    }
                }
                let mut progressed = false;
                for &request in pending.iter() {
                    let key = match request {
                        PendingConst::Item(key) | PendingConst::Expression { key, .. } => key,
                    };
                    if self.eval_const_bits(key).is_none() {
                        self.eval_const_settled(key, List::EMPTY, ground, layouts, codes)?;
                        progressed = true;
                    }
                    if self.eval_const_bits(key).is_none() {
                        return Err(BootstrapError::Front(fmt_msg(
                            format_args!("non-scalar bound {key:?} in `{display_name}`"), self.alloc,
                        )));
                    }
                }
                if !progressed {
                    return Err(BootstrapError::Front(fmt_msg(
                        format_args!("already evaluated bounds requested again in `{display_name}`"), self.alloc,
                    )));
                }
                pending.clear();
                // Discard provisional error nodes and rebuild the scope on retry.
                body_tys.clear();
            }
            let mut param_scope = self.build_param_scope_for(item, &mut body_tys)?;
            param_scope.body_owner = Some(item);
            param_scope.macro_owner = macro_owner;
            param_scope.body_modules.extend_from_slice(&modules);
            let zir_view = zir_body.view();
            let mut adapter = BodyTypesAdapter {
                owner: item,
                module,
                modules: &modules,
                pending: None,
                deferred: Buffer::new_in(conversion_arena.alloc()),
                by_index: Map::new(MapOpts { hasher: FixedState, alloc: conversion_arena.alloc(), capacity: None }),
                copied: Map::new(MapOpts { hasher: FixedState, alloc: conversion_arena.alloc(), capacity: None }),
                ctx: self,
                scope: &mut param_scope,
                alloc: self.alloc,
            };
            let result = with alloc = conversion_arena.alloc() {
                to_typeck(&zir_view, item, &mut body_tys, &mut adapter)
            };
            // A bare const argument parses as a type. Its dependency comes
            // from the type lowerer rather than the repeat-expression adapter.
            if let Some(request) = adapter.pending {
                pending.push(request);
            }
            for &(key, range, scope, output) in adapter.scope.pending_exprs.iter() {
                pending.push(PendingConst::Expression { key, range, scope, output });
            }
            if let Some(key) = adapter.scope.pending_bound {
                pending.push(PendingConst::Item(key));
            }
            if !pending.is_empty() {
                continue;
            }
            let tc_body = result.map_err(|why| {
                BootstrapError::Front(fmt_msg(
                    format_args!("ZIR -> typeck conversion failed for `{display_name}`: {why:?}"),
                    self.alloc,
                ))
            })?;
            let deferred = adapter.deferred;
            drop(adapter.by_index);
            let mut by_slot: Map<u32, usize, FixedState, Alloc<'_>> = Map::new(MapOpts {
                hasher: FixedState, alloc: conversion_arena.alloc(), capacity: Some(deferred.len()),
            });
            for (index, arg) in deferred.iter().enumerate() {
                if let Some(slot) = arg.slot {
                    let start = slot.checked_sub(arg.offset).ok_or_else(bad_block)?;
                    let final_slot = match adapter.copied.get(&start) {
                        Some(&copy) => copy.checked_add(arg.offset).ok_or_else(bad_block)?,
                        None => slot,
                    };
                    by_slot.insert(final_slot, index);
                }
            }
            drop(adapter.copied);

            let specs = call_arg_specs(&zir_view, &tc_body.view(body_tys.view()), conversion_arena.alloc())
                .map_err(|why| BootstrapError::Front(fmt_msg(
                    format_args!("argument labels in `{display_name}`: {why:?}"), self.alloc,
                )))?;
            let mut hints = Needs::new_in(conversion_arena.alloc());
            let settled = 'settle: {
                for _round in 0..MAX_CHECK_ROUNDS {
                    infer_arena.reset();
                    {
                        let zir_view = zir_body.view();
                        self.set_active_body(item, &modules, &zir_view, &tc_body)?;
                    }
                    let mut body_view: BodyView<'_> = tc_body.view(body_tys.view());
                    body_view.blaze_edition = blaze_edition;
                    let requests: core::cell::RefCell<Buffer<'_, PendingConst>> =
                        core::cell::RefCell::new(Buffer::new_in(infer_arena.alloc()));
                    let resolve = |slot: u32, output: PTy| {
                        let arg = deferred.get(*by_slot.get(&slot)?)?;
                        requests.borrow_mut().push(PendingConst::Expression {
                            key: arg.key, range: arg.range, scope: arg.scope, output: ConstContext::Argument(output),
                        });
                        Some(arg.key)
                    };
                    // Only check_with_const_args can suspend on a deferred
                    // slot. Never retain an unlabelled result for a labelled
                    // body, even when no slot requested another conversion.
                    let check_labels = || {
                        let mut infer = InferCtx::analysis_in(infer_arena.alloc());
                        let extras = blaze_typeck::CheckExtras {
                            named_specs: Some(specs.as_slice()),
                            ..blaze_typeck::CheckExtras::default()
                        };
                        blaze_typeck::check_with_extras(
                            &body_view, self, &mut infer, &hints, extras, infer_arena.alloc(),
                        ).map(|(outcome, report)| {
                            let alloc = infer_arena.alloc();
                            let guard = blaze_own::LinearGuard::new(report, move |report| report.drop_with(alloc));
                            (outcome, Some(guard))
                        })
                    };
                    let check_callbacks = self.has_bounded_fn_ptrs && deferred.is_empty();
                    if check_callbacks {
                        self.callback_phase.set(callbacks::Phase::Shape);
                    }
                    let result = if !specs.is_empty() && deferred.is_empty() {
                        check_labels()
                    } else {
                        let mut infer = InferCtx::analysis_in(infer_arena.alloc());
                        check_with_const_args(
                            &body_view, self, &mut infer, &hints, &resolve, infer_arena.alloc(),
                        ).and_then(|outcome| match outcome {
                            Outcome::Done(_) if !specs.is_empty() => check_labels(),
                            Outcome::Done(_) | Outcome::Need(_) => Ok((outcome, None)),
                        })
                    };
                    let phase = check_callbacks.then(|| self.callback_phase.replace(callbacks::Phase::Exact));
                    let (outcome, report) = result.map_err(|err| {
                        let mut message = fmt_msg(
                            format_args!("typeck error in `{display_name}`: {err:?}"), self.alloc,
                        );
                        use blaze_typeck::{Cause, CheckError, Malformed, Recorded};
                        let site = if let CheckError::UnknownInCleanBody { at: Recorded::ExprTy(expr) } = &err {
                            tc_body.expr_ranges.get(crate::index(expr.0))
                        } else if let CheckError::Malformed(Malformed::ArrayLength { cause, .. }) = &err {
                            match cause {
                                Cause::Expr(expr) | Cause::Clause { expr, .. } =>
                                    tc_body.expr_ranges.get(crate::index(expr.0)),
                                Cause::Pat(pat) => tc_body.pat_ranges.get(crate::index(pat.0)),
                                Cause::Written(range) => Some(range),
                                Cause::Body => None,
                            }
                        } else {
                            None
                        };
                        match source_anchor(self.names, &self.locations, &self.items, owner) {
                            Ok((file, offset, _)) => append_msg(&mut message, format_args!(" in {} at byte {offset}", file.shown)),
                            Err(gap) => append_msg(&mut message, format_args!(" source unavailable: {gap:?}")),
                        }
                        if let Some(site) = site {
                            if let Some(source) = text.get(crate::index(site.start)..crate::index(site.end)) {
                                append_msg(&mut message, format_args!(" + {}..{} {source:?}", site.start, site.end));
                            }
                        }
                        if let CheckError::Malformed(Malformed::ArrayLength { array, length, .. }) = &err {
                            self.describe_array_length(*array, *length, body_tys.view(), &mut message);
                        }
                        BootstrapError::Typeck(message)
                    })?;
                    match outcome {
                        Outcome::Done(mut c) => {
                            if let (true, Some(arg)) = (c.diags.is_empty(), deferred.first()) {
                                return Err(BootstrapError::Typeck(fmt_msg(
                                    format_args!("unresolved const argument in `{display_name}` at {:?}", arg.range),
                                    self.alloc,
                                )));
                            }
                            callbacks::check(
                                self, &body_view, &body_tys, &mut c, &specs,
                                report.as_deref(), phase, infer_arena.alloc(),
                            )?;
                            let mut kept = c.copy_in(self.alloc).map_err(|err| BootstrapError::Typeck(fmt_msg(
                                format_args!("keeping checked types for `{display_name}`: {err:?}"), self.alloc,
                            )))?;
                            // Retain the permutation before resetting inference storage.
                            // AIR reorders operands and CTFE reorders register reads.
                            let arguments = match report.as_deref() {
                                Some(plan) if c.diags.is_empty() => {
                                    arguments::lower(self, &body_view, &mut kept, plan, self.alloc)
                                        .map_err(|why| BootstrapError::Typeck(fmt_msg(
                                            format_args!("lowering named arguments in `{display_name}`: {why}"),
                                            self.alloc,
                                        )))?
                                }
                                Some(_) | None => None,
                            };
                            break 'settle Some((kept, arguments));
                        }
                        Outcome::Need(needs) => {
                            if !requests.borrow().is_empty() {
                                pending.extend_from_slice(requests.borrow().as_slice());
                                break 'settle None;
                            }
                            let mut progressed = false;
                            for &q in needs.missing.iter() {
                                match q {
                                    Question::FnSig(key) | Question::ConstCall(key) => {
                                        self.settle_signature(key, ground, layouts, codes)?;
                                        progressed = true;
                                    }
                                    Question::Const(c) => {
                                        if self
                                            .eval_const_settled(c, List::EMPTY, ground, layouts, codes)
                                            .is_ok()
                                        {
                                            progressed = true;
                                        }
                                    }
                                    Question::Closure(owner, _) | Question::Coroutine(owner, _)
                                        if owner != item && self.checked_bodies.get(&owner).is_none() =>
                                    {
                                        self.ensure_body_checked(owner, ground, layouts, codes)?;
                                        progressed = true;
                                    }
                                    Question::Opaque(op) => {
                                        if let Some(&(owner, None)) = self.opaque_hidden.get(&op) {
                                            if owner != item
                                                && self.checked_bodies.get(&owner).is_none() {
                                                self.ensure_body_checked(owner, ground, layouts, codes)?;
                                                progressed = true;
                                            }
                                        }
                                    }
                                    Question::Predicates(..) | Question::Adt(..) | Question::ImplsOf(..)
                                    | Question::ImplHeader(..) | Question::Inherent(..) | Question::AssocItem(..)
                                    | Question::TraitsInScope(..) | Question::Path(..) | Question::Lang(..)
                                    | Question::LangPath(..) | Question::Attrs(..) | Question::TraitDef(..)
                                    | Question::AssocParent(..) | Question::ConstHolds(..)
                                    | Question::ConstParams(..) | Question::Closure(..) | Question::Coroutine(..)
                                    | Question::AssocGenerics(..) | Question::TypeAlias(..)
                                    | Question::FieldDefaults(..) | Question::MemberVisible(..)
                                    | Question::MemberUnstable(..) | Question::AdtHeader(..)
                                    | Question::SameCrate(..) => {}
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
                            // Prefetch only reads the question list.
                            hints.questions.clear();
                            hints.questions.extend_from_slice(&needs.questions);
                        }
                    }
                }
                return Err(BootstrapError::Typeck(fmt_msg(
                    format_args!("typeck of `{display_name}` did not settle within {MAX_CHECK_ROUNDS} rounds"),
                    self.alloc,
                )));
            };
            if let Some((checked, arguments)) = settled {
                let retained = with alloc = self.alloc { tc_body.copy_in() };
                break (retained, checked, arguments);
            }
        };

        conversion_arena.reset();
        infer_arena.reset();
        if let Some(first) = checked.diags.first() {
            // Expansion nodes share the call's range. Identify the inner expression
            // and decode both types in the checked record's own table.
            let body = tc_body.view(body_tys.view());
            let form = first.node.and_then(|node| blaze_typeck::node_form(&body, node));
            let types = checked.types.view();
            let expected = first.expected.map(|ty| types.node(ty));
            let found = first.found.map(|ty| types.node(ty));
            use blaze_typeck::Because;
            let unmet_trait = match first.because {
                Some(Because::Unmet { goal, .. }) => {
                    let key = match goal {
                        blaze_typeck::UnmetGoal::Trait { trait_, .. }
                        | blaze_typeck::UnmetGoal::Projection { trait_, .. } => trait_,
                    };
                    self.items.get(&key).and_then(|item| item.name)
                }
                Some(Because::False(_)) | Some(Because::Error(_)) | Some(Because::Generic(_))
                | Some(Because::Dyn { .. }) | Some(Because::NoLangItem(_)) | Some(Because::ArgCount { .. })
                | Some(Because::Reference { .. }) | Some(Because::Path(_)) | Some(Because::Count { .. })
                | Some(Because::NoSegment) | Some(Because::Unsafe(_)) | Some(Because::DivergentBranch { .. })
                | Some(Because::ConstCall(_)) | Some(Because::AmbiguousScoped { .. }) | None => None,
            };
            let mut message = fmt_msg(
                format_args!(
                    "typeck reported {} diagnostic(s) in `{display_name}`, first {:?} at {}..{} on {:?} ({:?}), expected {:?}, found {:?}, reason {:?}, unmet trait {unmet_trait:?}",
                    checked.diags.len(), first.code, first.at.start, first.at.end,
                    first.node, form, expected, found, first.because,
                ),
                self.alloc,
            );
            if let Some(Because::Unmet { goal, .. }) = first.because {
                let args = match goal {
                    blaze_typeck::UnmetGoal::Trait { args, .. }
                    | blaze_typeck::UnmetGoal::Projection { args, .. } => args,
                };
                if let Ok(values) = types.list(args) {
                    for &arg in values {
                        let node = types.node(arg);
                        let name = node.as_ref().ok().copied().and_then(adt_key)
                            .and_then(|key| self.items.get(&key)?.name);
                        append_msg(&mut message, format_args!("\n  goal argument {node:?} {name:?}"));
                    }
                }
            }
            for (i, site) in tc_body.expr_ranges.iter().enumerate() {
                if site.start < first.at.start || site.end > first.at.end
                    || site.end <= site.start || site.end - site.start >= 96
                {
                    continue;
                }
                let Some(source) = text.get(crate::index(site.start)..crate::index(site.end)) else { continue };
                let Some(&ty) = checked.expr_ty.get(i) else { continue };
                if let Ok(node) = types.node(ty) {
                    append_msg(&mut message, format_args!("\n  expression {i} {source:?} {node:?}"));
                    if matches!(node, PNode::Adt(..) | PNode::Ref(..) | PNode::Ptr(..)) {
                        let mut work = Buffer::new_in(infer_arena.alloc());
                        work.push(ty);
                        for _ in 0..12 {
                            let Some(current) = work.pop() else { break };
                            let Ok(part) = types.node(current) else { break };
                            let name = adt_key(part).and_then(|key| self.items.get(&key)?.name);
                            append_msg(&mut message, format_args!("\n    {current:?} {part:?} {name:?}"));
                            if types.children_of(part, &mut work).is_err() { break; }
                        }
                    }
                }
            }
            for diag in checked.diags.iter().take(16) {
                let start = crate::index(diag.at.start);
                let end = crate::index(diag.at.end);
                if let Some(fragment) = text.get(start..end).filter(|s| s.len() <= 96) {
                    append_msg(&mut message, format_args!("\n  {:?} at {start}..{end} {fragment:?}", diag.code));
                }
            }
            return Err(BootstrapError::Typeck(message));
        }

        // A function returning an opaque alias need not be its defining function.
        for &(op_key, hidden_ty) in checked.hidden.iter() {
            if self.opaque_hidden.get(&op_key).map_or(false, |&(owner, _)| owner == item) {
                self.advance_lowering_revision()?;
                self.opaque_hidden.insert(op_key, (item, Some(hidden_ty)));
            }
        }
        // A caller can type-check against the bounds alone. Its ground layout
        // also needs each opaque's actual representation from its defining body.
        let mut reveal = Buffer::new_in(infer_arena.alloc());
        for &node in checked.types.view().nodes() {
            let PNode::Opaque(key, _) = node else { continue };
            let Some(&(definer, None)) = self.opaque_hidden.get(&key) else { continue };
            if self.fn_sigs.get(&definer).map_or(false, |sig| sig.has_body)
                && self.checked_bodies.get(&definer).is_none()
                && self.active_checking.get(&definer).is_none()
            {
                reveal.push(definer);
            }
        }

        let generics = self
            .fn_sigs
            .get(&item)
            .map_or(0, |s| s.parent_count.saturating_add(s.own_count));
        let entry = CheckedBodyEntry::new(
            text,
            blaze_edition,
            zir_body,
            body_tys,
            tc_body,
            checked,
            arguments.map(|overlay| &*self.bump.alloc_val(overlay)),
            generics,
            self.alloc,
            infer_arena.alloc(),
        ).map_err(|error| BootstrapError::Build(fmt_msg(
            format_args!("checked body facts for `{display_name}`: {error:?}"), self.alloc,
        )))?;
        if !entry.build_closures.is_empty() || !entry.coroutines.is_empty() {
            self.advance_lowering_revision()?;
        }
        self.checked_bodies.insert(item, self.bump.alloc_val(entry));
        for &definer in reveal.iter() {
            self.ensure_body_checked(definer, ground, layouts, codes)?;
        }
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
        self.eval_root_settled(item, args, None, ground, layouts, codes)
    }

    fn eval_root_settled(
        &mut self,
        item: ItemKey,
        args: List,
        body_root: Option<BodyConstRoot>,
        ground: &mut PortableTys<'n>,
        layouts: &mut Layouts<Alloc<'n>>,
        codes: &mut Codes<Alloc<'n>>,
    ) -> Result<RecordKey, BootstrapError<'n>> {
        let mut step_arena = blaze_own::HeapArena::new();
        let root_key = ConstStore::key_of(item, args, ground, step_arena.alloc()).ok_or_else(|| {
            BootstrapError::Front(fmt_msg(
                format_args!("failed to compute const record key for {:032x}", item.0),
                self.alloc,
            ))
        })?;
        if self.const_store.records.get(&root_key).is_some() {
            return Ok(root_key);
        }
        // Even a failed root can have published dependencies.
        self.advance_lowering_revision()?;

        // The dependency stack survives step resets. Only completed records live in self.alloc.
        let settle_arena = blaze_own::HeapArena::new();
        let mut settle = Settle::new(
            Need { kind: NeedKind::Value, item, args },
            MAX_CONST_DEPTH,
            settle_arena.alloc(),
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
                    step_arena.reset();
                    let scratch = step_arena.alloc();
                    if ConstStore::key_of(need.item, need.args, ground, scratch)
                        .map_or(false, |k| self.const_store.records.get(&k).is_some())
                    {
                        settle.done();
                        continue;
                    }
                    let (outcome, failed_unit) = {
                        let mut cw = WorldLayoutFacts::new(self, scratch);
                        cw.body_root = body_root;
                        let answer = value_of(
                            &cw,
                            layouts,
                            codes,
                            need.item,
                            need.args,
                            ground,
                            Limits::DEFAULT,
                            self.alloc,
                        );
                        (answer, cw.failed_unit.get())
                    };
                    match outcome {
                        Ok(Answer::Done(rec)) => {
                            if let Some(&(adt, variant, repr)) = self.discriminant_items.get(&need.item) {
                                use blaze_build::layout::{IntRepr, sign_extend};
                                let bits = crate::consteval::decode_scalar_u128(&rec).ok_or_else(|| {
                                    BootstrapError::Front(fmt_msg(
                                        format_args!("non-scalar discriminant {adt:?}#{variant}"), self.alloc,
                                    ))
                                })?;
                                // The record has the declared repr width, including target-sized isize.
                                let invalid = || BootstrapError::Front(fmt_msg(
                                    format_args!("invalid discriminant width for {adt:?}#{variant}"), self.alloc,
                                ));
                                let bytes = rec.data.allocs.first().ok_or_else(invalid)?.bytes.len();
                                let width = u32::try_from(bytes).map_err(|_| invalid())?
                                    .checked_mul(8).ok_or_else(invalid)?;
                                let tag = match repr {
                                    Some(IntRepr::Unsigned(_)) => i128::from_le_bytes(bits.to_le_bytes()),
                                    Some(IntRepr::Signed(_)) | None => sign_extend(bits, width),
                                };
                                self.const_store.discriminants.insert((adt, variant), tag);
                            }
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
                            let name = self.items.get(&need.item).and_then(|i| i.name);
                            let mut message = fmt_msg(
                                format_args!("consteval failed for {name:?} {:032x}: {err:?}", need.item.0),
                                self.alloc,
                            );
                            if let Some(k) = failed_unit {
                                let c = self.names.krate(k);
                                append_msg(&mut message, format_args!("\n  incomplete code identity for crate `{}`", c.name));
                                if let Some(note) = blocking_code_note(c) {
                                    append_msg(&mut message, format_args!(": {note:?}"));
                                } else if let Some(code) = self.code_crates.get(k) {
                                    if code.unlisted.load(core::sync::atomic::Ordering::SeqCst) {
                                        message.push_str(": unrecorded macro input");
                                    }
                                } else {
                                    append_msg(&mut message, format_args!(": missing code crate {k}"));
                                }
                            }
                            if let blaze_consteval::Refusal::FieldGround { adt, field, .. } = &err.refusal {
                                self.describe_field(*adt, *field, &mut message);
                            }
                            if let blaze_consteval::Refusal::Missing { item, .. } = &err.refusal {
                                if let Some(at) = err.at {
                                    self.describe_item("body", at.body, &mut message);
                                }
                                self.describe_item("missing", *item, &mut message);
                            }
                            return Err(BootstrapError::Front(message));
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

    /// Portable IDs are table-local. Show both possible interpretations and
    /// only trace owners when the declaration table contains this exact pair.
    fn describe_array_length(
        &self, array: PTy, length: PTy, body: PTys<'_>, message: &mut Text<'_>,
    ) {
        let world = self.tys.view();
        for (name, types) in [("world", world), ("body", body)] {
            append_msg(message, format_args!("\n  {name} array {:?}, length {:?}", types.node(array), types.node(length)));
        }
        if !matches!(world.node(array), Ok(PNode::Array(_, n)) if n == length) {
            return;
        }
        // Children precede their parents in the interned type table.
        let mut contains: Buffer<'_, bool> = Buffer::new_in(self.alloc);
        let mut children: Buffer<'_, PTy> = Buffer::new_in(self.alloc);
        for (i, &node) in world.nodes().enumerate() {
            children.clear();
            if let Err(why) = world.children_of(node, &mut children) {
                append_msg(message, format_args!("\n  cannot inspect world type {i}: {why:?}"));
                return;
            }
            let hit = i == crate::index(array.0) || children.iter().any(|t| {
                matches!(contains.get(crate::index(t.0)), Some(&true))
            });
            contains.push(hit);
        }
        let hit = |t: PTy| matches!(contains.get(crate::index(t.0)), Some(&true));
        let mut owners: Buffer<'_, ItemKey> = Buffer::new_in(self.alloc);
        let pending = self.pending_signatures.borrow();
        for &key in self.items.keys() {
            if pending.get(&key).is_some() { continue; }
            if self.adts.get(&key).map_or(false, |a| a.fields.iter().any(|f| hit(f.ty)))
                || self.type_aliases.get(&key).map_or(false, |a| hit(a.ty))
                || self.buckets.impls.get(&key).map_or(false, |i| hit(i.self_ty))
                || self.fn_sigs.get(&key).map_or(false, |s| hit(s.output) || s.inputs.iter().any(|&t| hit(t)))
            {
                owners.push(key);
            }
        }
        owners.sort_unstable();
        append_msg(message, format_args!("\n  {} settled declarations contain {array:?}", owners.len()));
        for &key in owners.iter().take(12) {
            let Some(info) = self.items.get(&key) else {
                append_msg(message, format_args!("\n  missing declaration {key:?}"));
                return;
            };
            append_msg(message, format_args!("\n  {}::{}", self.names.krate(info.krate).name, info.name.unwrap_or("<impl>")));
            match source_anchor(self.names, &self.locations, &self.items, key) {
                Ok((file, offset, _)) => append_msg(message, format_args!(" in {} at byte {offset}", file.shown)),
                Err(gap) => append_msg(message, format_args!(" source unavailable: {gap:?}")),
            }
        }
    }

    fn describe_selection_error(&self, error: &BuildError, message: &mut Text<'_>) {
        if let BuildError::Select(ResolveError::NoImpl { trait_, item }) = error {
            self.describe_item("trait", *trait_, message);
            self.describe_item("method", *item, message);
        } else if let BuildError::Select(ResolveError::Overlap { trait_, first, second }) = error {
            if self.lang_item_raw(LangItem::Drop) != Some(*trait_) { return; }
            let Some(header) = self.buckets.impls.get(first) else { return };
            let Shape::Adt(adt) = header.self_shape else { return };
            let Some(item) = self.items.get(&adt) else { return };
            append_msg(message, format_args!("\n  overlapping Drop impls for {}::{}: {first:?} and {second:?}",
                self.names.krate(item.krate).name, item.name.unwrap_or("<anon>")));
        }
    }

    fn describe_item(&self, role: &str, key: ItemKey, message: &mut Text<'_>) {
        if let Some(item) = self.items.get(&key) {
            let krate = self.names.krate(item.krate);
            append_msg(message, format_args!("\n  {role} {}::{}[{:032x}]", krate.name, item.name.unwrap_or("<anon>"), key.0));
            match source_anchor(self.names, &self.locations, &self.items, key) {
                Ok((file, offset, _)) => append_msg(message, format_args!(" in {} at byte {offset}", file.shown)),
                Err(gap) => append_msg(message, format_args!(" source unavailable: {gap:?}")),
            }
            if matches!(item.detail, ItemDetail::Fn { .. }) {
                if let Some(sig) = self.fn_sigs.get(&key) {
                    for &(index, bound) in sig.fn_ptr_effects.iter() {
                        append_msg(message, format_args!(" callback input {index} permits {bound:?}"));
                    }
                }
            }
        } else {
            append_msg(message, format_args!("\n  {role} unindexed [{:032x}]", key.0));
        }
    }

    /// Field indices refer to the ADT's flat field table, across all variants.
    fn describe_field(&self, adt: ItemKey, field: u32, message: &mut Text<'_>) {
        let ty = self.adts.get(&adt).and_then(|a| a.fields.get(crate::index(field)))
            .map(|f| self.tys.view().node(f.ty));
        self.describe_item("ADT", adt, message);
        append_msg(message, format_args!(" field {field} {ty:?}"));
        if let Some(why) = self.field_errors.get(&(adt, field)) {
            append_msg(message, format_args!(" (lowering: {why:?})"));
        }
    }

    /// Evaluates a variant using the enum representation as its expected type.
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
        // Layout reads the head's discriminant, so evaluate its expression
        // before asking the layout reader to validate the resulting tag.
        let key = *self.const_store.explicit_discr_items.get(&(adt, variant)).ok_or_else(|| {
            BootstrapError::Front(fmt_msg(format_args!("missing discriminant {adt:?}#{variant}"), self.alloc))
        })?;
        self.eval_const_settled(key, List::EMPTY, ground, layouts, codes)?;
        self.const_store.discriminants.get(&(adt, variant)).copied().ok_or_else(|| BootstrapError::Front(
            fmt_msg(format_args!("missing settled discriminant {adt:?}#{variant}"), self.alloc),
        ))
    }
}

impl World for BootstrapWorld<'_, '_> {
    fn fn_sig(&self, _seal: Seal, item: ItemKey) -> Fetch<Option<FnSig<'_>>> {
        if self.signature_pending(item) {
            return Err(Missing);
        }
        Ok(self.fn_sig_view(item))
    }

    fn fn_param_names(&self, _: Seal, item: ItemKey) -> Fetch<Option<&[Option<Name>]>> {
        Ok(self.call_metadata(item).and_then(|sig| sig.params.as_ref()).map(|p| p.names.as_slice()))
    }

    fn fn_param_positional_opt_out(&self, _: Seal, item: ItemKey) -> Fetch<Option<&[bool]>> {
        Ok(self.call_metadata(item).and_then(|sig| sig.params.as_ref()).map(|p| p.positional_opt_out.as_slice()))
    }

    fn fn_effect_row(&self, _: Seal, item: ItemKey) -> Fetch<Option<EffectRow>> {
        Ok(self.call_metadata(item).map(|sig| callbacks::row(&self.callback_phase, sig.effects)))
    }

    fn fn_using_caps(&self, _: Seal, item: ItemKey) -> Fetch<Option<ConstUsingCaps>> {
        Ok(self.call_metadata(item).and_then(|sig| sig.const_caps()))
    }

    fn const_call(&self, _: Seal, caller: ItemKey, callee: ItemKey) -> Fetch<blaze_typeck::ConstCallStatus> {
        use blaze_typeck::ConstCallStatus;
        match self.const_kind(callee) {
            FnKind::Ctor { .. } | FnKind::Panic => return Ok(ConstCallStatus::Allowed),
            FnKind::Missing(blaze_consteval::Fact::IntrinsicName) => return Ok(ConstCallStatus::Allowed),
            FnKind::Missing(_) => return Err(Missing),
            FnKind::Const | FnKind::Intrinsic(_) => {}
            FnKind::UnknownIntrinsic => {
                let sig = self.fn_sigs.get(&callee).ok_or(Missing)?;
                if !sig.is_const && !sig.stability.stable && sig.stability.unstable.is_none() {
                    return Ok(ConstCallStatus::NotConst);
                }
            }
            FnKind::NotConst => {
                if let Some(feature) = self.unstable_feature(caller, callee) {
                    let owner = self.anon_consts.get(&caller).map_or(caller, |&(parent, _)| parent);
                    let edition = self.items.get(&owner)
                        .and_then(|info| self.names.krate(info.krate).implicit.std.blaze_edition());
                    let purity = self.fn_sigs.get(&callee).and_then(|sig| sig.call_purity(edition));
                    if purity == Some(ConstPurityVerdict::AllowedByPurity) {
                        return Ok(ConstCallStatus::Unstable(feature));
                    }
                }
                return Ok(ConstCallStatus::NotConst);
            }
        }
        Ok(match self.unstable_feature(caller, callee) {
            Some(feature) => ConstCallStatus::Unstable(feature),
            None => ConstCallStatus::Allowed,
        })
    }

    fn predicates(&self, _seal: Seal, item: ItemKey) -> Fetch<Predicates<'_>> {
        let clauses = self.predicates.get(&item).map(|v| v.as_slice()).unwrap_or(&[]);
        Ok(Predicates { clauses, types: self.tys.view(), regions: None })
    }

    fn adt(&self, _seal: Seal, item: ItemKey) -> Fetch<Option<Adt<'_>>> {
        Ok(self.adt_view(item))
    }

    fn field_defaults(&self, _seal: Seal, item: ItemKey) -> Fetch<&[Option<ItemKey>]> {
        let adt = self.adts.get(&item).ok_or(Missing)?;
        Ok(adt.field_defaults.as_slice())
    }

    fn member_visible(&self, _seal: Seal, container: ItemKey, name: Name) -> Fetch<bool> {
        let vis = if let Some(adt) = self.adts.get(&container) {
            *adt.field_vis.get(&name).ok_or(Missing)?
        } else if self.buckets.traits.get(&container).is_some() {
            return Ok(true);
        } else {
            *self.inherent_vis.get(&(container, name)).ok_or(Missing)?
        };
        if vis == Visibility::Public { return Ok(true); }
        let active = self.active_owner.ok_or(Missing)?;
        let owner = self.anon_consts.get(&active).map_or(active, |&(parent, _)| parent);
        let body = self.items.get(&owner).ok_or(Missing)?;
        let krate = self.names.krate(body.krate);
        let chain = krate.chains.get(&body.module).ok_or(Missing)?;
        Ok(blaze_scope::names::visible(vis, chain, krate.key))
    }

    fn impls_of(&self, _seal: Seal, trait_: ItemKey, shape: Shape) -> Fetch<&[ItemKey]> {
        self.buckets.impls_of(trait_, shape)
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

    fn traits_in_scope(&self, _seal: Seal, scope: ScopeId) -> Fetch<&[ItemKey]> {
        let owner = self.active_owner.ok_or(Missing)?;
        self.block_traits.get(&owner).and_then(|sets| sets.get(crate::index(scope.0)))
            .copied().ok_or(Missing)
    }

    fn resolve_path(
        &self,
        _seal: Seal,
        scope: ScopeId,
        path: PathIdx,
        segments: &[Name],
    ) -> Fetch<PathAnswer> {
        let Some(&(ns, mark, module, local_def)) = self.active_paths.get(crate::index(path.0)) else {
            return Ok(Err(PathMiss::Whole));
        };
        // Typeck synthesizes these names outside ZIR's name table. Scope takes
        // their meaning in Written.kind and only the remaining identifiers.
        // Type checking owns the world arena. A frozen query may only allocate locally.
        let frame = if self.frozen_heads.is_some() { Some(blaze_own::HeapArena::new()) } else { None };
        let alloc = match &frame {
            Some(arena) => arena.alloc(),
            None => self.alloc,
        };
        let mut seg_strs = Buffer::with_capacity_in(segments.len(), alloc);
        for &seg in segments {
            if let Some(text) = self.active_names.get(&seg) {
                seg_strs.push(text.as_str());
            } else {
                let keywords = ["{{root}}", "crate", "$crate", "self", "super", "Self"];
                let Some(&keyword) = keywords.iter().find(|&&word| Name::of(word) == seg) else {
                    return Ok(Err(PathMiss::Whole));
                };
                seg_strs.push(keyword);
            }
        }
        let Some(&first) = seg_strs.first() else {
            return Ok(Err(PathMiss::Whole));
        };
        let prefix = path_prefix(&seg_strs);
        let Some((module, kind)) = path_site(self.names, module, mark, first, prefix) else {
            return Ok(Err(PathMiss::Whole));
        };
        if prefix == seg_strs.len() {
            return Ok(Err(PathMiss::Whole));
        }

        // An anonymous length expression inherits Self from its declaration.
        if first == "Self" {
            if let Some(active) = self.active_owner {
                let owner = self.anon_consts.get(&active).map_or(active, |&(parent, _)| parent);
                if self.adts.get(&owner).is_some() {
                    return Ok(Ok(PathRes { def: Def::Adt(owner), consumed: 1 }));
                }
                let Some(container) = self.items.get(&owner).and_then(|info| info.container) else {
                    return Ok(Err(PathMiss::Whole));
                };
                if self.buckets.traits.get(&container).is_some() {
                    return Ok(Ok(PathRes { def: Def::TyParam(0), consumed: 1 }));
                }
                if let Some(&self_ty) = self.container_self_ty.get(&container) {
                    if let Ok(PNode::Adt(adt_key, _)) = self.tys.view().node(self_ty) {
                        return Ok(Ok(PathRes { def: Def::Adt(adt_key), consumed: 1 }));
                    }
                }
                return Ok(Ok(PathRes { def: Def::SelfTy, consumed: 1 }));
            }
        }

        // Locals and lexical generic parameters precede module lookup.
        if kind == PathKind::Plain {
            if let Some(def) = local_def {
                return Ok(Ok(PathRes { def, consumed: 1 }));
            }
            let first_name = *segments.first().ok_or(Missing)?;
            let param = self.active_owner.and_then(|owner: ItemKey| {
                let params = self.item_param_names.get(&owner)?;
                let &(_, idx, is_const) = params.iter().rev().find(|p: &&(Name, u32, bool)| {
                    p.0 == first_name && (ns != PathNs::Type || !p.2)
                })?;
                (is_const || !self.block_shadows_type_in(owner, scope, first, alloc)).then_some(idx)
            });
            if let Some(idx) = param {
                return Ok(Ok(PathRes { def: Def::TyParam(idx), consumed: 1 }));
            }
        }
        let written = Written { kind, segments: seg_strs.get(prefix..).ok_or(Missing)? };
        let resolved = self.body_name(self.active_owner.ok_or(Missing)?, scope, module, ns, written, alloc);
        // A type item shadows a primitive, but a module only wins as a prefix
        // (`f64::consts::PI`). A missing path may name a primitive's inherent item,
        // while an ambiguous or private binding must not fall back to a primitive.
        let primitive_candidate = match resolved {
            Ok(hit) => ns == PathNs::Type && segments.len() == 1 && hit.def.kind == DefKind::Module,
            Err(blaze_scope::names::Why::NotFound) => ns == PathNs::Type || segments.len() > 1,
            Err(
                blaze_scope::names::Why::Private
                | blaze_scope::names::Why::Ambiguous
                | blaze_scope::names::Why::NotAModule
                | blaze_scope::names::Why::SuperPastRoot
                | blaze_scope::names::Why::NotRead { .. }
                | blaze_scope::names::Why::Unbounded
                | blaze_scope::names::Why::Empty
                | blaze_scope::names::Why::Refused { .. }
            ) => false,
        };
        if kind == PathKind::Plain && primitive_candidate {
            if let Some(prim) = parse_prim(first) {
                return Ok(Ok(PathRes { def: Def::Prim(prim), consumed: 1 }));
            }
        }
        let Ok(resolved) = resolved else {
            return Ok(Err(PathMiss::Whole));
        };

        let tc_key = to_tc_key(resolved.def.key);
        let consumed = u32::try_from(prefix.checked_add(resolved.consumed).ok_or(Missing)?)
            .map_err(|_| Missing)?;
        if ns == PathNs::Type || resolved.consumed < written.segments.len() {
            if let Some(blaze_scope::Builtin::Named(name)) = blaze_scope::builtin_of(resolved.def.key) {
                if let Some(prim) = parse_prim(name) {
                    return Ok(Ok(PathRes { def: Def::Prim(prim), consumed }));
                }
            }
        }

        if let Some(&(adt, variant, ctor_kind)) = self.variant_parents.get(&tc_key) {
            return Ok(Ok(PathRes { def: Def::Ctor { adt, variant, kind: ctor_kind }, consumed }));
        }
        // A tuple struct is a constructor only as the final value segment.
        // In NonZero::new the prefix names the type for associated lookup.
        if ns == PathNs::Value && resolved.consumed == written.segments.len() {
            if let Some(&ctor_kind) = self.struct_ctors.get(&tc_key) {
                return Ok(Ok(PathRes {
                    def: Def::Ctor { adt: tc_key, variant: 0, kind: ctor_kind },
                    consumed,
                }));
            }
        }

        let def = match self.items.get(&tc_key).map(|info| info.detail) {
            Some(ItemDetail::Fn { .. }) => Def::Fn(tc_key),
            Some(ItemDetail::Const { .. }) => Def::Const(tc_key),
            Some(ItemDetail::Static { .. }) => {
                let mutbl = if self.statics.get(&tc_key).map_or(false, |s| s.mutable) {
                    Mutbl::Mut
                } else {
                    Mutbl::Not
                };
                Def::Static(tc_key, mutbl)
            }
            Some(ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union) => Def::Adt(tc_key),
            Some(ItemDetail::Trait) => Def::Trait(tc_key),
            Some(ItemDetail::TypeAlias) => Def::Alias(tc_key),
            Some(ItemDetail::TraitAlias | ItemDetail::Impl | ItemDetail::Mod { .. } | ItemDetail::Use { .. }
                | ItemDetail::ExternCrate { .. } | ItemDetail::ExternBlock { .. } | ItemDetail::MacroRules { .. }
                | ItemDetail::MacroDef | ItemDetail::MacroCall { .. } | ItemDetail::Variant { .. }
                | ItemDetail::Field { .. } | ItemDetail::Error | ItemDetail::Unhandled { .. }) | None => match resolved.def.kind {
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
            Some(ItemDetail::TraitAlias | ItemDetail::Impl | ItemDetail::Const { .. } | ItemDetail::Static { .. }
                | ItemDetail::TypeAlias | ItemDetail::Mod { .. } | ItemDetail::Use { .. }
                | ItemDetail::ExternCrate { .. } | ItemDetail::ExternBlock { .. } | ItemDetail::MacroRules { .. }
                | ItemDetail::MacroDef | ItemDetail::MacroCall { .. } | ItemDetail::Variant { .. }
                | ItemDetail::Field { .. } | ItemDetail::Error | ItemDetail::Unhandled { .. }) | None => Ok(None),
        }
    }

    fn const_value(&self, _seal: Seal, item: ItemKey) -> Fetch<Option<u64>> {
        if let Some(bits) = self.eval_const_bits(item) {
            // A settled wide scalar cannot become a u64 by requesting it again.
            return match u64::try_from(bits) {
                Ok(val) => Ok(Some(val)),
                Err(_) => Ok(None),
            };
        }
        if self.items.get(&item).map_or(false, |i| matches!(i.detail, ItemDetail::Const { .. }))
            || self.anon_consts.get(&item).is_some()
        {
            return Err(Missing);
        }
        Ok(None)
    }

    fn opaque_hidden(&self, _seal: Seal, item: ItemKey) -> Fetch<Option<Hidden<'_>>> {
        let Some(&(owner, hidden)) = self.opaque_hidden.get(&item) else {
            return Ok(None);
        };
        // A required trait method declares bounds, but only its implementations
        // define hidden return types. Missing would request a nonexistent body.
        if self.fn_sigs.get(&owner).map_or(false, |sig| !sig.has_body) {
            return Ok(None);
        }
        let Some(entry) = self.checked_bodies.get(&owner) else {
            return Err(Missing);
        };
        Ok(hidden.map(|ty| Hidden { ty, types: entry.checked.types.view() }))
    }

    // Trait selection (including IntoFuture's blanket impl) imports the
    // checker's output and interior. The builder's capture tuple alone cannot
    // witness auto traits for a block that suspends.
    fn coroutine(&self, _seal: Seal, owner: ItemKey, ordinal: u32)
        -> Fetch<Option<blaze_typeck::CoroutineFacts<'_>>>
    {
        let entry = self.checked_bodies.get(&owner).ok_or(Missing)?;
        let Some(row) = entry.coroutines.get(&ordinal) else {
            return Ok(None);
        };
        let (output, interior, is) = row.world.ok_or(Missing)?;
        Ok(Some(blaze_typeck::CoroutineFacts {
            output,
            interior,
            types: entry.capture_tys.view(),
            is,
        }))
    }

    fn closure(&self, seal: Seal, owner: ItemKey, ordinal: u32) -> Fetch<Option<ClosureFacts<'_>>> {
        Ok(self.closure_with_captures(seal, owner, ordinal)?.map(|pair| pair.0))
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
        let row = crate::index(ordinal);
        if row >= entry.checked.closures.len() {
            return Ok(None);
        }
        let kind = *entry.checked.closures.column::<1>().get(row).ok_or(Missing)?;
        let sig = *entry.checked.closures.column::<2>().get(row).ok_or(Missing)?;
        let upvar = *entry.checked.closures.column::<3>().get(row).ok_or(Missing)?;
        Ok(Some((
            ClosureFacts { kind, sig, types: entry.checked.types.view() },
            upvar,
        )))
    }

    fn attrs(&self, _seal: Seal, item: ItemKey) -> Fetch<TypeAttrs> {
        Ok(self.item_attrs.get(&item).copied().unwrap_or_default())
    }

    fn same_crate(&self, _seal: Seal, caller: ItemKey, item: ItemKey) -> Fetch<bool> {
        let body = self.items.get(&caller).ok_or(Missing)?;
        let declaration = self.items.get(&item).ok_or(Missing)?;
        Ok(body.krate == declaration.krate)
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
        let arena = blaze_own::HeapArena::new();
        let scratch = arena.alloc();
        let mut local_tys = PortableTys::new_in(scratch);
        let mut copied = Buffer::with_capacity_in(args.len(), scratch);
        for &arg in args {
            let Ok(c) = local_tys.copy_from(types, arg, None) else {
                return Ok(ConstHolds::Error);
            };
            copied.push(c);
        }
        let Ok(list) = local_tys.intern_list(&copied) else {
            return Ok(ConstHolds::Error);
        };
        let Some(key) = ConstStore::key_of(cond, list, &local_tys, scratch) else {
            return Ok(ConstHolds::Error);
        };
        let record = self.const_store.records.get(&key).ok_or(Missing)?;
        match decode_scalar_bool(record) {
            Some(true) => Ok(ConstHolds::True),
            Some(false) => Ok(ConstHolds::False),
            None => Ok(ConstHolds::Error),
        }
    }

    fn const_params(&self, _seal: Seal, item: ItemKey) -> Fetch<ConstParams<'_>> {
        let params = self.const_params.get(&item).map(|v| v.as_slice()).unwrap_or(&[]);
        Ok(ConstParams { params, types: self.tys.view() })
    }
}

fn local_value_key(owner: ItemKey, local: form::LocalItem) -> ItemKey {
    anon_const_key(owner, 6, local.range.raw().start)
}

#[derive(Clone, Copy)]
enum PendingConst {
    Item(ItemKey),
    Expression { key: ItemKey, range: BodyRange, scope: Option<ScopeId>, output: ConstContext },
}

struct DeferredArg {
    key: ItemKey,
    range: BodyRange,
    scope: Option<ScopeId>,
    offset: u32,
    slot: Option<u32>,
}

/// Written-type adapter for `blaze_typeck::zir::to_typeck` over `LowerContext` + `ParamScope`.
struct BodyTypesAdapter<'w, 's, 'n> {
    owner: ItemKey,
    module: ScopeItemKey,
    modules: &'s [ScopeItemKey],
    pending: Option<PendingConst>,
    deferred: Buffer<'s, DeferredArg>,
    by_index: Map<form::ConstIdx, usize, FixedState, Alloc<'s>>,
    copied: Map<u32, u32, FixedState, Alloc<'s>>,
    ctx: &'w BootstrapWorld<'w, 'n>,
    scope: &'s mut ParamScope<'n>,
    alloc: Alloc<'n>,
}

impl Types for BodyTypesAdapter<'_, '_, '_> {
    fn ty(&mut self, view: &ZirBodyView<'_>, t: TypeId, tys: &mut PortableTys<'_>) -> Result<PTy, Refused> {
        // Reuse the head's Output, including any nested return opaques. The
        // body scope cannot introduce fresh return-position impl Trait.
        let flags = *view.head.get(head::FLAGS).ok_or(Refused::Form {
            what: "missing body signature flags", range: Default::default(),
        })?;
        if flags & sig::ASYNC != 0 && view.head_opt(head::TY) == Some(t.0) {
            let source = self.ctx.tys.view();
            let Some(sig) = self.ctx.fn_sigs.get(&self.owner) else {
                return Err(Refused::Form { what: "missing async signature", range: view.site(view.type_range(t)?)? });
            };
            if let PNode::Opaque(key, _) = source.node(sig.output)? {
                if let Some(bounds) = self.ctx.predicates.get(&key) {
                    for &clause in bounds.iter() {
                        if let PClause::Projection { name, term, .. } = clause {
                            if name == Name::of("Output") {
                                return Ok(tys.copy_from(source, term, None)?);
                            }
                        }
                    }
                }
            }
            return Err(Refused::Form {
                what: "async fn signature missing Future::Output", range: view.site(view.type_range(t)?)?,
            });
        }
        let ty = lower_type_ref(view, t, self.module, self.ctx, self.scope, None, tys, self.alloc)?;
        if self.scope.pointer_bound(t).is_some() {
            return Err(Refused::Form {
                what: "function pointer effect bounds in body annotations are unsupported",
                range: view.site(view.type_range(t)?)?,
            });
        }
        Ok(ty)
    }

    fn name_arg(
        &mut self,
        view: &ZirBodyView<'_>,
        t: TypeId,
        name: &str,
        tys: &mut PortableTys<'_>,
    ) -> Result<ConstTerm, Refused> {
        // A bare argument names a type first. Only a value can be shadowed
        // by a block constant, whose initializer may itself require evaluation.
        let previous_bound = self.scope.pending_bound;
        let arg = self.ty(view, t, tys)?;
        let local = if matches!(tys.view().node(arg)?, PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(_)) {
            if let form::TypeRef::Path(path) = view.ty(t)? {
                view.path(path)?.scope.and_then(|scope| {
                    self.ctx.block_value(self.owner, scope, Name::of(blaze_scope::task::unraw(name)))
                })
            } else {
                None
            }
        } else {
            None
        };
        if let Some(key) = local.filter(|key| self.ctx.items.get(key).map_or(false, |info| matches!(info.detail, ItemDetail::Const { .. }))) {
            // The block item hides a module constant of the same name.
            self.scope.pending_bound = previous_bound;
            let Some(bits) = self.ctx.eval_const_bits(key) else {
                self.pending = Some(PendingConst::Item(key));
                return Err(Refused::Form {
                    what: "unevaluated local const argument",
                    range: view.site(view.type_range(t)?)?,
                });
            };
            let Some(sig) = self.ctx.fn_sigs.get(&key) else {
                return Err(Refused::Form { what: "missing constant signature", range: view.site(view.type_range(t)?)? });
            };
            let ty = tys.copy_from(self.ctx.tys.view(), sig.output, None)?;
            return Ok(ConstTerm::Is(tys.intern(PNode::ConstValue { ty, bits })?));
        }
        Ok(ConstTerm::Is(arg))
    }

    /// A partial turbofish on an ADT takes its trailing defaults. An omitted
    /// turbofish still requests inference, and a missing required argument
    /// stays a count error. The converter excludes the synthetic absolute root.
    fn alias_args(
        &mut self,
        view: &ZirBodyView<'_>,
        path: PathIdx,
        ns: PathNs,
        written: &[&[PTy]],
        tys: &mut PortableTys<'_>,
        out: &mut dyn FnMut(PTy),
    ) -> Result<Option<u32>, Refused> {
        if written.iter().all(|args| args.is_empty()) {
            return Ok(None);
        }
        let p = view.path(path)?;
        let Some(scope) = p.scope else { return Ok(None) };
        let range = view.site(view.path_range(path)?)?;
        let invalid = || Refused::Form { what: "invalid alias path index", range };
        let module = *self.modules.get(crate::index(scope.0)).ok_or_else(invalid)?;
        let mut texts = Buffer::new_in(self.alloc);
        if p.absolute {
            texts.push("{{root}}");
        }
        for &row in view.segments(p)? {
            let segment = form::Segment::decode(row)?;
            let text = match segment.kind {
                form::SegKind::Ident => {
                    let Some(i) = segment.name else { return Ok(None) };
                    blaze_scope::task::unraw(view.name_text(i)?)
                }
                form::SegKind::Crate => "crate",
                form::SegKind::DollarCrate => "$crate",
                form::SegKind::SelfMod => "self",
                form::SegKind::Super => "super",
                form::SegKind::SelfTy | form::SegKind::Anchor => return Ok(None),
            };
            texts.push(text);
        }
        let prefix = path_prefix(&texts);
        if prefix == texts.len() {
            return Ok(None);
        }
        let first = *texts.first().ok_or_else(invalid)?;
        if prefix == 0 && self.scope.lookup(Name::of(first)).map_or(false, |param| {
            param.is_const || !self.ctx.block_shadows_type(self.owner, scope, first)
        }) {
            return Ok(None);
        }
        let Some((site, kind)) = path_site(self.ctx.names, module, view.mark_of_path(path)?, first, prefix)
            else { return Ok(None) };
        let name = Written { kind, segments: texts.get(prefix..).ok_or_else(invalid)? };
        let Ok(found) = self.ctx.body_name(self.owner, scope, site, ns, name, self.alloc) else { return Ok(None) };
        let Some(last) = found.consumed.checked_sub(1) else { return Ok(None) };
        let mut at = prefix.checked_sub(usize::from(p.absolute))
            .and_then(|base| base.checked_add(last)).ok_or_else(invalid)?;
        let mut own = *written.get(at).ok_or_else(invalid)?;
        let mut key = to_tc_key(found.def.key);
        if let Some(&(adt, _, _)) = self.ctx.variant_parents.get(&key) {
            // E::<T>::V and E::V::<T> are both valid. Leave E::<T>::V::<T>
            // intact for the checker's duplicate-arguments diagnostic.
            key = adt;
            if let Some(prev) = at.checked_sub(1) {
                let previous = *written.get(prev).ok_or_else(invalid)?;
                if !previous.is_empty() {
                    if !own.is_empty() { return Ok(None) }
                    at = prev;
                    own = previous;
                }
            }
        }
        let Some(defaults) = self.ctx.head_defaults.get(&key) else { return Ok(None) };
        if own.is_empty() || own.len() >= defaults.len() {
            return Ok(None);
        }
        let mut args = Buffer::with_capacity_in(defaults.len(), self.alloc);
        args.extend_from_slice(own);
        for &default in defaults.iter().skip(own.len()) {
            let Some(ty) = default else { return Ok(None) };
            let applied = tys.copy_from(self.ctx.tys.view(), ty, Some(&args))?;
            args.push(applied);
        }
        let index = u32::try_from(at).map_err(|_| invalid())?;
        for &arg in args.iter() {
            out(arg);
        }
        Ok(Some(index))
    }

    fn repeat_term(
        &mut self,
        view: &ZirBodyView<'_>,
        len: ExprId,
        tys: &mut PortableTys<'_>,
    ) -> Result<ConstTerm, Refused> {
        // [value; N] uses the owner's parameter index until monomorphization.
        // A block item of the same name takes precedence over that parameter.
        let mut leaf = len;
        loop {
            match view.expr(leaf)? {
                form::Expr::Paren(inner) => leaf = inner,
                form::Expr::Block { stmts, tail: Some(inner), kind: form::BlockKind::Plain, .. }
                    if stmts.len == 0 => leaf = inner,
                form::Expr::Missing | form::Expr::Lit(..) | form::Expr::Local { .. } | form::Expr::Path(..)
                | form::Expr::Block { .. } | form::Expr::If { .. } | form::Expr::Let { .. }
                | form::Expr::Match { .. } | form::Expr::Loop { .. } | form::Expr::Break { .. }
                | form::Expr::Continue { .. } | form::Expr::Return { .. } | form::Expr::Become { .. }
                | form::Expr::Yield { .. } | form::Expr::Call { .. } | form::Expr::MethodCall { .. }
                | form::Expr::Field { .. } | form::Expr::TupleField { .. } | form::Expr::Unary { .. }
                | form::Expr::Binary { .. } | form::Expr::Assign { .. } | form::Expr::AssignOp { .. }
                | form::Expr::Ref { .. } | form::Expr::OutRef { .. } | form::Expr::Cast { .. }
                | form::Expr::Tuple { .. } | form::Expr::Array { .. } | form::Expr::Repeat { .. }
                | form::Expr::Struct { .. } | form::Expr::Index { .. } | form::Expr::ReflectedField { .. }
                | form::Expr::Closure { .. } | form::Expr::FormatArgs { .. } | form::Expr::MacroCall { .. }
                | form::Expr::Asm { .. } | form::Expr::OffsetOf { .. } | form::Expr::Underscore
                | form::Expr::Await(..) | form::Expr::Do(..) | form::Expr::Defer(..) | form::Expr::Record { .. }
                | form::Expr::InlineFor { .. } | form::Expr::InferredVariant { .. } => break,
            }
        }
        if let form::Expr::Path(id) = view.expr(leaf)? {
            let path = view.path(id)?;
            if !path.absolute {
                if let [row] = view.segments(path)? {
                    let segment = form::Segment::decode(*row)?;
                    if segment.kind == form::SegKind::Ident && !segment.has_args && !segment.parenthesized {
                        if let Some(index) = segment.name {
                            let name = Name(view.name(index)?);
                            if let Some(param) = self.scope.lookup(name).filter(|p| {
                                p.is_const && path.scope.and_then(|scope| self.ctx.block_value(self.owner, scope, name)).is_none()
                            }) {
                                return Ok(ConstTerm::Is(tys.intern(PNode::ConstParam(param.index))?));
                            }
                        }
                    }
                }
            }
        }
        let n = self.repeat_len(view, len)?;
        Ok(ConstTerm::Is(tys.usize_value(n)?))
    }

    fn repeat_len(&mut self, view: &ZirBodyView<'_>, len: ExprId) -> Result<u64, Refused> {
        let range = view.expr_range(len)?;
        let text = view.text_at(range)?.trim();
        if matches!(view.expr(len)?, form::Expr::Lit(_)) {
            if let Some(v) = parse_int_literal(text).and_then(|v| u64::try_from(v).ok()) {
                return Ok(v);
            }
        }
        let written = Written { kind: PathKind::Plain, segments: &[text] };
        let scope = if let form::Expr::Path(path) = view.expr(len)? { view.path(path)?.scope } else { None };
        if let Some(key) = scope.and_then(|scope| {
            self.ctx.block_value(self.owner, scope, Name::of(blaze_scope::task::unraw(text)))
        }) {
            if !self.ctx.items.get(&key).map_or(false, |info| matches!(info.detail, ItemDetail::Const { .. })) {
                return Err(Refused::Form { what: "array length names a non-constant item", range: view.site(range)? });
            }
            if let Some(v) = self.ctx.eval_const_u64(key) {
                return Ok(v);
            }
            self.pending = Some(PendingConst::Item(key));
            return Err(Refused::Form { what: "unevaluated local array length", range: view.site(range)? });
        }
        if let Some(resolved) = scope.and_then(|scope| {
            let site = *self.modules.get(crate::index(scope.0))?;
            self.ctx.path(Some((self.owner, scope)), site, Namespace::Values, written, self.alloc).ok()
        }) {
            let key = to_tc_key(resolved.def.key);
            if let Some(v) = self.ctx.eval_const_u64(key) {
                return Ok(v);
            }
            if self.ctx.items.get(&key).map_or(false, |info| matches!(info.detail, ItemDetail::Const { .. })) {
                self.pending = Some(PendingConst::Item(key));
                return Err(Refused::Form { what: "unevaluated array length", range: view.site(range)? });
            }
        }
        // A qualified associated constant or a const call needs the type checker
        // and evaluator, just as an explicit constant initializer would.
        let key = anon_const_key(self.owner, 8, len.0);
        if let Some(v) = self.ctx.eval_const_u64(key) {
            return Ok(v);
        }
        let scope = match view.expr(len)? {
            form::Expr::Block { scope, .. } => view.scope(scope)?.parent,
            form::Expr::Path(path) => view.path(path)?.scope,
            form::Expr::Missing | form::Expr::Lit(..) | form::Expr::Local { .. } | form::Expr::Paren(..)
            | form::Expr::If { .. } | form::Expr::Let { .. } | form::Expr::Match { .. } | form::Expr::Loop { .. }
            | form::Expr::Break { .. } | form::Expr::Continue { .. } | form::Expr::Return { .. }
            | form::Expr::Become { .. } | form::Expr::Yield { .. } | form::Expr::Call { .. }
            | form::Expr::MethodCall { .. } | form::Expr::Field { .. } | form::Expr::TupleField { .. }
            | form::Expr::Unary { .. } | form::Expr::Binary { .. } | form::Expr::Assign { .. }
            | form::Expr::AssignOp { .. } | form::Expr::Ref { .. } | form::Expr::OutRef { .. }
            | form::Expr::Cast { .. } | form::Expr::Tuple { .. } | form::Expr::Array { .. }
            | form::Expr::Repeat { .. } | form::Expr::Struct { .. } | form::Expr::Index { .. }
            | form::Expr::ReflectedField { .. } | form::Expr::Closure { .. } | form::Expr::FormatArgs { .. }
            | form::Expr::MacroCall { .. } | form::Expr::Asm { .. } | form::Expr::OffsetOf { .. }
            | form::Expr::Underscore | form::Expr::Await(..) | form::Expr::Do(..) | form::Expr::Defer(..)
            | form::Expr::Record { .. } | form::Expr::InlineFor { .. } | form::Expr::InferredVariant { .. } => {
                let mut enclosing = None;
                for i in 0..view.paths.len() {
                    let Ok(index) = u32::try_from(i) else {
                        return Err(Refused::Form { what: "too many paths", range: view.site(range)? });
                    };
                    let path = PathIdx(index);
                    if range.cover(view.path_range(path)?) == Some(range) {
                        if let Some(block) = view.path(path)?.scope {
                            enclosing = Some(block);
                            break;
                        }
                    }
                }
                enclosing
            }
        };
        self.pending = Some(PendingConst::Expression { key, range, scope, output: ConstContext::ArrayLength });
        Err(Refused::Form { what: "unevaluated array repeat expression", range: view.site(range)? })
    }

    fn const_arg(
        &mut self,
        view: &ZirBodyView<'_>,
        c: form::ConstIdx,
        tys: &mut PortableTys<'_>,
    ) -> Result<PTy, Refused> {
        self.const_arg_in(view, c, None, 0, tys)
    }

    fn const_arg_slot(&mut self, c: form::ConstIdx, slot: u32) {
        if let Some(index) = self.by_index.remove(&c) {
            if let Some(arg) = self.deferred.get_mut(index) {
                arg.slot = Some(slot);
            }
        }
    }

    fn copy_arg_slots(&mut self, old: List, new: List) {
        // Alias expansion appends a disjoint list once per segment. Only
        // nonempty lists have a unique start in the append-only table.
        if old.len != 0 && !self.deferred.is_empty() {
            self.copied.insert(old.start, new.start);
        }
    }

    fn const_term_at(
        &mut self,
        view: &ZirBodyView<'_>,
        c: form::ConstIdx,
        at: ArgAt,
        tys: &mut PortableTys<'_>,
    ) -> Result<ConstTerm, Refused> {
        self.const_arg_in(view, c, view.path(at.path)?.scope, at.index, tys).map(ConstTerm::Is)
    }

    fn method_const_term(
        &mut self,
        view: &ZirBodyView<'_>,
        c: form::ConstIdx,
        scope: ScopeId,
        tys: &mut PortableTys<'_>,
    ) -> Result<ConstTerm, Refused> {
        self.const_arg_in(view, c, Some(scope), 0, tys).map(ConstTerm::Is)
    }
}

impl BodyTypesAdapter<'_, '_, '_> {
    // A braced argument gets a separate body. Retain the enclosing call's
    // scope so that body sees block items and imports, just like a repeat.
    fn const_arg_in(
        &mut self,
        view: &ZirBodyView<'_>,
        c: form::ConstIdx,
        scope: Option<ScopeId>,
        offset: u32,
        tys: &mut PortableTys<'_>,
    ) -> Result<PTy, Refused> {
        let key = anon_const_key(self.owner, 10, c.0);
        if let Some(bits) = self.ctx.eval_const_bits(key) {
            let Some(sig) = self.ctx.fn_sigs.get(&key) else {
                return Err(Refused::Form { what: "missing constant signature", range: view.site(view.const_range(c)?)? });
            };
            let ty = tys.copy_from(self.ctx.tys.view(), sig.output, None)?;
            return Ok(tys.intern(PNode::ConstValue { ty, bits })?);
        }
        // A forwarded parameter or enum variant already carries its identity.
        // Integer folding here would commit to usize before method selection.
        let range = view.const_range(c)?;
        let raw = view.text_at(range)?.trim();
        let inner = raw.strip_prefix('{').and_then(|s| s.strip_suffix('}')).map_or(raw, str::trim);
        let name = Name::of(blaze_scope::task::unraw(inner));
        if scope.and_then(|id| self.ctx.block_value(self.owner, id, name)).is_none() {
            if let Some(param) = self.scope.lookup(name).filter(|param| param.is_const) {
                return Ok(tys.intern(PNode::ConstParam(param.index))?);
            }
            if let Some((adt, index)) = const_path(view, range, inner, self.module, self.ctx, self.alloc)?
                .and_then(|item| self.ctx.unit_variant(item))
            {
                return Ok(tys.variant_value(adt, index)?);
            }
        }
        self.by_index.insert(c, self.deferred.len());
        self.deferred.push(DeferredArg { key, range, scope, offset, slot: None });
        Ok(tys.intern(PNode::Infer)?)
    }
}

/// Shared `LayoutFacts` implementation over `BootstrapWorld` (used by both `ConstWorld` and `Adts`).
struct WorldLayoutFacts<'w, 'n, 's> {
    world: &'w BootstrapWorld<'w, 'n>,
    // Ground IDs and pending coroutine requests outlive the work used to resolve them.
    scratch: Alloc<'s>,
    pending: core::cell::Cell<Option<coroutines::Request<'n>>>,
    failed_unit: core::cell::Cell<Option<usize>>,
    body_root: Option<BodyConstRoot>,
}

impl LayoutFacts for WorldLayoutFacts<'_, '_, '_> {
    fn coroutine(&self, owner: ItemKey, ordinal: u32) -> Option<blaze_build::CoroutineFacts<'_>> {
        let entry = self.world.checked_bodies.get(&owner)?;
        let row = entry.coroutines.get(&ordinal)?;
        Some(blaze_build::CoroutineFacts {
            types: entry.capture_tys.view(), env: row.env, output: row.output,
        })
    }

    fn coroutine_state(&self, owner: ItemKey, ordinal: u32, args: &[PTy], _: PTys<'_>)
        -> Result<Option<blaze_build::StateShape>, LayoutMissing>
    {
        self.split(owner, ordinal, args).map(|co| Some(co.state))
    }

    fn coroutine_niche(&self, owner: ItemKey, ordinal: u32, args: &[PTy], _: PTys<'_>)
        -> Result<Option<blaze_build::StateNiche>, LayoutMissing>
    {
        self.split(owner, ordinal, args).map(|co| Some(co.niche))
    }

    fn opaque_hidden(&self, opaque: ItemKey, args: &[PTy], ground: &mut PortableTys<'_>) -> Result<PTy, BuildError> {
        let Some(&(owner, hidden)) = self.world.opaque_hidden.get(&opaque) else {
            return Err(BuildError::Malformed { what: "opaque return without a declaring function" });
        };
        // A trait's opaque is indexed by Self. Select the same method as the
        // call, then substitute its impl arguments into the matching return
        // position. An inherited default still uses its own checked body.
        if self.world.buckets.assoc_parents.get(&owner)
            .map_or(false, |parent| self.world.buckets.traits.get(&parent.container).is_some())
        {
            let params = ground.intern_list(args).map_err(|_| BuildError::Malformed {
                what: "cannot intern trait method arguments for opaque return",
            })?;
            let target = resolve_method(self.world, owner, params, ground, self.scratch)
                .map_err(BuildError::Select)?;
            if target.item != owner {
                let decl = self.world.fn_sig_view(owner).ok_or(BuildError::MissingRecord { item: owner })?;
                let method = self.world.fn_sig_view(target.item)
                    .ok_or(BuildError::MissingRecord { item: target.item })?;
                let place = blaze_build::instance::rpitit_place(
                    decl.types, decl.output, method.types, method.output, opaque, self.scratch,
                ).map_err(|what| BuildError::UnsupportedSig { what })?;
                let mut impl_args = Buffer::new_in(self.scratch);
                impl_args.extend_from_slice(ground.view().list(target.args).map_err(|_| BuildError::Malformed {
                    what: "impl arguments outside the ground type table",
                })?);
                return blaze_build::instance::ground(method.types, place, &impl_args, ground, self.scratch, self);
            }
        }
        let entry = self.world.checked_bodies.get(&owner)
            .ok_or(BuildError::OpaqueOwnerUnchecked { opaque, owner })?;
        let ty = hidden.ok_or(BuildError::UnsupportedSig { what: "opaque return with no inferred hidden type" })?;
        blaze_build::instance::ground(entry.checked.types.view(), ty, args, ground, self.scratch, self)
    }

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
        if let Some(&item) = self.world.const_store.explicit_discr_items.get(&(key, variant)) {
            return Err(LayoutMissing { item });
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
        match normalize_projection(self.world, trait_, name, args, ground, self.scratch) {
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

/// A const block or promoted value has its own record and code identity but shares the checked owner.
#[derive(Clone, Copy)]
struct BodyConstRoot {
    item: ItemKey,
    owner: ItemKey,
    root: ExprId,
    skip_adjusts: Option<ExprId>,
}

fn promoted_item(owner: ItemKey, borrow: ExprId) -> ItemKey {
    anon_const_key(owner, 5, borrow.0)
}

fn const_block_item(owner: ItemKey, block: ExprId) -> ItemKey {
    anon_const_key(owner, 7, block.0)
}

// Both CTFE and the builder use blaze-build's type printer. Supply only the declaration
// spellings that cannot be recovered from the hashes in the checked type table.
impl blaze_build::type_name::TypeNames for WorldLayoutFacts<'_, '_, '_> {
    fn item_path(&self, item: ItemKey, out: &mut dyn FnMut(&str)) -> bool {
        let mut path = Text::new_in(self.scratch);
        let mut suffix = Buffer::new_in(self.scratch);
        let mut at = item;
        for _ in 0..=self.world.items.len() {
            if let Some(&(adt, index, _)) = self.world.variant_parents.get(&at) {
                let Some(info) = self.world.items.get(&adt) else { return false };
                let Some(v) = self.world.names.variants(info.scope_key).and_then(|vs| vs.get(crate::index(index))) else {
                    return false;
                };
                suffix.push(blaze_scope::task::unraw(v.name));
                at = adt;
                continue;
            }
            let Some(&info) = self.world.items.get(&at) else { return false };
            if let Some(prefix) = self.world.impl_paths.get(&at) {
                let Some(prefix) = *prefix else { return false };
                path.push_str(prefix);
            } else if let Some(owner) = info.container.or_else(|| self.world.enclosing_blocks.get(&at).map(|e| e.0)) {
                let Some(name) = info.name else { return false };
                suffix.push(blaze_scope::task::unraw(name));
                at = owner;
                continue;
            } else if !self.world.declared_path(at, &mut path) {
                return false;
            }
            while let Some(name) = suffix.pop() {
                path.push_str("::");
                path.push_str(name);
            }
            if path.len() > blaze_build::type_name::MAX_TEXT { return false; }
            out(path.as_str());
            return true;
        }
        false
    }

    fn assoc_type_name(&self, trait_: ItemKey, name: Name, out: &mut dyn FnMut(&str)) -> bool {
        let Some(member) = self.world.buckets.assoc_items.get(&(trait_, name)) else { return false };
        if !matches!(member.kind, AssocKind::Type) { return false; }
        let Some(text) = self.world.items.get(&member.item).and_then(|i| i.name) else { return false };
        out(blaze_scope::task::unraw(text));
        true
    }

    fn variant_name(&self, adt: ItemKey, variant: u32, out: &mut dyn FnMut(&str)) -> bool {
        let Some(info) = self.world.items.get(&adt) else { return false };
        let Some(v) = self.world.names.variants(info.scope_key).and_then(|vs| vs.get(crate::index(variant))) else {
            return false;
        };
        out(blaze_scope::task::unraw(v.name));
        true
    }

    fn field_name(&self, adt: ItemKey, variant: u32, field: u32, out: &mut dyn FnMut(&str)) -> bool {
        let Some(&text) = self.world.field_names.get(&(adt, variant, field)) else { return false };
        out(text);
        true
    }
}

impl<'n> BootstrapWorld<'_, 'n> {
    fn impl_path(
        &self,
        view: &ZirBodyView<'_>,
        id: TypeId,
        self_ty: PTy,
        trait_: Option<ItemKey>,
        scratch: Alloc<'_>,
    ) -> Option<&'n str> {
        let written = view.text_at(view.type_range(id).ok()?).ok()?;
        let adt = self.tys.view().node(self_ty).ok().and_then(adt_key);
        let mut path = Text::new_in(scratch);
        let bracketed = trait_.is_some() || adt.is_none();
        if bracketed { path.push_str("<"); }
        if let Some(key) = adt {
            if !self.declared_path(key, &mut path) { return None; }
            if let Some(start) = written.find('<') { path.push_str(written.get(start..)?); }
        } else {
            path.push_str(written);
        }
        if let Some(key) = trait_ {
            path.push_str(" as ");
            if !self.declared_path(key, &mut path) { return None; }
        }
        if bracketed { path.push_str(">"); }
        Some(self.bump.alloc_str(path.as_str()))
    }

    fn declared_path(&self, item: ItemKey, path: &mut Text<'_>) -> bool {
        let Some(info) = self.items.get(&item) else { return false };
        let Some(name) = info.name else { return false };
        if crate::scope::named_module_parts(self.names.krate(info.krate), info.module, |part| {
            if !part.is_empty() {
                path.push_str(blaze_scope::task::unraw(part));
                path.push_str("::");
            }
        }).is_none() { return false; }
        path.push_str(blaze_scope::task::unraw(name));
        true
    }
}

impl WorldLayoutFacts<'_, '_, '_> {
    // Inline constants and promotions share the checked owner's edition and stability.
    fn caller_owner(&self, caller: ItemKey) -> ItemKey {
        self.body_root.filter(|root| root.item == caller).map_or(caller, |root| root.owner)
    }

    fn call_purity(&self, caller: ItemKey, callee: ItemKey) -> Option<ConstPurityVerdict> {
        let owner = self.caller_owner(caller);
        let body = self.world.checked_bodies.get(&owner)?;
        self.world.fn_sigs.get(&callee)?.call_purity(body.blaze_edition)
    }
}

impl ConstWorld for WorldLayoutFacts<'_, '_, '_> {
    fn const_unstable_denied(&self, caller: ItemKey, callee: ItemKey) -> Option<Name> {
        self.world.unstable_feature(self.caller_owner(caller), callee)
    }

    fn option_adt(&self) -> Option<ItemKey> {
        let variant = self.world.lang_item_raw(LangItem::OptionNone)
            .or_else(|| self.world.lang_item_raw(LangItem::OptionSome))?;
        self.world.variant_parents.get(&variant).map(|&(adt, _, _)| adt)
    }

    fn result_adt(&self) -> Option<ItemKey> {
        self.world.result_adt
    }

    fn is_pure_consteval(&self, caller: ItemKey, callee: ItemKey) -> bool {
        self.call_purity(caller, callee) == Some(ConstPurityVerdict::AllowedByPurity)
    }

    fn const_purity_denied(&self, caller: ItemKey, callee: ItemKey) -> bool {
        matches!(self.call_purity(caller, callee), None | Some(ConstPurityVerdict::RejectedImpure { .. }))
    }

    fn type_names(&self) -> Option<&dyn blaze_build::type_name::TypeNames> {
        Some(self)
    }

    fn body(&self, item: ItemKey) -> Fetch<Option<Typed<'_>>> {
        let body_root = self.body_root.filter(|p| p.item == item);
        let owner = body_root.map_or(item, |p| p.owner);
        let Some(entry) = self.world.checked_bodies.get(&owner) else {
            // A foreign address can be relocated, but its value is never
            // available to consteval. Missing would request a body check.
            if self.world.items.get(&owner).map_or(false, |info| info.foreign_abi.is_some()) {
                return Ok(None);
            }
            return Err(Missing);
        };
        let mut typed = Typed::new(
            entry.ctfe_view(),
            &entry.checked,
            entry.text,
            entry.lits.lend(),
            entry.hash,
        );
        if let Some(p) = body_root {
            typed.body.root = p.root;
            typed.body.params = &[];
            typed.skip_adjusts = p.skip_adjusts;
        }
        Ok(Some(typed))
    }

    fn fn_kind(&self, item: ItemKey) -> FnKind {
        self.world.const_kind(item)
    }

    fn resolve(
        &self,
        item: ItemKey,
        args: List,
        ground: &mut PortableTys<'_>,
        scratch: Alloc<'_>,
    ) -> Option<(ItemKey, List)> {
        if self.world.buckets.assoc_parents.get(&item)
            .map_or(false, |parent| self.world.buckets.traits.get(&parent.container).is_some())
        {
            return match resolve_method(self.world, item, args, ground, scratch) {
                Ok(resolved) => Some((resolved.item, resolved.args)),
                Err(_) => None,
            };
        }
        Some((item, args))
    }

    fn code_id(&self, item: ItemKey) -> ContentId {
        item_symbol_id(item)
    }

    fn code_signature(&self, item: ItemKey) -> Option<FnSig<'_>> {
        self.world.reflected_definition(item)?;
        self.world.fn_sig_view(item)
    }

    fn transitive_code_id(
        &self, item: ItemKey, dependencies: &[ItemKey],
    ) -> Result<ContentId, blaze_build::code_hash::FnCodeHashError> {
        self.world.reflected_id(item, dependencies, self.scratch, &self.failed_unit)
            .ok_or(blaze_build::code_hash::FnCodeHashError::MissingBody)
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
        Some(resolve_drop_impl(self.world, ty, ground, self.scratch))
    }

    fn implements_trait(
        &self,
        concrete: PTy,
        trait_: ItemKey,
        args: List,
        ground: &mut PortableTys<'_>,
    ) -> Option<Result<bool, BuildError>> {
        let Ok(rest) = ground.view().list(args) else {
            return Some(Err(BuildError::Malformed {
                what: "trait arguments outside the ground type table",
            }));
        };
        let mut all = Buffer::with_capacity_in(1 + rest.len(), self.scratch);
        all.push(concrete);
        all.extend_from_slice(rest);
        Some(holds(self.world, trait_, &all, ground, self.scratch).map_err(BuildError::Select))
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
    world: &BootstrapWorld<'_, '_>,
    ty: PTy,
    ground: &PortableTys<'_>,
    alloc: Alloc<'_>,
) -> Result<Option<ItemKey>, BuildError> {
    let node = ground.view().node(ty).map_err(|_| BuildError::Malformed {
        what: "drop type outside the ground type table",
    })?;
    let PNode::Adt(adt_key, _) = node else {
        return Ok(None);
    };
    let Some(drop_trait) = world.lang_item_raw(LangItem::Drop) else {
        return Ok(None);
    };
    match adt_drop_impl(world, drop_trait, adt_key, alloc).map_err(BuildError::Select)? {
        Some(_) => world
            .buckets
            .assoc_items
            .get(&(drop_trait, Name::of("drop")))
            .map(|a| Some(a.item))
            .ok_or(BuildError::NoLangFn { expr: None, name: "drop" }),
        None => Ok(None),
    }
}

/// One immutable view of the declarations and one append-only ground table.
/// A retry after checking an opaque owner or splitting a coroutine starts fresh.
struct Callees<'s> {
    targets: core::cell::RefCell<Map<Instance, Instance, FixedState, Alloc<'s>>>,
}

impl<'s> Callees<'s> {
    fn new(alloc: Alloc<'s>) -> Self {
        let targets: Map<Instance, Instance, FixedState, Alloc<'s>> =
            Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
        Self { targets: core::cell::RefCell::new(targets) }
    }

    fn resolve(
        &self,
        world: &BootstrapWorld<'_, '_>,
        callee: Instance,
        ground: &mut PortableTys<'_>,
        scratch: Alloc<'_>,
    ) -> Result<Instance, BuildError> {
        if let Some(&target) = self.targets.borrow().get(&callee) {
            return Ok(target);
        }
        let target = resolve_callee(world, callee, ground, scratch)?;
        self.targets.borrow_mut().insert(callee, target);
        Ok(target)
    }
}

/// Keep the targets selected for hidden caller arguments through edge discovery.
struct LoweredBody<'s> {
    built: Built<Alloc<'s>>,
    callees: Callees<'s>,
}

type BodyConsts<'s> = Map<(ItemKey, Buffer<'s, PTy>), RecordKey, FixedState, Alloc<'s>>;

/// `LayoutFacts` + `Adts` adapter for `blaze_build::build` / `build_closure` / shims.
struct BodyBuildAdts<'w, 'n, 'b, 'z, 's> {
    callees: Callees<'s>,
    world: &'w BootstrapWorld<'w, 'n>,
    facts: WorldLayoutFacts<'w, 'n, 's>,
    owner: ItemKey,
    zir: Option<&'b ZirBodyView<'z>>,
    /// Pre-evaluated generic const records keyed by `(const_item, ground_args_slice)`.
    pre_eval_consts: &'w BodyConsts<'s>,
    scratch_bump: Bump<'s>,
}

impl<'w, 'n, 'b, 'z, 's> BodyBuildAdts<'w, 'n, 'b, 'z, 's> {
    fn new(
        world: &'w BootstrapWorld<'w, 'n>,
        owner: ItemKey,
        zir: Option<&'b ZirBodyView<'z>>,
        pre_eval_consts: &'w BodyConsts<'s>,
        scratch_bump: Bump<'s>,
    ) -> Self {
        let facts = WorldLayoutFacts::new(world, scratch_bump.alloc());
        let callees = Callees::new(scratch_bump.alloc());
        Self { world, facts, owner, zir, pre_eval_consts, scratch_bump, callees }
    }

    fn finish(self, built: Built<Alloc<'s>>) -> LoweredBody<'s> {
        LoweredBody { built, callees: self.callees }
    }

    fn tracked_site(&self, item: ItemKey, site: Option<u32>) -> Result<CallerSite<'_>, SiteGap> {
        let (file, _, fixed) = source_anchor(self.world.names, &self.world.locations, &self.world.items, item)?;
        let info = self.world.items.get(&item).ok_or(SiteGap::NoRow { item })?;
        let path = self.world.crate_envs.get(info.krate).copied().ok_or(SiteGap::NoRow { item })?
            .and_then(|env| env.shown_file(file.shown, self.facts.scratch))
            .ok_or(SiteGap::NoAnchor { item })?;
        let offset = if fixed {
            0
        } else if let Some(offset) = site {
            offset
        } else {
            signature_start(info.text, self.world.names.edition(info.krate), self.facts.scratch)
                .ok_or(SiteGap::PastAttributes { item })?
        };
        Ok(CallerSite { file: self.scratch_bump.alloc_str(path.as_str()), item, offset })
    }
}

impl Adts for BodyBuildAdts<'_, '_, '_, '_, '_> {
    fn type_names(&self) -> Option<&dyn blaze_build::type_name::TypeNames> {
        Some(&self.facts)
    }

    fn object_trait(&self, key: ItemKey) -> Option<blaze_build::vtable::ObjectTrait<'_>> {
        self.world.object_trait(key)
    }

    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
        self.world.adt_view(key)
    }

    fn int_lit(&self, owner: ItemKey, expr: ExprId) -> Option<u128> {
        let zir = self.zir.filter(|_| owner == self.owner)?;
        let range = zir.expr_range(expr).ok()?;
        let text = zir.text_at(range).ok()?;
        parse_scalar_literal(text)
    }

    fn int_pat(&self, owner: ItemKey, pat: PatId) -> Option<u128> {
        let zir = self.zir.filter(|_| owner == self.owner)?;
        let range = zir.pat_range(pat).ok()?;
        let text = zir.text_at(range).ok()?;
        parse_scalar_literal(text.trim_start_matches('-').trim_start())
    }

    fn float_lit(&self, owner: ItemKey, expr: ExprId) -> Option<u128> {
        let zir = self.zir.filter(|_| owner == self.owner)?;
        let range = zir.expr_range(expr).ok()?;
        let text = zir.text_at(range).ok()?;
        let checked = &self.world.checked_bodies.get(&owner)?.checked;
        let ty = *checked.expr_ty.get(crate::index(expr.0))?;
        parse_float_bits(text, checked.types.view().node(ty).ok()?, self.facts.scratch)
    }

    fn float_pat(&self, owner: ItemKey, pat: PatId) -> Option<u128> {
        let zir = self.zir.filter(|_| owner == self.owner)?;
        let range = zir.pat_range(pat).ok()?;
        let text = zir.text_at(range).ok()?;
        let checked = &self.world.checked_bodies.get(&owner)?.checked;
        let ty = *checked.pat_ty.get(crate::index(pat.0))?;
        // AIR applies the sign of a NegLit after reading the magnitude.
        let magnitude = text.trim_start().trim_start_matches('-');
        parse_float_bits(magnitude, checked.types.view().node(ty).ok()?, self.facts.scratch)
    }

    fn str_lit(&self, owner: ItemKey, expr: ExprId) -> Option<&str> {
        core::str::from_utf8(self.byte_str(owner, expr)?).ok()
    }

    fn byte_str(&self, owner: ItemKey, expr: ExprId) -> Option<&[u8]> {
        let zir = self.zir.filter(|_| owner == self.owner)?;
        let range = zir.expr_range(expr).ok()?;
        let raw = zir.text_at(range).ok()?;
        literals::bytes(raw, self.scratch_bump)
    }

    fn str_pat(&self, owner: ItemKey, pat: PatId) -> Option<&[u8]> {
        let zir = self.zir.filter(|_| owner == self.owner)?;
        let raw = zir.text_at(zir.pat_range(pat).ok()?).ok()?;
        literals::bytes(raw, self.scratch_bump)
    }

    fn format_template(&self, owner: ItemKey, expr: ExprId) -> Option<&[blaze_build::FmtPiece<'_>]> {
        let zir = self.zir.filter(|_| owner == self.owner)?;
        literals::template(zir, expr, self.scratch_bump)
    }

    fn lang_fn(&self, name: &str) -> Option<ItemKey> {
        self.world.langs_by_name.get(name).copied()
    }

    fn location_adt(&self) -> Option<ItemKey> {
        self.world.langs_by_name.get("panic_location").copied()
    }

    fn item_track_caller(&self, item: ItemKey) -> Option<bool> {
        self.world.fn_sigs.get(&item).map(|sig| sig.is_track_caller)
    }

    fn future_poll(&self) -> Option<ItemKey> {
        self.world.lang_item_raw(LangItem::FuturePoll)
    }

    fn async_items(&self) -> Option<blaze_build::AsyncItems> {
        let langs = &self.world.langs_by_name;
        let poll = *langs.get("Poll")?;
        let adt = self.world.adt_view(poll)?;
        let variant = |name: &str| {
            let index = adt.variants.iter().position(|v| v.name == Name::of(name))?;
            u32::try_from(index).ok()
        };
        Some(blaze_build::AsyncItems {
            into_future: self.world.lang_item_raw(LangItem::IntoFuture)?,
            poll,
            ready: variant("Ready")?,
            pending: variant("Pending")?,
            pin: *langs.get("pin")?,
            resume: *langs.get("coroutine_resume")?,
        })
    }

    fn fmt_argument_adt(&self) -> Option<ItemKey> {
        self.world.langs_by_name.get("format_argument").copied()
    }

    fn fmt_argument_new(&self, trait_: blaze_typeck::FmtTrait) -> Option<ItemKey> {
        use blaze_typeck::FmtTrait;
        let name = match trait_ {
            FmtTrait::Display => "new_display",
            FmtTrait::Debug => "new_debug",
            FmtTrait::LowerHex => "new_lower_hex",
            FmtTrait::UpperHex => "new_upper_hex",
            FmtTrait::Octal => "new_octal",
            FmtTrait::Binary => "new_binary",
            FmtTrait::LowerExp => "new_lower_exp",
            FmtTrait::UpperExp => "new_upper_exp",
            FmtTrait::Pointer => "new_pointer",
            FmtTrait::Count => "from_usize",
        };
        let shape = Shape::Adt(self.fmt_argument_adt()?);
        let mut found = None;
        for candidate in self.world.buckets.inherent(shape, Name::of(name)) {
            if matches!(candidate.kind, AssocKind::Fn { .. }) {
                if found.is_some() && found != Some(candidate.item) {
                    return None;
                }
                found = Some(candidate.item);
            }
        }
        found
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
        let item = self.world.runtime_definition(item).unwrap_or(item);
        let abi = self.world.fn_sigs.get(&item)?.header.abi;
        if abi == blaze_typeck::Abi::LlvmIntrinsic {
            // The builder declares target instructions with C convention.
            return Some(BuildAbi::C);
        }
        BuildAbi::from_typeck(abi).map(|(abi, _)| abi)
    }

    fn fn_sig_meta(&self, item: ItemKey) -> FnSigMeta<'_> {
        let Some(sig) = self.world.fn_sigs.get(&item) else {
            return FnSigMeta::default();
        };
        sig.sig_meta()
    }

    fn nounwind(&self, item: ItemKey) -> Option<bool> {
        let sig = self.world.fn_sigs.get(&item)?;
        if sig.is_nounwind {
            return Some(true);
        }
        BuildAbi::from_typeck(sig.header.abi).map(|(_, nounwind)| nounwind)
    }

    fn intrinsic(&self, item: ItemKey) -> Option<BuildIntrinsic> {
        self.world.intrinsic(item)
    }

    fn static_item(&self, item: ItemKey) -> Option<StaticItem> {
        self.world.statics.get(&item).copied()
    }

    fn const_record(&self, item: ItemKey, args: &[PTy]) -> Option<&dyn DataRead> {
        let rkey = if args.is_empty() {
            let ikey = instance_key(item_symbol_id(item), List::EMPTY, PTys::EMPTY, self.facts.scratch).ok()?;
            RecordKey::of(ikey)
        } else {
            let mut key_vec = Buffer::with_capacity_in(args.len(), self.facts.scratch);
            key_vec.extend_from_slice(args);
            *self.pre_eval_consts.get(&(item, key_vec))?
        };
        let record = self.world.const_store.records.get(&rkey)?;
        let data: &dyn DataRead = &record.data;
        Some(data)
    }

    fn promoted_record(&self, owner: ItemKey, borrow: ExprId, args: &[PTy]) -> Option<&dyn DataRead> {
        self.const_record(promoted_item(owner, borrow), args)
    }

    fn const_block_record(&self, owner: ItemKey, block: ExprId, args: &[PTy]) -> Option<&dyn DataRead> {
        self.const_record(const_block_item(owner, block), args)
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
        resolve_drop_impl(self.world, ty, ground, self.facts.scratch)
    }

    fn track_caller(
        &self,
        instance: Instance,
        ground: &mut PortableTys<'_>,
    ) -> Result<Option<bool>, BuildError> {
        // Callees belongs to this body and this ground overlay alone.
        let target = self.callees.resolve(self.world, instance, ground, self.facts.scratch)?;
        Ok(self.item_track_caller(target.item))
    }

    fn caller_site(&self, owner: ItemKey, expr: ExprId) -> Result<CallerSite<'_>, SiteGap> {
        let zir = self.zir.filter(|_| owner == self.owner).ok_or(SiteGap::NotLive { owner })?;
        let missing = SiteGap::NoRange { owner, expr };
        let range = zir.expr_range(expr).map_err(|_| missing)?;
        self.caller_site_at(owner, zir.site(range).map_err(|_| missing)?.start)
    }

    fn caller_site_at(&self, owner: ItemKey, offset: u32) -> Result<CallerSite<'_>, SiteGap> {
        // A copied expansion's offsets are local to the expansion. Report
        // the outer call site in the enclosing item instead.
        let (item, at) = match self.world.anon_consts.get(&owner) {
            Some(&(key, AnonSource::Expanded { call, .. })) => (key, call),
            Some(&(key, AnonSource::Written(_))) => (key, offset),
            None => (owner, offset),
        };
        self.tracked_site(item, Some(at))
    }

    fn def_site(&self, item: ItemKey) -> Result<CallerSite<'_>, SiteGap> {
        self.tracked_site(item, None)
    }

    fn facts(&self) -> &dyn LayoutFacts {
        &self.facts
    }
}

/// Unsubstituted paths and roots in the checked body's evaluation order.
/// List IDs refer to this owner's checked types.
#[derive(Clone, Copy)]
pub(crate) struct BodyConstRecipe<'n> {
    paths: &'n [(ItemKey, Option<List>)],
    roots: &'n [BodyConstRoot],
}

fn body_const_recipe<'n>(
    entry: &CheckedBodyEntry<'_>,
    owner: ItemKey,
    bump: Bump<'n>,
    scratch: Alloc<'_>,
) -> Result<BodyConstRecipe<'n>, BootstrapError<'n>> {
    let alloc = bump.alloc();
    let mut roots = Buffer::with_capacity_in(entry.checked.promoted.len(), scratch);
    let body = entry.body_view();
    for (i, expr) in body.exprs.iter().enumerate() {
        if matches!(expr, blaze_typeck::Expr::ConstBlock { .. }) {
            let block = ExprId(u32::try_from(i).map_err(|_| BootstrapError::Front(fmt_msg(
                format_args!("const block index {i} exceeds u32 in {owner:?}"), alloc,
            )))?);
            // The caller applies outer adjustments after loading the block's own value.
            roots.push(BodyConstRoot {
                item: const_block_item(owner, block), owner, root: block, skip_adjusts: Some(block),
            });
        }
    }
    for &borrow in entry.checked.promoted.iter() {
        // An explicit borrow evaluates the operand including its adjustments. For
        // indexing and implicit borrows the builder applies the outer adjustments.
        let expr = body.exprs.get(crate::index(borrow.0)).ok_or_else(|| BootstrapError::Front(fmt_msg(
            format_args!("invalid promoted expression {borrow:?} in {owner:?}"), alloc,
        )))?;
        let (root, skip_adjusts) = if let blaze_typeck::Expr::Ref { operand, .. } = expr {
            (*operand, None)
        } else if let blaze_typeck::Expr::Index { base, .. } = expr {
            (*base, Some(*base))
        } else {
            (borrow, Some(borrow))
        };
        roots.push(BodyConstRoot { item: promoted_item(owner, borrow), owner, root, skip_adjusts });
    }
    // Constants in patterns (including range endpoints) may never appear as expressions.
    let mut paths = Buffer::new_in(scratch);
    let checked = &entry.checked;
    for (&expr, &def) in checked.expr_defs.column::<0>().iter().zip(checked.expr_defs.column::<1>()) {
        if let Def::Const(item) = def {
            paths.push((item, checked.const_args_of(expr)));
        }
    }
    for (&pat, &def) in checked.pat_defs.column::<0>().iter().zip(checked.pat_defs.column::<1>()) {
        if let Def::Const(item) = def {
            paths.push((item, checked.pat_const_args_of(pat)));
        }
    }
    let checked_tys = entry.checked.types.view();
    // AIR uses the enclosing struct expression's ADT arguments for the
    // default constant, independently of the enclosing function's args.
    for (&expr, &item) in checked.default_fields.column::<0>().iter().zip(checked.default_fields.column::<2>()) {
        let ty = *checked.expr_ty.get(crate::index(expr.0)).ok_or_else(|| BootstrapError::Build(fmt_msg(
            format_args!("missing field default type at {expr:?} in {owner:?}"), alloc,
        )))?;
        let node = checked_tys.node(ty);
        let Ok(PNode::Adt(_, args)) = node else {
            return Err(BootstrapError::Build(fmt_msg(
                format_args!("field default {item:?} at {expr:?} in {owner:?} has non-ADT type {node:?}"), alloc,
            )));
        };
        paths.push((item, Some(args)));
    }
    Ok(BodyConstRecipe {
        paths: bump.alloc_slice_copy(&paths),
        roots: bump.alloc_slice_copy(&roots),
    })
}

fn cached_recipe<'n>(
    world: &mut BootstrapWorld<'_, 'n>,
    owner: ItemKey,
    scratch: Alloc<'_>,
) -> Result<BodyConstRecipe<'n>, BootstrapError<'n>> {
    let alloc = world.alloc;
    let entry = world.checked_bodies.get_mut(&owner).ok_or_else(|| BootstrapError::Front(fmt_msg(
        format_args!("missing checked body for {owner:?}"), alloc,
    )))?;
    if let Some(recipe) = entry.const_recipe {
        return Ok(recipe);
    }
    let recipe = body_const_recipe(entry, owner, world.bump, scratch)?;
    entry.const_recipe = Some(recipe);
    Ok(recipe)
}

fn ground_const_paths<'n, 's>(
    world: &BootstrapWorld<'_, '_>,
    owner: ItemKey,
    recipe: BodyConstRecipe<'_>,
    inst_args: &[PTy],
    ground: &mut PortableTys<'_>,
    alloc: Alloc<'n>,
    scratch: Alloc<'s>,
) -> Result<Buffer<'s, (ItemKey, Buffer<'s, PTy>)>, BootstrapError<'n>> {
    let entry = world.checked_bodies.get(&owner).ok_or_else(|| BootstrapError::Front(fmt_msg(
        format_args!("missing checked body for {owner:?}"), alloc,
    )))?;
    let body = entry.body_view();
    let checked_tys = entry.checked.types.view();
    let mut todo: Buffer<'s, (ItemKey, Buffer<'s, PTy>)> = Buffer::with_capacity_in(recipe.paths.len(), scratch);
    for &(c_item, raw_args) in recipe.paths.iter() {
        let raw_slice = match raw_args {
            Some(raw_list) => checked_tys.list(raw_list).map_err(|err| BootstrapError::Build(
                fmt_msg(format_args!("constant arguments of {c_item:?}: {err:?}"), alloc),
            ))?,
            None => &[],
        };
        let mut grounded_args = Buffer::with_capacity_in(raw_slice.len(), scratch);
        for &p in raw_slice {
            let facts = WorldLayoutFacts::new(world, scratch);
            let g = blaze_build::ground_own(checked_tys, p, inst_args, &body, ground, scratch, &facts).map_err(|err|
                BootstrapError::Build(fmt_msg(
                    format_args!("grounding argument {p:?} of {c_item:?}: {err:?}"), alloc,
                )))?;
            grounded_args.push(g);
        }
        todo.push((c_item, grounded_args));
    }

    Ok(todo)
}

fn const_target<'n>(
    world: &BootstrapWorld<'_, '_>,
    c_item: ItemKey,
    g_args: &[PTy],
    ground: &mut PortableTys<'_>,
    alloc: Alloc<'n>,
    scratch: Alloc<'_>,
) -> Result<(ItemKey, List), BootstrapError<'n>> {
    let args_list = ground.intern_list(g_args).map_err(|err| BootstrapError::Build(
        fmt_msg(format_args!("interning arguments of {c_item:?}: {err:?}"), alloc),
    ))?;
    // Resolve trait associated consts to their concrete impl const before evaluating.
    let (target_item, target_args) =
        if world.buckets.assoc_parents.get(&c_item)
            .map_or(false, |parent| world.buckets.traits.get(&parent.container).is_some())
        {
            let resolved = resolve_instance(world, c_item, args_list, ground, scratch)
                .map_err(|err| BootstrapError::Build(fmt_msg(
                    format_args!("resolving associated constant {c_item:?}: {err:?}"), alloc,
                )))?;
            (resolved.item, resolved.args)
        } else {
            (c_item, args_list)
        };
    Ok((target_item, target_args))
}

/// Look ahead only through cache hits. Checking a new body can publish an
/// opaque's hidden type, replay sibling signatures, or run recursive CTFE.
/// Even a failed check can leave a checked owner behind before revealing its
/// dependencies. Keep all those writes and diagnostics at the FIFO head.
/// Recipes are pure functions of immutable checked bodies. Resolve paths in
/// scratch and require every resulting ID to already belong to the prefix.
fn ready_constants<'s>(
    world: &mut BootstrapWorld<'_, '_>,
    instance: Instance,
    base: &PortableTys<'_>,
    scratch: Alloc<'s>,
) -> Option<BodyConsts<'s>> {
    let owner = instance.item;
    world.checked_bodies.get(&owner)?;
    let recipe = cached_recipe(world, owner, scratch).ok()?;
    let mut prepared = Map::new(MapOpts { hasher: FixedState, alloc: scratch, capacity: None });
    if recipe.paths.is_empty() && recipe.roots.is_empty() {
        return Some(prepared);
    }
    let before = base.view();
    let args = before.list(instance.args).ok()?;
    let mut ground = PortableTys::over(base, scratch).ok()?;
    let mut paths = ground_const_paths(world, owner, recipe, args, &mut ground, scratch, scratch).ok()?;
    for (key, args) in paths.iter_mut() {
        let item = *key;
        let grounded = core::mem::replace(args, Buffer::new_in(scratch));
        let (target, list) = const_target(world, item, &grounded, &mut ground, scratch, scratch).ok()?;
        let key = ConstStore::key_of(target, list, &ground, scratch)?;
        world.const_store.records.get(&key)?;
        if !grounded.is_empty() {
            prepared.insert((item, grounded), key);
        }
    }
    if !recipe.roots.is_empty() {
        let list = ground.intern_list(args).ok()?;
        for root in recipe.roots {
            let key = ConstStore::key_of(root.item, list, &ground, scratch)?;
            world.const_store.records.get(&key)?;
            if !args.is_empty() {
                let mut owned = Buffer::with_capacity_in(args.len(), scratch);
                owned.extend_from_slice(args);
                prepared.insert((root.item, owned), key);
            }
        }
    }
    let after = ground.view();
    if before.len() != after.len() || before.lists_len() != after.lists_len()
        || before.record_schemas_len() != after.record_schemas_len()
        || before.record_names_len() != after.record_names_len()
        || before.record_defaults_len() != after.record_defaults_len()
    {
        return None;
    }
    Some(prepared)
}

/// Pre-evaluates all constants referenced by `owner`'s checked body at ground `inst_args` so
/// `Adts::const_record` can answer without borrowing `ground_tys` during `blaze_build::build`.
fn pre_evaluate_body_consts<'n, 's>(
    world: &mut BootstrapWorld<'_, 'n>,
    owner: ItemKey,
    inst_args: &[PTy],
    ground: &mut PortableTys<'n>,
    layouts: &mut Layouts<Alloc<'n>>,
    codes: &mut Codes<Alloc<'n>>,
    pre_eval: &mut BodyConsts<'s>,
    alloc: Alloc<'n>,
    scratch: Alloc<'s>,
) -> Result<(), BootstrapError<'n>> {
    if world.checked_bodies.get(&owner).is_none() { return Ok(()); }
    let recipe = cached_recipe(world, owner, scratch)?;
    if recipe.paths.is_empty() && recipe.roots.is_empty() {
        return Ok(());
    }

    // Ground every path first, then intern and settle in order, then evaluate roots.
    let mut todo = ground_const_paths(world, owner, recipe, inst_args, ground, alloc, scratch)?;
    for (key, args) in todo.iter_mut() {
        let c_item = *key;
        let g_args = core::mem::replace(args, Buffer::new_in(scratch));
        let (target_item, target_args) = const_target(world, c_item, &g_args, ground, alloc, scratch)?;
        let rkey = world.eval_const_settled(target_item, target_args, ground, layouts, codes)?;
        if !g_args.is_empty() {
            pre_eval.insert((c_item, g_args), rkey);
        }
    }
    if !recipe.roots.is_empty() {
        let args = ground.intern_list(inst_args).map_err(|err| BootstrapError::Front(fmt_msg(
            format_args!("cannot intern body constant arguments for {owner:?}: {err:?}"), alloc,
        )))?;
        for &p in recipe.roots.iter() {
            let key = world.eval_root_settled(p.item, args, Some(p), ground, layouts, codes)?;
            if !inst_args.is_empty() {
                let mut owned = Buffer::with_capacity_in(inst_args.len(), scratch);
                owned.extend_from_slice(inst_args);
                pre_eval.insert((p.item, owned), key);
            }
        }
    }
    Ok(())
}

/// Checks if `item` is one of `Fn::call`, `FnMut::call_mut`, or `FnOnce::call_once`.
fn fn_trait_of_item(world: &BootstrapWorld<'_, '_>, item: ItemKey) -> Option<FnTrait> {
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

/// A malformed ground type can come from the signature or a nested checked type.
/// Keep their type tables separate and only quote bounded, item-relative source.
fn describe_checked_types(
    entry: &CheckedBodyEntry<'_>,
    sig: &FnSig<'_>,
    alloc: Alloc<'_>,
    message: &mut Text<'_>,
) {
    for (i, &ty) in sig.inputs.iter().take(16).enumerate() {
        append_msg(message, format_args!("\n  input {i} {ty:?} {:?}", sig.types.node(ty)));
    }
    append_msg(message, format_args!("\n  output {:?} {:?}", sig.output, sig.types.node(sig.output)));

    // Portable types are interned children first. Mark parents in a single pass.
    let types = entry.checked.types.view();
    let mut bad: Buffer<'_, bool> = Buffer::new_in(alloc);
    let mut children: Buffer<'_, PTy> = Buffer::new_in(alloc);
    for &node in types.nodes() {
        children.clear();
        let invalid = matches!(node, PNode::Error | PNode::Infer)
            || types.children_of(node, &mut children).is_err()
            || children.iter().any(|ty| !matches!(bad.get(crate::index(ty.0)), Some(&false)));
        bad.push(invalid);
    }
    let body = entry.body_view();
    for pattern in [false, true] {
        let (kind, rows, sites) = if pattern {
            ("pattern", entry.checked.pat_ty.as_slice(), body.pat_ranges)
        } else {
            ("expression", entry.checked.expr_ty.as_slice(), body.expr_ranges)
        };
        let mut shown = 0;
        for (i, &ty) in rows.iter().enumerate() {
            if matches!(bad.get(crate::index(ty.0)), Some(&false)) { continue; }
            // A struct pattern's `..` survives as an unused placeholder row.
            if pattern && matches!(body.pats.get(i), Some(blaze_typeck::Pat::Missing)) { continue; }
            append_msg(message, format_args!("\n  {kind} {i} {ty:?} {:?}", types.node(ty)));
            if let Some(site) = sites.get(i) {
                let start = crate::index(site.start);
                let end = crate::index(site.end);
                let fragment = entry.text.get(start..end).filter(|text| text.len() <= 120);
                append_msg(message, format_args!(" at {start}..{end} {fragment:?}"));
            }
            shown += 1;
            if shown == 12 { break; }
        }
    }
}

/// Layout's malformed-type error loses the type id on conversion to BuildError.
/// Report mismatches in the ground table as context, without guessing which one failed.
fn describe_adt_arities(world: &BootstrapWorld<'_, '_>, ground: PTys<'_>, message: &mut Text<'_>) {
    for &node in ground.nodes() {
        let PNode::Adt(key, args) = node else { continue };
        let Some(adt) = world.adts.get(&key) else { continue };
        if adt.generics != args.len {
            let Some(info) = world.items.get(&key) else {
                append_msg(message, format_args!("\n  missing ground ADT {key:?}"));
                continue;
            };
            append_msg(message, format_args!("\n  ground ADT `{}::{}` expected {} generic arguments, got {}",
                world.names.krate(info.krate).name, info.name.unwrap_or("<anon>"), adt.generics, args.len,
            ));
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Binding<'a> {
    Local(WorldFnId),
    Foreign(&'a str),
}

impl<'a> Binding<'a> {
    fn data_target(
        self,
        functions: &[CompiledFn<'a>],
        outside: &mut Buffer<'a, (Symbol, &'a str)>,
    ) -> Result<Target, BootstrapError<'a>> {
        Ok(match self {
            Self::Local(id) => Target {
                space: Space::Func,
                symbol: functions.get(crate::index(id.0)).ok_or_else(|| BootstrapError::Build(fmt_msg(
                    format_args!("missing local function {} for data relocation", id.0), *outside.allocator(),
                )))?.symbol,
            },
            Self::Foreign(name) => {
                let symbol = Symbol::of_name(name);
                outside.push((symbol, name));
                Target { space: Space::Outside, symbol }
            }
        })
    }
}

#[cfg(test)]
#[test]
fn foreign_data_word_uses_the_link_name_without_a_local_function() {
    let arena = blaze_own::HeapArena::new();
    let mut outside = Buffer::new_in(arena.alloc());
    let target = crate::must_ok(
        Binding::Foreign("linked_name").data_target(&[], &mut outside),
        "resolve foreign data target",
    );
    let symbol = Symbol::of_name("linked_name");
    assert_eq!(target, Target { space: Space::Outside, symbol });
    assert_eq!(outside.as_slice(), &[(symbol, "linked_name")]);
}

#[cfg(test)]
#[test]
fn reused_pointer_body_keeps_distinct_bindings_until_the_escape_scan() {
    use blaze_lir::builder::{MemAttrs, Param, Variadic};
    use blaze_lir::func::{Conv, SlotKind};
    use blaze_lir::{BlockKind, Builder, Flags, Full, Ty};

    let arena = blaze_own::HeapArena::new();
    let alloc = arena.alloc();
    let mut seen = with alloc = alloc { Reachability::new(2) };
    let mut functions = Buffer::new_in(alloc);
    let mut ground = PortableTys::new_in(alloc);
    for node in [PNode::Bool, PNode::Char] {
        let ty = crate::must_ok(ground.intern(node), "intern pointer argument");
        let args = crate::must_ok(ground.intern_list(&[ty]), "intern type arguments");
        let item = ItemKey(1);
        let key = crate::must_ok(
            instance_key(item_symbol_id(item), args, ground.view(), alloc),
            "compute instance key",
        );
        with alloc = alloc { seen.queue.push((key, Instance { item, args })); }
    }
    let mut builder = Builder::<_, Full>::new_in(64, alloc);
    let params = [Param::of(Ty::PTR)];
    let sig = builder.sig(Conv::C, Variadic::No, &params, &params);
    builder.set_signature(sig);
    let entry = builder.create_block(BlockKind::Normal);
    builder.begin(entry);
    let arg = builder.param(Ty::PTR);
    let slot = builder.slot(8, 3, SlotKind::Temp);
    let addr = builder.slot_addr(slot);
    builder.store(Flags::NONE, arg, addr, 0, MemAttrs::aligned(3));
    let result = builder.load(Ty::PTR, Flags::NONE, addr, 0, MemAttrs::aligned(3));
    builder.ret(&[result]);
    let func = crate::must_ok(builder.finish_verified(), "verify pointer template");
    assert!(pointer_template_body(func.verified()));
    let (first, _) = seen.queue[0];
    assert!(seen.finish_local(&mut functions, CompiledFn {
        symbol: Symbol(first.0.0), display_name: "id", export_c_name: None,
        func,
        traps: &[], statics: &[], thread_locals: &[], vtables: &[], foreign: &[],
    }, alloc).is_ok());
    seen.current = 1;
    assert!(seen.finish_pointer(&mut functions, 0, alloc).is_ok());
    assert!(functions[0].func.view() == functions[1].func.view());
    assert_ne!(functions[0].symbol, functions[1].symbol);
    assert!(matches!(seen.bindings[1], Binding::Local(WorldFnId(1))));
    assert_eq!(seen.ends.as_slice(), &[0, 0]);

    // Same signature, but this load reads the caller's pointee.
    let mut other = Builder::<_, Full>::new_in(64, alloc);
    let other_sig = other.sig(Conv::C, Variadic::No, &params, &params);
    other.set_signature(other_sig);
    let block = other.create_block(BlockKind::Normal);
    other.begin(block);
    let pointer = other.param(Ty::PTR);
    let loaded = other.load(Ty::PTR, Flags::NONE, pointer, 0, MemAttrs::aligned(3));
    other.ret(&[loaded]);
    assert!(!pointer_template_body(crate::must_ok(other.finish_verified(), "verify alternate body").verified()));
}

/// A short path cannot hit the per-item limit. Only materialize counts
/// for paths that can, sharing the prefix across all of its descendants.
#[derive(Clone, Copy)]
enum DiscoveryPath {
    Short { parent: usize, len: usize },
    Counted { parent: usize, root: usize },
}

#[derive(Clone, Copy)]
struct PathCount {
    row: u32,
    count: u32,
    children: [usize; 2],
}

/// Stable keys decide reachability. Interned ground lists let each
/// resolved instance reuse its structural digest after ordered publication.
struct Reachability<'s, 'a> {
    storage: Alloc<'s>,
    queue: Vec<(InstanceKey, Instance)>,
    bindings: Vec<Binding<'a>>,
    // Queue indices in LIR place order, delimited by one end per local body.
    refs: Vec<u32>,
    ends: Vec<usize>,
    by_key: Map<InstanceKey, usize, FixedState, Alloc<'s>>,
    keys: Map<Instance, InstanceKey, FixedState, Alloc<'s>>,
    paths: Vec<DiscoveryPath>,
    nodes: Vec<PathCount>,
    counts: Map<ItemKey, usize, FixedState, Alloc<'s>>,
    top: [(ItemKey, usize); 5],
    top_len: usize,
    current: usize,
    scratch: blaze_own::HeapArena,
}

impl Drop for Reachability<'_, '_> {
    fn drop(&mut self) {
        with alloc = self.storage {
            self.queue.clear_and_free();
            self.bindings.clear_and_free();
            self.refs.clear_and_free();
            self.ends.clear_and_free();
            self.paths.clear_and_free();
            self.nodes.clear_and_free();
        }
    }
}

impl<'s, 'a> Reachability<'s, 'a> {
    fn new(items: usize) -> Self using alloc: Alloc<'s> {
        let mut seen = Self {
            storage: alloc,
            queue: Vec::new(),
            bindings: Vec::new(),
            refs: Vec::new(),
            ends: Vec::new(),
            by_key: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(items) }),
            keys: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(items) }),
            paths: Vec::new(),
            nodes: Vec::new(),
            counts: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(items) }),
            top: [(ItemKey(0), 0); 5],
            top_len: 0,
            current: usize::MAX,
            scratch: blaze_own::HeapArena::new(),
        };
        seen.queue.reserve_exact(items);
        seen.bindings.reserve_exact(items);
        seen.refs.reserve_exact(items);
        seen.ends.reserve_exact(items);
        seen.paths.reserve_exact(items);
        seen
    }

    fn key(
        &mut self,
        instance: Instance,
        ground: PTys<'_>,
        alloc: Alloc<'a>,
    ) -> Result<InstanceKey, BootstrapError<'a>> {
        if let Some(&key) = self.keys.get(&instance) {
            return Ok(key);
        }
        let key = instance_key(item_symbol_id(instance.item), instance.args, ground, self.scratch.alloc())
            .map_err(|err| BootstrapError::Build(fmt_msg(
                format_args!("instance key failed for {instance:?}: {err:?}"), alloc,
            )))?;
        self.keys.insert(instance, key);
        Ok(key)
    }

    // Persistent digital search tree. Copy only the branch selected by
    // the item's bits. Distinct ItemKeys diverge within 128 steps.
    fn increment_path(&mut self, root: usize, row: u32, item: ItemKey, bits: u128) -> Option<(usize, usize)> {
        let mut node;
        let prior;
        if root == usize::MAX {
            node = PathCount { row, count: 1, children: [usize::MAX; 2] };
            prior = 0;
        } else {
            node = *self.nodes.get(root)?;
            if self.queue.get(crate::index(node.row))?.1.item == item {
                prior = crate::index(node.count);
                node.count = node.count.checked_add(1)?;
            } else {
                let branch = usize::from(bits & 1 != 0);
                let slot = node.children.get_mut(branch)?;
                let (child, count) = self.increment_path(*slot, row, item, bits >> 1)?;
                *slot = child;
                prior = count;
            }
        }
        with alloc = self.storage { self.nodes.push(node); }
        Some((self.nodes.len().checked_sub(1)?, prior))
    }

    // Each short prefix is converted at most once, even at a wide fork.
    fn path_root(&mut self, row: usize) -> Option<usize> {
        if row == usize::MAX { return Some(usize::MAX); }
        match *self.paths.get(row)? {
            DiscoveryPath::Counted { root, .. } => Some(root),
            DiscoveryPath::Short { parent, .. } => {
                let root = self.path_root(parent)?;
                let item = self.queue.get(row)?.1.item;
                let Ok(index) = u32::try_from(row) else { return None };
                let (next, _) = self.increment_path(root, index, item, item.0)?;
                *self.paths.get_mut(row)? = DiscoveryPath::Counted { parent, root: next };
                Some(next)
            }
        }
    }

    fn discover(
        &mut self,
        items: &Map<ItemKey, IndexedItem<'a>, FixedState, Alloc<'a>>,
        key: InstanceKey,
        instance: Instance,
        alloc: Alloc<'a>,
    ) -> Result<usize, BootstrapError<'a>> {
        if let Some(&row) = self.by_key.get(&key) {
            // The ground table interns argument lists. A digest hit must still
            // identify the same instance before we reuse its code and edges.
            if self.queue.get(row) != Some(&(key, instance)) {
                return Err(BootstrapError::Build(fmt_msg(
                    format_args!("conflicting instance {instance:?} for {key:?} at row {row}"), alloc,
                )));
            }
            return Ok(row);
        }
        // Rediscovery above leaves the first parent intact. Even a short
        // path needs an exact count for the row-limit diagnostic.
        let parent = self.current;
        let (path, depth) = if parent == usize::MAX {
            (DiscoveryPath::Short { parent, len: 1 }, 0)
        } else {
            let invalid = || BootstrapError::Build(fmt_msg(
                format_args!("invalid discovery path for {instance:?}"), alloc,
            ));
            match *self.paths.get(parent).ok_or_else(invalid)? {
                DiscoveryPath::Short { len, .. }
                    if len <= MAX_INSTANCE_RECURSION && self.queue.len() < MAX_REACHABLE_INSTANCES =>
                {
                    (DiscoveryPath::Short { parent, len: len + 1 }, 0)
                }
                DiscoveryPath::Short { .. } | DiscoveryPath::Counted { .. } => {
                    let root = self.path_root(parent).ok_or_else(invalid)?;
                    let row = u32::try_from(self.queue.len()).map_err(|_| invalid())?;
                    let (next, depth) = self.increment_path(root, row, instance.item, instance.item.0).ok_or_else(invalid)?;
                    (DiscoveryPath::Counted { parent, root: next }, depth)
                }
            }
        };
        let queue = &mut self.queue;
        if !can_discover_instance(queue.len(), depth) {
            let name = items.get(&instance.item).and_then(|info| info.name).unwrap_or("<anonymous>");
            return Err(BootstrapError::Build(fmt_msg(format_args!(
                "reachability limit for {name} {instance:?}: {depth}/{MAX_INSTANCE_RECURSION} same-item ancestors, {}/{MAX_REACHABLE_INSTANCES} distinct instances",
                queue.len(),
            ), alloc)));
        }

        let index = queue.len();
        self.by_key.insert(key, index);
        with alloc = self.storage {
            self.paths.push(path);
            queue.push((key, instance));
        }

        let item = instance.item;
        let count = if let Some(total) = self.counts.get_mut(&item) {
            *total += 1;
            *total
        } else {
            self.counts.insert(item, 1);
            1
        };
        // Only this item can move up. Carry displaced entries down to its old
        // rank or the first unused slot. A full table drops the last entry.
        let mut candidate = (item, count);
        for slot in self.top.iter_mut() {
            let (other, total) = *slot;
            if total == 0 {
                *slot = candidate;
                self.top_len += 1;
                break;
            }
            if other == item {
                *slot = candidate;
                break;
            }
            if candidate.1 > total || (candidate.1 == total && candidate.0.0 < other.0) {
                core::mem::swap(slot, &mut candidate);
            }
        }
        Ok(index)
    }
}

#[cfg(test)]
#[test]
fn wide_reachability_is_limited_by_row_capacity() {
    assert!(can_discover_instance(1 << 20, 0));
    assert!(can_discover_instance(crate::index(u32::MAX) - 1, MAX_INSTANCE_RECURSION));
    assert!(!can_discover_instance(crate::index(u32::MAX), 0));
    assert!(!can_discover_instance(1 << 20, MAX_INSTANCE_RECURSION + 1));
}

#[cfg(test)]
#[test]
fn recursion_limit_counts_ancestors_not_siblings() {
    let arena = blaze_own::HeapArena::new();
    let alloc = arena.alloc();
    let items = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(0) });
    let mut ground = PortableTys::new_in(alloc);
    for chain in [false, true] {
        let mut seen = with alloc = alloc { Reachability::new(items.len()) };
        for i in 0..=MAX_INSTANCE_RECURSION + 1 {
            let n = crate::must_ok(ground.usize_value(crate::len64(i)), "intern recursion depth");
            let args = crate::must_ok(ground.intern_list(&[n]), "intern recursion arguments");
            let instance = Instance { item: ItemKey(1), args };
            let key = crate::must_ok(seen.key(instance, ground.view(), alloc), "compute recursion key");
            let result = seen.discover(&items, key, instance, alloc);
            assert_eq!(result.is_err(), chain && i > MAX_INSTANCE_RECURSION);
            if result.is_ok() {
                seen.current = if chain { i } else { 0 };
                // Rediscovery never extends a path, even at the limit.
                crate::must_ok(seen.discover(&items, key, instance, alloc), "rediscover instance");
                assert_eq!(seen.queue.len(), i + 1);
            }
        }
    }
}

const REACH_PROGRESS_INTERVAL: usize = 16_384;

/// Report the final count for every nonempty walk. Periodic samples on large
/// walks include pending instances so growing families are visible early.
fn report_reachability<'a>(
    world: &BootstrapWorld<'_, '_>,
    seen: &Reachability<'_, '_>,
    processed: usize,
    persistent: &blaze_own::HeapArena,
    trace: bool,
    committed: usize,
    batches: usize,
    dispatched: usize,
    progress: &mut dyn FnMut(&str) -> Result<(), BootstrapError<'a>>,
) -> Result<(), BootstrapError<'a>> {
    let arena = blaze_own::HeapArena::new();
    let alloc = arena.alloc();
    let mut line = fmt_msg(format_args!(
        "blaze-bootstrap: {processed}/{} reachable instances, {} items, {} checked bodies, bump_used_mb={} bump_held_mb={}, top",
        seen.queue.len(), seen.counts.len(), world.checked_bodies.len(),
        persistent.used() >> 20, persistent.held() >> 20,
    ), alloc);
    for &(item, most) in seen.top.iter().take(seen.top_len) {
        let name = world.items.get(&item).and_then(|info| info.name).unwrap_or("<anonymous>");
        append_msg(&mut line, format_args!(" {name}[{:032x}]={most}", item.0));
    }
    if trace {
        append_msg(&mut line, format_args!(", worker_commits={committed}/{processed}, worker_batches={batches}, worker_slots={dispatched}"));
    }
    line.push('\n');
    progress(line.as_str())
}

/// Zero-based half-open lines. A deletion after line n is the empty interval
/// (n, n), which intersects a function only strictly inside its boundaries.
struct ChangedFile<'a> {
    starts: Buffer<'a, usize>,
    edits: Buffer<'a, (usize, usize)>,
    bodies: Buffer<'a, (usize, usize)>,
    interiors: Buffer<'a, (usize, usize)>,
}

impl<'a> ChangedFile<'a> {
    fn new(alloc: Alloc<'a>) -> Self {
        Self {
            starts: Buffer::new_in(alloc),
            edits: Buffer::new_in(alloc),
            bodies: Buffer::new_in(alloc),
            interiors: Buffer::new_in(alloc),
        }
    }

    fn index(&mut self, text: &str) {
        self.starts.push(0);
        for (i, byte) in text.bytes().enumerate() {
            if byte == b'\n' {
                self.starts.push(i + 1);
            }
        }
        // Prefix maxima allow overlapping and out-of-order hunks. A body
        // intersects iff an edit starting before its end extends past its start.
        self.edits.sort_unstable();
        let mut end = 0usize;
        for edit in self.edits.iter_mut() {
            end = end.max(edit.1);
            edit.1 = end;
        }
    }

    fn intersects(&mut self, offset: usize, len: usize) -> bool {
        let Some(first) = self.starts.partition_point(|&at| at <= offset).checked_sub(1) else { return false };
        let Some(end) = offset.checked_add(len) else { return false };
        let past = self.starts.partition_point(|&at| at < end);
        let after = self.edits.partition_point(|edit| edit.0 < past);
        if !after.checked_sub(1).and_then(|i| self.edits.get(i)).map_or(false, |edit| edit.1 > first) {
            return false;
        }
        self.bodies.push((first, past));
        if first + 1 < past {
            self.interiors.push((first + 1, past));
        }
        true
    }
}

/// Merge coverage so adjacent functions cover a multi-line hunk, while the
/// gap between them still cannot vouch for a deleted function.
fn merge_coverage(ranges: &mut Buffer<'_, (usize, usize)>) {
    ranges.sort_unstable();
    let mut used = 0usize;
    let mut i = 0;
    while let Some(&(start, end)) = ranges.get(i) {
        i += 1;
        if let Some(prev) = used.checked_sub(1).and_then(|index| ranges.get_mut(index)) {
            if prev.1 >= start {
                prev.1 = prev.1.max(end);
                continue;
            }
        }
        if let Some(slot) = ranges.get_mut(used) {
            *slot = (start, end);
            used += 1;
        }
    }
    ranges.truncate(used);
}

fn changed_keys<'a>(
    world: &BootstrapWorld<'_, 'a>,
    selectors: &[CheckItem<'_>],
    keys: &mut Buffer<'a, ItemKey>,
    progress: &mut dyn FnMut(&str) -> Result<(), BootstrapError<'a>>,
) -> Result<usize, BootstrapError<'a>> {
    let alloc = world.alloc;
    let mut paths: Map<&str, usize, FixedState, Alloc<'a>> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(selectors.len()) });
    let mut files: Buffer<'a, ChangedFile<'a>> = Buffer::new_in(alloc);
    let missing_file = |path: &str| BootstrapError::Cli(fmt_msg(
        format_args!("unindexed manifest path {path}"), alloc,
    ));
    for selector in selectors {
        let CheckItem::Span { path, start, count } = selector else {
            return Err(BootstrapError::Cli(fmt_msg(format_args!("cannot mix --check-item and --check-changes"), alloc)));
        };
        let path = path.as_str();
        let index = match paths.get(path) {
            Some(&index) => index,
            None => {
                let index = files.len();
                paths.insert(path, index);
                files.push(ChangedFile::new(alloc));
                index
            }
        };
        if *count != 0 && *start == 0 {
            return Err(BootstrapError::Cli(fmt_msg(format_args!("zero first line for {path}"), alloc)));
        }
        let first = if *count == 0 { crate::index(*start) } else { crate::index(*start) - 1 };
        let file = files.get_mut(index).ok_or_else(|| missing_file(path))?;
        file.edits.push((first, first + crate::index(*count)));
    }
    let mut active: Buffer<'a, bool> = Buffer::new_in(alloc);
    for krate in world.names.crates() {
        let mut changed = false;
        for source in krate.files.iter() {
            let Some(path) = source.path.strip_prefix("/workspace/") else { continue };
            let Some(&index) = paths.get(path) else { continue };
            changed = true;
            let file = files.get_mut(index).ok_or_else(|| missing_file(path))?;
            if file.starts.is_empty() {
                file.index(source.text);
            }
        }
        active.push(changed);
    }
    for (&key, info) in world.items.iter() {
        let changed = *active.get(info.krate).ok_or_else(|| BootstrapError::Front(fmt_msg(
            format_args!("unknown crate {} for {key:?}", info.krate), alloc,
        )))?;
        if !changed || !world.is_checkable_function(key) {
            continue;
        }
        // Expansion anchors name an invocation, not the generated body's text.
        let Ok((file, offset, false)) = source_anchor(world.names, &world.locations, &world.items, key) else {
            continue;
        };
        let Some(path) = file.path.strip_prefix("/workspace/") else { continue };
        let Some(&index) = paths.get(path) else { continue };
        if files.get_mut(index).ok_or_else(|| missing_file(path))?.intersects(crate::index(offset), info.text.len()) {
            keys.push(key);
        }
    }
    // Each key is visited once, regardless of the number of intersecting hunks.
    keys.sort_unstable();
    for file in files.iter_mut() {
        merge_coverage(&mut file.bodies);
        merge_coverage(&mut file.interiors);
    }
    let mut gaps = 0usize;
    for selector in selectors {
        let CheckItem::Span { path, start, count } = selector else { continue };
        let path = path.as_str();
        let file = paths.get(path).and_then(|&index| files.get(index)).ok_or_else(|| missing_file(path))?;
        let (ranges, first, end) = if *count == 0 {
            (file.interiors.as_slice(), crate::index(*start), crate::index(*start) + 1)
        } else {
            let first = crate::index(*start) - 1;
            (file.bodies.as_slice(), first, first + crate::index(*count))
        };
        let mut cursor = first;
        let mut i = ranges.partition_point(|range| range.1 <= cursor);
        while cursor < end {
            let range = ranges.get(i);
            let next = range.map_or(end, |r| end.min(r.0));
            if cursor < next {
                let line = if *count == 0 {
                    fmt_msg(format_args!("blaze-bootstrap: uncovered {path}: deletion after line {start}\n"), alloc)
                } else {
                    fmt_msg(format_args!("blaze-bootstrap: uncovered {path}: lines {}..={next}\n", cursor + 1), alloc)
                };
                progress(line.as_str())?;
                gaps = gaps.checked_add(1).ok_or_else(|| BootstrapError::Cli(fmt_msg(
                    format_args!("too many uncovered ranges in {path}"), alloc,
                )))?;
            }
            if next == end { break; }
            let Some(range) = range else { break };
            cursor = range.1;
            i += 1;
        }
    }
    Ok(gaps)
}

#[cfg(test)]
#[test]
fn changed_lines_keep_deletions_inside_a_single_body() {
    let arena = blaze_own::HeapArena::new();
    let mut file = ChangedFile::new(arena.alloc());
    file.edits.push((2, 2));
    file.edits.push((0, 0));
    file.index("a\nb\nc\nd\n");
    assert!(!file.intersects(0, 3));
    assert!(!file.intersects(4, 3));
    assert!(file.intersects(2, 3));
    let mut file = ChangedFile::new(arena.alloc());
    file.edits.push((2, 3));
    file.edits.push((0, 4));
    file.index("a\nb\nc\nd\n");
    assert!(file.intersects(6, 1));
    assert!(file.intersects(0, 5));
    merge_coverage(&mut file.bodies);
    merge_coverage(&mut file.interiors);
    assert_eq!(file.bodies.as_slice(), &[(0, 4)]);
    assert_eq!(file.interiors.as_slice(), &[(1, 3)]);
}

/// Names are conveniences for probes. A key selects exactly one entry, even for
/// associated functions with the same name in different impls.
fn check_item_key<'a>(
    world: &BootstrapWorld<'_, 'a>,
    selector: &CheckItem<'_>,
) -> Result<ItemKey, BootstrapError<'a>> {
    let alloc = world.alloc;
    let key = match selector {
        CheckItem::Key(key) => *key,
        CheckItem::Span { .. } => return Err(BootstrapError::Cli(fmt_msg(
            format_args!("cannot mix --check-item and --check-changes"), alloc,
        ))),
        CheckItem::Named { krate, name } => {
            let (krate, name) = (krate.as_str(), name.as_str());
            let mut matches = Buffer::new_in(alloc);
            for (&key, info) in world.items.iter() {
                if info.name == Some(name) && world.is_checkable_function(key)
                    && world.names.krate(info.krate).name == krate
                {
                    matches.push(key);
                }
            }
            if matches.len() > 1 {
                matches.sort_unstable();
                let mut message = fmt_msg(format_args!("--check-item: ambiguous function `{krate}::{name}`"), alloc);
                for &key in matches.iter() {
                    append_msg(&mut message, format_args!("\n  --check-item {:032x}", key.0));
                }
                return Err(BootstrapError::Cli(message));
            }
            matches.pop().ok_or_else(|| BootstrapError::Cli(fmt_msg(
                format_args!("--check-item: no function `{krate}::{name}` with a body in this build"), alloc,
            )))?
        }
    };
    let Some(info) = world.items.get(&key) else {
        return Err(BootstrapError::Cli(fmt_msg(
            format_args!("--check-item: unknown key {:032x}", key.0), alloc,
        )));
    };
    let free_const = matches!(info.detail, ItemDetail::Const { .. })
        && to_tc_key(info.scope_key) == key
        && info.name.is_some() && info.name != Some("_")
        && world.buckets.assoc_parents.get(&key).is_none()
        && world.anon_consts.get(&key).is_none();
    if !free_const && !world.is_checkable_function(key) {
        return Err(BootstrapError::Cli(fmt_msg(
            format_args!("--check-item: {:032x} is not a function with a body or a named free constant", key.0), alloc,
        )));
    }
    Ok(key)
}

// The C99 host does not run element destructors for every vector. A slot
// arena owns both the verified function and its overlay until ordered commit.
// Drain explicitly on every exit, including a diagnostic mid-batch.
struct BodyArenas<'a> {
    slots: Buffer<'a, blaze_own::HeapArena>,
}

impl Drop for BodyArenas<'_> {
    fn drop(&mut self) {
        while let Some(arena) = self.slots.pop() {
            drop(arena);
        }
    }
}

// A candidate is a batch boundary. Otherwise a worker could already have
// lowered the next specialization before the first one commits its LIR.
fn pointer_candidate(
    world: &BootstrapWorld<'_, '_>,
    instance: Instance,
    candidates: &mut Map<ItemKey, Option<bool>, FixedState, Alloc<'_>>,
) -> Option<bool> {
    if instance.args.len != 1 {
        return None;
    }
    let info = world.items.get(&instance.item)?;
    if info.container.is_some() || info.written_by.is_some() || info.local_location.is_some() {
        return None;
    }
    *candidates.entry(instance.item).or_insert_with(|| {
        crate::lower::pointer_identity(info.text, world.names.edition(info.krate))
    })
}

fn pointer_template_eligible<'s>(
    world: &BootstrapWorld<'_, '_>,
    item: ItemKey,
    nonnull: bool,
    pointee: PTy,
    ground: &mut PortableTys<'_>,
    layouts: &mut Layouts<Alloc<'_>>,
    starts: &mut Map<(ContentId, blaze_surface::Edition), Map<u32, (), FixedState, Alloc<'s>>, FixedState, Alloc<'s>>,
    work: Alloc<'s>,
    scratch: Alloc<'_>,
) -> Option<()> {
    use blaze_build::shape_mono::{Layout, Metadata};
    let sig = world.fn_sigs.get(&item)?;
    if sig.header.abi != blaze_typeck::Abi::Rust || sig.is_intrinsic || sig.is_track_caller
        || sig.parent_count != 0 || sig.own_count != 1 || sig.declared_count != 1
        || sig.self_param || !sig.legacy_const_generics.is_empty() || !sig.using_params.is_empty()
        || sig.inputs.len() != 1 || sig.inputs.first() != Some(&sig.output)
    {
        return None;
    }
    let signature = world.tys.view();
    let input = signature.node(sig.output).ok()?;
    let param = if nonnull {
        let PNode::Ref(Mutbl::Not, ty) = input else { return None };
        ty
    } else {
        let PNode::Ptr(Mutbl::Not, ty) = input else { return None };
        ty
    };
    if !matches!(signature.node(param), Ok(PNode::Param(0))) {
        return None;
    }
    let (file, start, fixed) = source_anchor(world.names, &world.locations, &world.items, item).ok()?;
    let info = world.items.get(&item)?;
    let text = info.text;
    let at = crate::index(start);
    let end = at.checked_add(text.len())?;
    if fixed || file.text.get(at..end)? != text {
        return None;
    }
    let edition = world.names.edition(info.krate);
    let offsets = starts.entry((file.id, edition))
        .or_insert_with(|| crate::lower::free_function_starts(file.text, edition, work));
    offsets.get(&start)?;
    let pointer = if nonnull { PNode::Ref(Mutbl::Not, pointee) } else { PNode::Ptr(Mutbl::Not, pointee) };
    let ty = ground.intern(pointer).ok()?;
    let facts = WorldLayoutFacts::new(world, scratch);
    let mut cx = blaze_build::layout::LayoutCx { ground, facts: &facts, scratch };
    let id = layouts.of(ty, &mut cx).ok()?;
    let shape = Layout::from_ground(layouts.get(id), ground.view())?;
    let Layout::Pointer { nonnull: actual, metadata: Metadata::Thin } = shape else { return None };
    if actual != nonnull {
        return None;
    }
    Some(())
}

// The source proof identifies the returned binding. Check the first lowering
// independently before copying it, since codegen will only see the copy.
fn pointer_template_body(body: blaze_lir::Verified<'_>) -> bool {
    use blaze_lir::func::{Conv, Ext, ParamKind, SigId, SlotKind};
    use blaze_lir::{Op, Ty};

    let view = body.view();
    if view.head.ptr_bits != 64 || view.head.attrs & FnAttrs::NAKED != 0
        || view.len() > 64 || !view.param_facts.is_empty() || !view.refs.is_empty()
        || !view.datas.is_empty() || !view.data_bytes.is_empty() || !view.data_relocs.is_empty()
        || !view.data_positions.is_empty() || !view.intrinsics.is_empty() || !view.names.is_empty()
        || !view.asms.is_empty() || !view.asm_operands.is_empty() || !view.asm_pieces.is_empty()
        || !view.asm_text.is_empty()
    {
        return false;
    }
    let signature = view.sig(SigId(view.head.sig));
    if !matches!(Conv::from_byte(signature.conv), Some(Conv::C)) || signature.bits != 0
        || signature.params.len() != 1 || signature.rets.len() != 1
    {
        return false;
    }
    let Some(&arg) = signature.params.first() else { return false };
    if arg.ty != Ty::PTR.0 || !matches!(ParamKind::from_byte(arg.kind), Some(ParamKind::Value))
        || !matches!(Ext::from_byte(arg.ext), Some(Ext::None)) || signature.rets.first() != Some(&arg)
    {
        return false;
    }
    let mut returned = false;
    for at in 0..view.len() {
        let op = view.op(at);
        if op == Op::Return {
            returned = true;
        } else if op == Op::Load || op == Op::Store {
            // A spill may read or write the pointer itself, never its pointee.
            let mut operands = view.operands(at);
            if op == Op::Store {
                if view.ty(operands.value()) != Ty::PTR {
                    return false;
                }
            } else if view.tys.get(at) != Some(&Ty::PTR.0) {
                return false;
            }
            if let Some(attrs) = view.mem_attrs(at) {
                if attrs.pointee_align != 0 || attrs.range != 0 {
                    return false;
                }
            }
            let address = operands.value();
            if view.op(address.index()) != Op::SlotAddr || operands.offset() != 0 {
                return false;
            }
        } else if op == Op::SlotAddr {
            let Some(slot) = view.slots.get(view.operands(at).slot().index()) else { return false };
            if matches!(SlotKind::from_byte(slot.kind), Some(SlotKind::WorkgroupShared)) || slot.size != 8 {
                return false;
            }
        } else if op != Op::Param && op != Op::Jump {
            return false;
        }
    }
    returned
}

/// Compiles every function instance and static reachable from `bin_krate`'s `main` through
/// ZIR -> typeck (`blaze-solve`) -> consteval (`blaze-consteval`) -> AIR -> verified LIR
/// (`blaze-build`). A successful body-only probe returns `None` before the instance walk.
pub fn compile_reachable<'a>(
    names: &'a Names<'a>,
    crates: &'a UnitCrates<'a>,
    sources: &dyn SourceTexts<'a>,
    extra_envs: &ExtraCrateEnvs<'a>,
    bin_krate: usize,
    persistent: &'a blaze_own::HeapArena,
    check_items: Option<&[CheckItem<'_>]>,
    heap: &'a blaze_own::Heap,
    runner: &impl BodyRunner,
    trace: bool,
    progress: &mut dyn FnMut(&str) -> Result<(), BootstrapError<'a>>,
) -> Result<Option<CompiledProgram<'a>>, BootstrapError<'a>> {
    let traversal = blaze_own::HeapArena::new();
    let work = traversal.alloc();
    let Some(mut state) = prepare_lowering(names, crates, sources, extra_envs, bin_krate, persistent, heap, check_items,
        work, false, progress)? else { return Ok(None) };
    walk(&mut state, crates, persistent, heap, runner, trace, progress, None, work)?;
    let Lowering { world, seen, mut functions, statics, entry, seen_statics, tables, .. } = state;
    let alloc = world.alloc;
    let mut outlines = Outlines {
        items: Map::new(MapOpts { hasher: FixedState, alloc: work, capacity: Some(world.checked_bodies.len()) }),
        texts: Map::new(MapOpts { hasher: FixedState, alloc: work, capacity: Some(256) }),
        files: Buffer::new_in(alloc),
    };
    let world = seen.compile_world(&world, &mut functions, &mut outlines, work)?;
    let emit = EmitData {
        entry, functions, statics,
        files: outlines.files,
        static_symbols: seen_statics.names,
        vtable_symbols: tables.symbols,
    };
    Ok(Some(CompiledProgram { world, emit }))
}

/// A single verified function. Place directories keep the exact order of its
/// LIR. Data includes the transitive static, TLS and table definitions newly
/// reached by this request. Function addresses in that data remain lazy.
pub struct LazyBody<'a> {
    pub function: CompiledFn<'a>,
    pub functions: Buffer<'a, Named<'a>>,
    pub static_names: Buffer<'a, Named<'a>>,
    pub tls_names: Buffer<'a, Named<'a>>,
    pub vtable_names: Buffer<'a, Symbol>,
    pub items: Buffer<'a, (Symbol, ItemKey)>,
    pub statics: Buffer<'a, CompiledStatic<'a>>,
    pub positions: Map<(u128, u32), Result<(u32, u32), SiteGap>, FixedState, Alloc<'a>>,
}

impl LazyBody<'_> {
    pub fn source_position(&self, item: u128, site: u32) -> Result<(u32, u32), SiteGap> {
        self.positions.get(&(item, site)).copied().unwrap_or(Err(SiteGap::NoRow { item: ItemKey(item) }))
    }
}

/// Call only for the entry or an internal symbol discovered by an earlier
/// request. The loader owns the compiled-address cache and serializes calls.
/// A returned body is an immutable snapshot. Later calls may grow the world
/// while emission reads it. Only read its slices and look up positions outside
/// the resolver lock. Its allocator belongs to the front, so drop it locked.
pub trait LazyFront<'a> {
    fn lower_one(&mut self, symbol: Symbol) -> Result<LazyBody<'a>, BootstrapError<'a>>;
}

#[derive(Clone, Copy)]
enum MainStatus {
    I32,
    Report(ItemKey),
}

struct Lowering<'s, 'a> {
    world: BootstrapWorld<'s, 'a>,
    scratch_arena: blaze_own::HeapArena,
    ground_tys: PortableTys<'a>,
    layouts: Layouts<Alloc<'a>>,
    codes: Codes<Alloc<'a>>,
    entry_instance: Instance,
    status: Option<MainStatus>,
    entry: Entry,
    entry_roots: usize,
    seen: Reachability<'s, 'a>,
    seen_statics: ReachedStatics<'s, 'a>,
    tables: Tables<'s, 'a>,
    functions: Buffer<'a, CompiledFn<'a>>,
    statics: Buffer<'a, CompiledStatic<'a>>,
}

struct OnDemand<'s, 'a, R> {
    state: Lowering<'s, 'a>,
    crates: &'a UnitCrates<'a>,
    persistent: &'a blaze_own::HeapArena,
    heap: &'a blaze_own::Heap,
    runner: &'s R,
    files: Map<blaze_ids::ContentId, crate::codegen::IndexedSource<'s>, FixedState, Alloc<'s>>,
    temporary: blaze_own::HeapArena,
}

/// Keep traversal storage scoped to the guest. Resolve declarations and
/// constants here and defer LIR lowering until the guest requests a symbol.
pub fn with_lazy_front<'a, T>(
    names: &'a Names<'a>,
    crates: &'a UnitCrates<'a>,
    sources: &dyn SourceTexts<'a>,
    extra_envs: &ExtraCrateEnvs<'a>,
    bin_krate: usize,
    persistent: &'a blaze_own::HeapArena,
    heap: &'a blaze_own::Heap,
    runner: &impl BodyRunner,
    run: impl FnOnce(Symbol, EntryKind, &mut dyn LazyFront<'a>) -> Result<T, BootstrapError<'a>>,
) -> Result<T, BootstrapError<'a>> {
    let traversal = blaze_own::HeapArena::new();
    let work = traversal.alloc();
    let state = prepare_lowering(names, crates, sources, extra_envs, bin_krate, persistent, heap, None, work, true,
        &mut |_| Ok(()))?.ok_or_else(|| BootstrapError::Front(fmt_msg(
            format_args!("missing JIT entry point"), persistent.alloc(),
        )))?;
    let (main, kind) = match state.entry {
        Entry::RustMain { main } => (main, EntryKind::RustMain),
        Entry::CMain { main } => (main, EntryKind::CMain),
        Entry::LangStart { .. } | Entry::Hosted { .. } => return Err(BootstrapError::Front(fmt_msg(
            format_args!("lazy lowering requires a direct entry"), persistent.alloc(),
        ))),
    };
    let mut front = OnDemand {
        state, crates, persistent, heap, runner,
        files: Map::new(MapOpts { hasher: FixedState, alloc: work, capacity: None }),
        temporary: blaze_own::HeapArena::new(),
    };
    run(main, kind, &mut front)
}

impl<'s, 'a, R: BodyRunner> LazyFront<'a> for OnDemand<'s, 'a, R> {
    fn lower_one(&mut self, symbol: Symbol) -> Result<LazyBody<'a>, BootstrapError<'a>> {
        let state = &mut self.state;
        let alloc = state.world.alloc;
        let key = InstanceKey(blaze_ids::ContentId(symbol.0));
        let row = state.seen.by_key.get(&key).copied().ok_or_else(|| BootstrapError::Front(fmt_msg(
            format_args!("unregistered JIT function {symbol:?}"), alloc,
        )))?;
        // The permanent queue indexes monomorphizations. Only the requested
        // row's edges and the data it discovered need transient directories.
        state.seen.refs.clear();
        state.seen.ends.clear();
        state.seen.bindings.clear();
        state.seen_statics.definitions.clear();
        state.tables.fn_words.clear();
        self.temporary.reset();
        walk(state, self.crates, self.persistent, self.heap, self.runner, false,
            &mut |_| Ok(()), Some(row), self.temporary.alloc())?;
        let function = state.functions.pop().ok_or_else(|| BootstrapError::Front(fmt_msg(
            format_args!("JIT function {symbol:?} has no local body"), alloc,
        )))?;
        let capacity = state.seen.refs.len().checked_add(function.statics.len())
            .and_then(|n| n.checked_add(function.thread_locals.len()))
            .and_then(|n| n.checked_add(function.vtables.len()))
            .ok_or_else(|| BootstrapError::Build(fmt_msg(format_args!("JIT directory overflow"), alloc)))?;
        let mut items = Buffer::with_capacity_in(capacity, alloc);
        let mut functions = Buffer::with_capacity_in(state.seen.refs.len(), alloc);
        for &callee in state.seen.refs.iter() {
            let index = crate::index(callee);
            let (name, item) = state.seen.lazy_name(&state.world, index)?;
            if let Named::Symbol(symbol) = name {
                items.push((symbol, item));
            }
            functions.push(name);
        }
        let mut static_names = Buffer::with_capacity_in(function.statics.len(), alloc);
        let mut tls_names = Buffer::with_capacity_in(function.thread_locals.len(), alloc);
        for (keys, directory) in [(function.statics, &mut static_names), (function.thread_locals, &mut tls_names)] {
            for &item in keys {
                let name = *state.seen_statics.names.get(&item).ok_or_else(|| BootstrapError::Build(fmt_msg(
                    format_args!("missing JIT static {item:?}"), alloc,
                )))?;
                if let Named::Symbol(symbol) = name {
                    let owner = state.world.exports.get(&symbol).copied().unwrap_or(item);
                    items.push((symbol, owner));
                }
                directory.push(name);
            }
        }
        let mut vtable_names = Buffer::with_capacity_in(function.vtables.len(), alloc);
        for table in function.vtables {
            let symbol = *state.tables.symbols.get(table).ok_or_else(|| BootstrapError::Build(fmt_msg(
                format_args!("missing JIT vtable {table:?}"), alloc,
            )))?;
            items.push((symbol, table.principal));
            vtable_names.push(symbol);
        }
        let mut positions = Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
        let world = &state.world;
        let storage = state.seen.storage;
        let files = &mut self.files;
        // Consecutive sites usually share an owner. Walk its expansion chain
        // once, even when the anchor is missing. Keep bounds checks per site.
        let mut last_anchor: Option<(ItemKey, Result<(&'a blaze_scope::resolve::SourceFile<'a>, u32, usize), SiteGap>)> = None;
        let mut record = |key: u128, site: u32| {
            positions.entry((key, site)).or_insert_with(|| {
                let item = ItemKey(key);
                let (file, start, length) = match last_anchor {
                    Some((owner, anchor)) if owner == item => anchor,
                    Some(_) | None => {
                        let anchor = source_anchor(world.names, &world.locations, &world.items, item)
                            .and_then(|(file, start, fixed)| {
                                let length = if fixed { 0 } else {
                                    world.items.get(&item).ok_or(SiteGap::NoRow { item })?.text.len()
                                };
                                Ok((file, start, length))
                            });
                        last_anchor = Some((item, anchor));
                        anchor
                    }
                }?;
                let past = SiteGap::Placement { item, gap: blaze_build::PositionGap::PastText };
                if crate::index(site) > length {
                    return Err(past);
                }
                let source = files.entry(file.id)
                    .or_insert_with(|| crate::codegen::IndexedSource::new(file.text, storage));
                source.position(crate::index(start.checked_add(site).ok_or(past)?)).ok_or(past)
            });
        };
        for pos in function.func.view().data_positions {
            record(pos.item_key(), pos.site);
        }
        for trap in function.traps {
            if let Some((item, site)) = trap.site {
                record(item, site);
            }
        }
        Ok(LazyBody {
            function, functions, static_names, tls_names, vtable_names, items, positions,
            statics: core::mem::replace(&mut state.statics, Buffer::new_in(alloc)),
        })
    }
}

impl<'a> Reachability<'_, 'a> {
    // Forward references use the stable instance key. Only a foreign
    // declaration needs its link name before a body is requested.
    fn lazy_name(&self, world: &BootstrapWorld<'_, 'a>, row: usize) -> Result<(Named<'a>, ItemKey), BootstrapError<'a>> {
        let &(key, instance) = self.queue.get(row).ok_or_else(|| BootstrapError::Build(fmt_msg(
            format_args!("missing JIT function row {row}"), world.alloc,
        )))?;
        let local = (Named::Symbol(Symbol(key.0.0)), instance.item);
        let Some(info) = world.items.get(&instance.item) else { return Ok(local) };
        if info.foreign_abi.is_none() {
            return Ok(local);
        }
        let missing = || BootstrapError::Front(fmt_msg(
            format_args!("missing foreign signature or name for {instance:?}"), world.alloc,
        ));
        let sig = world.fn_sigs.get(&instance.item).ok_or_else(missing)?;
        if sig.has_body {
            return Ok(local);
        }
        let name = match &sig.symbol {
            Ok(explicit) => explicit.ok_or_else(missing)?.raw,
            Err(why) => return Err(BootstrapError::Front(Text::from_str_in(why.as_str(), world.alloc))),
        };
        if sig.header.abi == blaze_typeck::Abi::LlvmIntrinsic || BuildAbi::from_typeck(sig.header.abi).is_none() {
            return Err(BootstrapError::Build(fmt_msg(
                format_args!("unsupported JIT import ABI {:?} for {name}", sig.header.abi.name()), world.alloc,
            )));
        }
        Ok((Named::C(world.foreign_name(instance.item, name)?), instance.item))
    }
}

fn prepare_lowering<'s, 'a>(
    names: &'a Names<'a>,
    crates: &'a UnitCrates<'a>,
    sources: &'s dyn SourceTexts<'a>,
    extra_envs: &'s ExtraCrateEnvs<'a>,
    bin_krate: usize,
    persistent: &'a blaze_own::HeapArena,
    heap: &'a blaze_own::Heap,
    check_items: Option<&[CheckItem<'_>]>,
    work: Alloc<'s>,
    lazy: bool,
    progress: &mut dyn FnMut(&str) -> Result<(), BootstrapError<'a>>,
) -> Result<Option<Lowering<'s, 'a>>, BootstrapError<'a>> {
    let bump = persistent.bump();
    let alloc = heap.alloc();
    let mut world = BootstrapWorld::build(names, crates, bin_krate, sources, extra_envs, bump, alloc)?;
    let main_item = world.find_main(bin_krate)?;

    let mut ground_tys = PortableTys::new_in(bump.alloc());
    let mut layouts = Layouts::new_in(bump.alloc());
    let mut codes = Codes::new_in(bump.alloc());

    // Type declarations are consumed directly by layout and trait lookup.
    // Value signatures settle lazily on Question::FnSig or body entry.
    let mut pending = Buffer::new_in(alloc);
    for &key in world.pending_signatures.get_mut().keys() {
        let info = world.items.get(&key).ok_or_else(|| BootstrapError::Front(fmt_msg(
            format_args!("missing pending declaration {key:?}"), alloc,
        )))?;
        if !matches!(info.detail,
            ItemDetail::Fn { .. } | ItemDetail::Const { .. } | ItemDetail::Static { .. })
        {
            pending.push(key);
        }
    }
    pending.sort_unstable();
    for &key in pending.iter() {
        world.settle_signature(key, &mut ground_tys, &mut layouts, &mut codes)?;
    }
    drop(pending);

    // Pre-evaluate any explicit enum discriminants that were not simple integer literals.
    let mut pending_discrs = Buffer::new_in(alloc);
    for &(adt, vi) in world.const_store.explicit_discr_items.keys() {
        if world.const_store.discriminants.get(&(adt, vi)).is_none() {
            pending_discrs.push((adt, vi));
        }
    }
    // Evaluation interns types and constants. Keep that order independent
    // of the discriminant table's capacity and insertion history.
    pending_discrs.sort_unstable();
    for &(adt, vi) in pending_discrs.iter() {
        world.eval_enum_discriminant(adt, vi, &mut ground_tys, &mut layouts, &mut codes)?;
    }
    drop(pending_discrs);

    if let Some(selectors) = check_items {
        // Checking a body registers local items. Resolve all names against the initial index.
        let mut keys: Buffer<'a, ItemKey> = Buffer::with_capacity_in(selectors.len(), alloc);
        let gaps = if matches!(selectors.first(), Some(CheckItem::Span { .. })) {
            changed_keys(&world, selectors, &mut keys, progress)?
        } else {
            for selector in selectors {
                keys.push(check_item_key(&world, selector)?);
            }
            0
        };
        let matched = keys.len();
        for &key in keys.iter() {
            if matches!(world.indexed_item(key)?.detail, ItemDetail::Const { .. }) {
                world.eval_const_settled(key, List::EMPTY, &mut ground_tys, &mut layouts, &mut codes)?;
                let info = world.indexed_item(key)?;
                let line = fmt_msg(format_args!(
                    "blaze-bootstrap: evaluated const {}::{} [{:032x}] (no executable)\n",
                    names.krate(info.krate).name, info.name.ok_or_else(|| BootstrapError::Front(fmt_msg(
                        format_args!("missing name for constant {key:?}"), alloc,
                    )))?, key.0,
                ), alloc);
                progress(line.as_str())?;
                continue;
            }
            world.ensure_body_checked(key, &mut ground_tys, &mut layouts, &mut codes)?;
            let info = world.indexed_item(key)?;
            let line = fmt_msg(format_args!(
                "blaze-bootstrap: type-checked {}::{} [{:032x}] (body only, no executable)\n",
                names.krate(info.krate).name, info.name.unwrap_or("<anonymous>"), key.0,
            ), alloc);
            progress(line.as_str())?;
        }
        if gaps != 0 {
            return Err(BootstrapError::Cli(fmt_msg(format_args!(
                "--check-changes incomplete: {matched} function bodies checked, {gaps} uncovered ranges",
            ), alloc)));
        }
        return Ok(None);
    }

    let export_roots = world.index_block_exports(&mut ground_tys, &mut layouts, &mut codes, work)?;
    world.buckets.freeze_object_shapes(world.tys.view());
    let empty_args = ground_tys.intern_list(&[]).map_err(|e| {
        BootstrapError::Build(fmt_msg(format_args!("intern empty args: {e:?}"), alloc))
    })?;
    let entry_instance = Instance { item: main_item, args: empty_args };
    use blaze_typeck::Abi;
    let missing_main = || BootstrapError::Front(fmt_msg(format_args!("missing main signature"), alloc));
    let abi = world.fn_sigs.get(&main_item).ok_or_else(missing_main)?.header.abi;
    let c_main = matches!(abi, Abi::C | Abi::CUnwind | Abi::System | Abi::SystemUnwind);
    let windows = !lazy && names.krate(bin_krate).cfg.atoms().binary_search(&("target_os", Some("windows"))).is_ok();
    let output = if windows || !c_main {
        world.settle_signature(main_item, &mut ground_tys, &mut layouts, &mut codes)?;
        let sig = world.fn_sigs.get(&main_item).ok_or_else(missing_main)?;
        if !c_main && (!sig.inputs.is_empty() || sig.own_count != 0 || !sig.using_params.is_empty()
            || sig.is_track_caller || sig.sig_meta().c_variadic.is_some())
        {
            return Err(BootstrapError::Front(fmt_msg(format_args!("expected a monomorphic main() without parameters"), alloc)));
        }
        // Checking the defining body publishes the hidden type of `impl Termination`.
        // Ground projections exactly as the report shim and ordinary calls do.
        world.ensure_body_checked(main_item, &mut ground_tys, &mut layouts, &mut codes)?;
        let output_ty = loop {
            let facts = WorldLayoutFacts::new(&world, work);
            let result = blaze_build::instance::ground(
                world.tys.view(), world.fn_sigs.get(&main_item).ok_or_else(missing_main)?.output, &[], &mut ground_tys, work, &facts,
            );
            if let Some(owner) = world.unchecked_owner(&result) {
                world.ensure_body_checked(owner, &mut ground_tys, &mut layouts, &mut codes)?;
                continue;
            }
            break result.map_err(|err| BootstrapError::Build(fmt_msg(
                format_args!("grounding main return type: {err:?}"), alloc,
            )))?;
        };
        Some(output_ty)
    } else {
        None
    };
    // Keep the user function callable with its original ABI. Only the process
    // entry gets the C signature, shared by the image writer and lazy loader.
    // On Windows, lang_start handles Termination and initializes std instead.
    let status = if let Some(output_ty) = output.filter(|_| !windows) {
        let output = ground_tys.view().node(output_ty).map_err(|err| {
            BootstrapError::Front(fmt_msg(format_args!("main return type: {err:?}"), alloc))
        })?;
        if matches!(output, PNode::Never) || matches!(output, PNode::Tuple(fields) if fields == List::EMPTY) {
            None
        } else if matches!(output, PNode::Int(blaze_typeck::IntTy::I32)) {
            Some(MainStatus::I32)
        } else {
            let report = world.langs_by_name.get("termination")
                .and_then(|tr| world.buckets.assoc_items.get(&(*tr, Name::of("report"))))
                .map(|method| method.item).ok_or_else(|| BootstrapError::Front(fmt_msg(
                    format_args!("main returning {output:?} requires Termination::report"), alloc,
                )))?;
            world.settle_signature(report, &mut ground_tys, &mut layouts, &mut codes)?;
            Some(MainStatus::Report(report))
        }
    } else {
        None
    };
    // Reserve from callable declarations, excluding module and type rows.
    // Stay on the vector's doubling sequence to avoid a larger final allocation.
    let instance_capacity = if lazy {
        1
    } else {
        world.fn_sigs.len().checked_next_power_of_two().ok_or_else(|| BootstrapError::Build(
            fmt_msg(format_args!("instance capacity overflow"), alloc),
        ))?
    };
    let mut seen = with alloc = work { Reachability::new(instance_capacity) };
    let entry = if windows {
        world.windows_entry(main_item, output.ok_or_else(missing_main)?, &mut ground_tys, &mut seen, alloc)?
    } else {
        let root = match status {
            None => entry_instance,
            Some(_) => Instance { item: anon_const_key(main_item, 14, 0), args: empty_args },
        };
        let entry_key = instance_key(item_symbol_id(root.item), empty_args, ground_tys.view(), work)
            .map_err(|e| BootstrapError::Build(fmt_msg(format_args!("entry key: {e:?}"), alloc)))?;
        let main = Symbol(entry_key.0.0);
        seen.keys.insert(root, entry_key);
        seen.discover(&world.items, entry_key, root, alloc)?;
        if c_main || status.is_some() { Entry::CMain { main } } else { Entry::RustMain { main } }
    };
    let entry_roots = seen.queue.len();
    let mut seen_statics = ReachedStatics {
        names: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(128) }),
        definitions: Buffer::new_in(work),
    };
    // A native consumer can be the only reference to either kind of definition.
    if !lazy {
        for &item in export_roots {
            if world.statics.get(&item).is_some() {
                seen_statics.reach(&world, item, alloc)?;
            } else {
                let instance = Instance { item, args: empty_args };
                let key = seen.key(instance, ground_tys.view(), alloc)?;
                seen.discover(&world.items, key, instance, alloc)?;
            }
        }
    }

    Ok(Some(Lowering {
        world, ground_tys, layouts, codes, entry_instance, status, entry, entry_roots, seen, seen_statics,
        scratch_arena: blaze_own::HeapArena::new(),
        tables: Tables::new(alloc, work),
        functions: Buffer::with_capacity_in(instance_capacity, alloc),
        statics: Buffer::new_in(alloc),
    }))
}

/// With a requested row, process one body and drain only its data edges.
/// Otherwise preserve the FIFO order and batching of the AOT traversal.
fn walk<'a>(
    state: &mut Lowering<'_, 'a>,
    crates: &'a UnitCrates<'a>,
    persistent: &'a blaze_own::HeapArena,
    heap: &'a blaze_own::Heap,
    runner: &impl BodyRunner,
    trace: bool,
    progress: &mut dyn FnMut(&str) -> Result<(), BootstrapError<'a>>,
    requested: Option<usize>,
    work: Alloc<'_>,
) -> Result<(), BootstrapError<'a>> {
    let entry_instance = state.entry_instance;
    let status = state.status;
    let entry_roots = state.entry_roots;
    let Lowering {
        world, ground_tys, layouts, codes, seen, seen_statics, functions, statics, tables, scratch_arena, ..
    } = state;
    let names = world.names;
    let alloc = world.alloc;
    let bump = world.bump;
    let mut pointer_starts = Map::new(MapOpts { hasher: FixedState, alloc: work, capacity: None });
    let mut pointer_candidates = Map::new(MapOpts { hasher: FixedState, alloc: work, capacity: None });
    let mut pointer_templates: Map<ItemKey, usize, FixedState, _> =
        Map::new(MapOpts { hasher: FixedState, alloc: work, capacity: None });
    let mut static_records: Buffer<'_, RecordKey> = Buffer::new_in(work);
    // A lazy walk processes one function. Allocate optional directories only
    // if that function needs a numbered name or a static function relocation.
    let mut numbered_names: Map<(&str, u32), &'a str, FixedState, _> = Map::new(MapOpts {
        hasher: FixedState, alloc: work, capacity: requested.is_none().then_some(32),
    });
    let mut display_names: Map<ItemKey, &'a str, FixedState, _> = Map::new(MapOpts {
        hasher: FixedState, alloc: work, capacity: requested.is_none().then_some(world.fn_sigs.len()),
    });
    let mut built_cursor = 0usize;
    let mut static_fns = Map::new(MapOpts {
        hasher: FixedState, alloc: work, capacity: requested.is_none().then_some(64),
    });
    let drop_in_place_fn = world.langs_by_name.get("drop_in_place").copied();
    let clone_fn = world
        .lang_item_raw(LangItem::Clone)
        .and_then(|tr| world.buckets.assoc_items.get(&(tr, Name::of("clone"))).map(|a| a.item));

    // Reuse AIR, grounding and builder storage after copying the finished body.
    let jobs = if requested.is_some() { 1 } else { runner.jobs().min(128) };
    let window = if jobs < 2 { 0 } else { (jobs * 32).max(256).min(512) };
    let mut arenas = BodyArenas { slots: Buffer::with_capacity_in(window, work) };
    for _ in 0..window {
        arenas.slots.push(blaze_own::HeapArena::new());
    }
    let mut batches = 0usize;
    let mut dispatched = 0usize;
    let mut skipped_until = 0usize;
    let mut committed = 0usize;
    let mut done = false;
    let mut used = 0usize;
    while !done {
        // No outstanding result can borrow an arena across this boundary.
        for arena in arenas.slots.iter_mut().take(used) {
            arena.reset();
        }
        let mut batch = parallel::Batch::new(heap, arenas.slots.as_slice());
        let mut first = true;
        while first || batch.can_commit(world.lowering_revision) {
            first = false;
            scratch_arena.reset();
            let scratch_bump = scratch_arena.bump();
            let scratch = scratch_bump.alloc();
            // A method reached through a table may itself construct another object.
            // Walk each body and each static exactly once, including addresses in data.
            while let Some(function) = functions.get(built_cursor) {
                for &table in function.vtables.iter() {
                    tables.reach(table, world, ground_tys, alloc, scratch)?;
                }
                built_cursor += 1;
            }
            if let Some(table) = tables.pending.pop() {
                // Tables append ground rows and queue entries without changing
                // declarations. Delta import already handles overlapping rows.
                let data = tables.materialize(table, statics.len(), world, ground_tys, layouts,
                    seen, alloc, scratch)?;
                statics.push(data);
                continue;
            }
            if let Some(&(item, _, _)) = seen_statics.definitions.get(static_records.len()) {
                batch.invalidate();
                // Relocations in a static begin a new discovery path.
                seen.current = usize::MAX;
                let key = world.eval_const_settled(item, List::EMPTY, ground_tys, layouts, codes)?;
                static_records.push(key);
                let callees = Callees::new(scratch);
                let record = world.const_store.records.get(&key).ok_or_else(|| BootstrapError::Build(fmt_msg(
                    format_args!("missing evaluated static {item:?}"), alloc,
                )))?;
                for data in record.data.allocs.iter() {
                    for reloc in data.relocs.iter() {
                        match reloc.target {
                            DataTarget::Local(_) => {}
                            DataTarget::Static(key) => {
                                seen_statics.reach(world, key, alloc)?;
                            }
                            DataTarget::Fn(key) => {
                                let instance = world.const_store.fn_instances.get(&key).copied()
                                    .ok_or_else(|| BootstrapError::Build(fmt_msg(
                                        format_args!("missing static function relocation {key:?}"), alloc,
                                    )))?;
                                let row = seen.enqueue(world, instance, ground_tys, &callees)?;
                                static_fns.insert(key, row);
                            }
                            DataTarget::Vtable(key) => {
                                let table = world.const_store.vtable_refs.get(&key).copied()
                                    .ok_or_else(|| BootstrapError::Build(fmt_msg(
                                        format_args!("missing static vtable relocation {key:?}"), alloc,
                                    )))?;
                                tables.reach(table, world, ground_tys, alloc, scratch)?;
                            }
                        }
                    }
                }
                continue;
            }
            if requested.is_some() && !seen.bindings.is_empty() {
                done = true;
                break;
            }
            let cursor = requested.unwrap_or(seen.bindings.len());
            if requested.is_none() && cursor != 0 && (cursor == seen.queue.len() || cursor % REACH_PROGRESS_INTERVAL == 0) {
                let active = if batch.used() == 0 { 0 } else { 1 };
                report_reachability(world, seen, cursor, persistent, trace, committed,
                    batches + active, dispatched + batch.used(), progress)?;
            }
            if cursor == seen.queue.len() {
                done = true;
                break;
            }
            seen.current = cursor;
            // Check both indexes once per FIFO row, including the final tail.
            // A full scan at powers of two stalls all workers during discovery.
            let invalid_cursor = || BootstrapError::Build(fmt_msg(
                format_args!("missing reachability row {cursor}"), alloc,
            ));
            let &(stable, instance) = seen.queue.get(cursor).ok_or_else(invalid_cursor)?;
            if seen.by_key.get(&stable).copied() != Some(cursor)
                || seen.keys.get(&instance).copied() != Some(stable)
            {
                return Err(BootstrapError::Build(fmt_msg(format_args!(
                    "inconsistent reachability index at {cursor}/{}: {instance:?} {stable:?}", seen.queue.len(),
                ), alloc)));
            }

            // The synthetic root is always row zero. Discover the real main
            // and the selected report implementation through ordinary edges.
            if let Some(wrapper) = status.filter(|_| cursor == 0) {
                let main = entry_instance.item;
                match wrapper {
                    MainStatus::I32 => {
                        use blaze_lir::builder::{Param, Variadic};
                        use blaze_lir::func::{Conv, RefKind};
                        use blaze_lir::{BlockKind, Builder, Flags, Full, Ty};
                        let mut b = Builder::<Alloc<'_>, Full>::new_in(64, scratch);
                        let ret = [Param::of(Ty::I32)];
                        let own = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32), Param::of(Ty::PTR)], &ret);
                        let callee = b.sig(Conv::C, Variadic::No, &[], &ret);
                        b.set_signature(own);
                        let block = b.create_block(BlockKind::Normal);
                        b.begin(block);
                        let _argc = b.param(Ty::I32);
                        let _argv = b.param(Ty::PTR);
                        let target = b.reference(RefKind::Func, 0);
                        let result = b.call(Flags::NONE, target, callee, &[]);
                        b.ret(&[result]);
                        let raw = b.finish_verified().map_err(|err| BootstrapError::Build(fmt_msg(
                            format_args!("main status wrapper: {err:?}"), alloc,
                        )))?;
                        let (func, traps) = seen.prepare_edges(raw.verified(), &[], "main status", bump, 1, |seen, _| {
                            let key = seen.key(entry_instance, ground_tys.view(), alloc)?;
                            seen.discover(&world.items, key, entry_instance, alloc)
                        })?;
                        seen.finish_local(functions, CompiledFn {
                            symbol: Symbol(stable.0.0), display_name: "main status", export_c_name: None,
                            func, traps, statics: &[], thread_locals: &[], vtables: &[], foreign: &[],
                        }, alloc)?;
                    }
                    MainStatus::Report(report) => loop {
                        let sig = world.fn_sig_view(main).ok_or_else(|| BootstrapError::Front(fmt_msg(
                            format_args!("missing main signature"), alloc,
                        )))?;
                        let report_sig = world.fn_sig_view(report).ok_or_else(|| BootstrapError::Front(fmt_msg(
                            format_args!("missing Termination::report signature"), alloc,
                        )))?;
                        let pre_eval = Map::new(MapOpts { hasher: FixedState, alloc: scratch, capacity: Some(0) });
                        let adts = BodyBuildAdts::new(world, main, None, &pre_eval, scratch_bump);
                        let mut subst = Subst { args: &[], ground: ground_tys, scratch };
                        let result = blaze_build::build_test_report_shim(
                            main, &sig, report, &report_sig, &mut subst, &adts, scratch,
                        );
                        if let Some(owner) = world.unchecked_owner(&result) {
                            batch.invalidate();
                            world.ensure_body_checked(owner, ground_tys, layouts, codes)?;
                            continue;
                        }
                        let body = result.map_err(|err| BootstrapError::Build(fmt_msg(
                            format_args!("main Termination::report wrapper: {err:?}"), alloc,
                        )))?;
                        let built = adts.finish(body);
                        seen.finish_fn(world, ground_tys, seen_statics, functions, &built, "main status", None)?;
                        break;
                    },
                }
                continue;
            }

            // Only the FIFO head may publish IDs, names, edges or diagnostics.
            // A failed worker left its overlay private. Retry on the coordinator.
            // First checks can publish opaque types and run CTFE. Settle only
            // the current owner, then include its lowering in the frozen run.
            if window != 0 && batch.is_empty() && cursor + 1 < seen.queue.len() {
                let head = Job::prepare(world, instance, ground_tys.view(), drop_in_place_fn, clone_fn);
                if let Some(job) = head {
                    if let Some(owner) = job.checked_owner(instance) {
                        world.ensure_body_checked(owner.item, ground_tys, layouts, codes)?;
                    }
                }
            }
            let detached = batch.next(runner, world, ground_tys, cursor, &mut skipped_until,
                seen.queue.get(cursor..).ok_or_else(invalid_cursor)?, &seen.keys, drop_in_place_fn, clone_fn, &mut pointer_candidates);
            if let Some((job, built, keys)) = detached {
                let mut export: Option<&'a str> = None;
                let name = match job {
                    Job::Ordinary => {
                        let info = world.indexed_item(instance.item)?;
                        let sig = world.fn_sigs.get(&instance.item).ok_or_else(|| BootstrapError::Front(fmt_msg(
                            format_args!("missing worker signature for {instance:?}"), alloc,
                        )))?;
                        let name = info.name.unwrap_or("<anon>");
                        export = match &sig.symbol {
                            Ok(symbol) => symbol.map(|name| name.raw),
                            Err(why) => return Err(BootstrapError::Front(Text::from_str_in(why.as_str(), alloc))),
                        };
                        *display_names.entry(instance.item).or_insert_with(|| {
                            let krate = names.krate(info.krate).name;
                            bump.alloc_str(fmt_msg(format_args!("{krate}::{name}"), scratch).as_str())
                        })
                    }
                    Job::Closure(cl, _) => *numbered_names.entry(("closure", cl.ordinal)).or_insert_with(|| {
                        bump.alloc_str(fmt_msg(format_args!("closure#{}", cl.ordinal), scratch).as_str())
                    }),
                    Job::Constructor(index) => *numbered_names.entry(("ctor", index)).or_insert_with(|| {
                        bump.alloc_str(fmt_msg(format_args!("ctor#{index}"), scratch).as_str())
                    }),
                    Job::DropGlue => "core::ptr::drop_glue",
                    Job::CloneGlue => "core::clone::Clone::clone",
                    Job::FnShim(_) => "fn_shim",
                    Job::Outline(_) => "monomorphic outline",
                    Job::Table => "vtable shim",
                };
                committed += 1;
                seen.finish_built(world, ground_tys, seen_statics, functions,
                    &built, Edges::Selected(&keys), name, export)?;
                continue;
            }

            let helper = if let Some((co, part)) = coroutines::part(world, instance, ground_tys.view()) {
                let args = ground_tys.view().list(co.owner_args).map_err(|e| BootstrapError::Build(
                    fmt_msg(format_args!("coroutine owner arguments: {e:?}"), alloc),
                ))?;
                let request = coroutines::Request::new(co.owner, co.ordinal, args, alloc);
                world.ensure_split(request, ground_tys, layouts, codes)?;
                let args = ground_tys.view().list(co.owner_args).map_err(|e| BootstrapError::Build(
                    fmt_msg(format_args!("coroutine owner arguments after split: {e:?}"), alloc),
                ))?;
                let split = world.checked_bodies.get(&co.owner)
                    .and_then(|entry| entry.coroutines.get(&co.ordinal))
                    .and_then(|coroutine| coroutine.instances.get(args))
                    .ok_or_else(|| BootstrapError::Build(fmt_msg(
                        format_args!("missing coroutine split for {instance:?}"), alloc,
                    )))?;
                let (name, built) = part.body(split, scratch);
                Some((name, LoweredBody { built, callees: Callees::new(scratch) }))
            } else if instance.item == blaze_build::MONO_OUTLINE_ITEM {
                let target = blaze_build::mono_outline_of(instance, ground_tys.view()).ok_or_else(|| {
                    BootstrapError::Build(fmt_msg(format_args!("invalid outline instance {instance:?}"), alloc))
                })?;
                // The generic caller queued this region after checking its body. The
                // outline plan excludes promotions and generic constant arguments.
                // Ordinary constants are already in the owner's global record store.
                let entry = world.checked_bodies.get(&target.owner).ok_or_else(|| {
                    BootstrapError::Build(fmt_msg(format_args!("unchecked outline owner {:?}", target.owner), alloc))
                })?;
                let sig = world.fn_sig_view(target.owner).ok_or_else(|| {
                    BootstrapError::Build(fmt_msg(format_args!("no signature for outline owner {:?}", target.owner), alloc))
                })?;
                let zir = entry.zir.view();
                let pre_eval = Map::new(MapOpts { hasher: FixedState, alloc: scratch, capacity: Some(0) });
                let adts = BodyBuildAdts::new(world, target.owner, Some(&zir), &pre_eval, scratch_bump);
                let mut subst = Subst { args: &[], ground: ground_tys, scratch };
                let built = arguments::build_mono_outline(
                    entry, &sig, target, &mut subst, &adts, scratch,
                ).map_err(|err| BootstrapError::Build(fmt_msg(
                    format_args!("building outline {target:?}: {err:?}"), alloc,
                )))?;
                Some(("monomorphic outline", adts.finish(built)))
            } else {
                build_table_helper(instance, world, ground_tys, alloc, scratch_bump)?
                    .map(|built| ("vtable shim", built))
            };
            if let Some((name, built)) = helper {
                seen.finish_fn(world, ground_tys, seen_statics, functions,
                    &built, name, None)?;
                continue;
            }

            let args = ground_tys.view().list(instance.args).map_err(|err| {
                BootstrapError::Build(fmt_msg(format_args!("arguments of {instance:?}: {err:?}"), alloc))
            })?;
            let mut args_buf = Buffer::with_capacity_in(args.len(), scratch);
            args_buf.extend_from_slice(args);

            // The linked drop-glue lang item is synthesized for each concrete type.
            if drop_in_place_fn == Some(instance.item) {
                world.ensure_body_checked(instance.item, ground_tys, layouts, codes)?;
                let pre_eval = Map::new(MapOpts { hasher: FixedState, alloc: scratch, capacity: Some(4) });
                let built = {
                    let entry = world.checked_bodies.get(&instance.item).ok_or_else(|| BootstrapError::Front(fmt_msg(
                        format_args!("missing checked body for {:?}", instance.item), alloc,
                    )))?;
                    let bv = entry.body_view();
                    let sig_view = world.fn_sig_view(instance.item).ok_or_else(|| {
                        BootstrapError::Front(fmt_msg(
                            format_args!("missing fn signature for drop_in_place"),
                            alloc,
                        ))
                    })?;
                    let mut subst = Subst { args: &args_buf, ground: ground_tys, scratch };
                    let adts = BodyBuildAdts::new(world, instance.item, None, &pre_eval, scratch_bump);
                    let body = build_drop_glue(&bv, &entry.checked, &sig_view, &mut subst, &adts, scratch).map_err(
                        |err| {
                            let mut message = fmt_msg(
                                format_args!("drop_in_place build failed: {err:?}"),
                                alloc,
                            );
                            world.describe_selection_error(&err, &mut message);
                            BootstrapError::Build(message)
                        },
                    )?;
                    adts.finish(body)
                };
                seen.finish_fn(world, ground_tys, seen_statics, functions,
                    &built, "core::ptr::drop_glue", None)?;
                continue;
            }

            // 2. Special case: `Fn::call` / `FnMut::call_mut` / `FnOnce::call_once` on closures,
            //    fn items, or fn pointers.
            if let (Some(which), Some(&callee_ty), Some(&tuple_ty)) = (
                fn_trait_of_item(world, instance.item), args_buf.first(), args_buf.get(1),
            ) {
                let mut pre_eval = Map::new(MapOpts { hasher: FixedState, alloc: scratch, capacity: Some(4) });
                if let Some(cl) = closure_of(ground_tys.view(), callee_ty) {
                    world.ensure_body_checked(cl.owner, ground_tys, layouts, codes)?;
                    let mut owner_args = Buffer::new_in(scratch);
                    owner_args.extend_from_slice(ground_tys.view().list(cl.owner_args).map_err(|err| {
                        BootstrapError::Build(fmt_msg(format_args!("closure owner arguments: {err:?}"), alloc))
                    })?);
                    pre_evaluate_body_consts(
                        world, cl.owner, &owner_args, ground_tys, layouts,
                        codes, &mut pre_eval, alloc, scratch,
                    )?;
                    let built = loop {
                        let entry = world.checked_bodies.get(&cl.owner).ok_or_else(|| BootstrapError::Front(fmt_msg(
                            format_args!("missing checked body for {:?}", cl.owner), alloc,
                        )))?;
                        let zir_view = entry.zir.view();
                        let sig_view = world.fn_sig_view(cl.owner).ok_or_else(|| {
                            BootstrapError::Front(fmt_msg(
                                format_args!("missing closure owner signature {:032x}", cl.owner.0),
                                alloc,
                            ))
                        })?;
                        let mut subst =
                            Subst { args: &owner_args, ground: ground_tys, scratch };
                        let adts = BodyBuildAdts::new(world, cl.owner, Some(&zir_view), &pre_eval, scratch_bump);
                        let result = arguments::build_closure(
                            entry,
                            cl.ordinal,
                            which,
                            &sig_view,
                            &mut subst,
                            &adts,
                            scratch,
                        );
                        if result.is_err() {
                            if let Some(request) = adts.facts.pending.take() {
                                batch.invalidate();
                                world.ensure_split(request, ground_tys, layouts, codes)?;
                                continue;
                            }
                        }
                        let body = result.map_err(|err| {
                            BootstrapError::Build(fmt_msg(
                                format_args!("closure build failed: {err:?}"),
                                alloc,
                            ))
                        })?;
                        break adts.finish(body);
                    };
                    let name = *numbered_names.entry(("closure", cl.ordinal)).or_insert_with(|| {
                        bump.alloc_str(fmt_msg(format_args!("closure#{}", cl.ordinal), scratch).as_str())
                    });
                    seen.finish_fn(world, ground_tys, seen_statics, functions,
                        &built, name, None)?;
                    continue;
                }
                let callee = ground_tys.view().node(callee_ty).map_err(|err| {
                    BootstrapError::Build(fmt_msg(format_args!("function shim callee: {err:?}"), alloc))
                })?;
                if matches!(callee, PNode::FnDef(_, _) | PNode::FnPtr(_, _)) {
                    let mut fn_args = Buffer::new_in(scratch);
                    let sig_view = if let PNode::FnDef(fn_item, fn_arg_list) = callee {
                        fn_args.extend_from_slice(ground_tys.view().list(fn_arg_list).map_err(|err| {
                            BootstrapError::Build(fmt_msg(format_args!("function shim arguments: {err:?}"), alloc))
                        })?);
                        world.fn_sig_view(fn_item)
                    } else {
                        None
                    };
                    let built = {
                        let mut subst =
                            Subst { args: &fn_args, ground: ground_tys, scratch };
                        let adts = BodyBuildAdts::new(world, instance.item, None, &pre_eval, scratch_bump);
                        let body = build_fn_shim(
                            callee_ty,
                            tuple_ty,
                            which,
                            sig_view.as_ref(),
                            &mut subst,
                            &adts,
                            scratch,
                        )
                        .map_err(|err| {
                            BootstrapError::Build(fmt_msg(
                                format_args!("fn shim build failed: {err:?}"),
                                alloc,
                            ))
                        })?;
                        adts.finish(body)
                    };
                    seen.finish_fn(world, ground_tys, seen_statics, functions,
                        &built, "fn_shim", None)?;
                    continue;
                }
            }

            // 3. Special case: tuple struct or tuple enum variant constructor function.
            if let Some(&(_adt_key, variant_idx)) = world.ctor_fns.get(&instance.item) {
                let pre_eval = Map::new(MapOpts { hasher: FixedState, alloc: scratch, capacity: Some(4) });
                let built = {
                    let sig_view = world.fn_sig_view(instance.item).ok_or_else(|| {
                        BootstrapError::Front(fmt_msg(
                            format_args!("missing ctor fn signature {:032x}", instance.item.0),
                            alloc,
                        ))
                    })?;
                    let mut subst = Subst { args: &args_buf, ground: ground_tys, scratch };
                    let adts = BodyBuildAdts::new(world, instance.item, None, &pre_eval, scratch_bump);
                    let body = build_ctor_fn(instance.item, variant_idx, &sig_view, &mut subst, &adts, scratch)
                        .map_err(|err| {
                            BootstrapError::Build(fmt_msg(
                                format_args!("ctor fn build failed: {err:?}"),
                                alloc,
                            ))
                        })?;
                    adts.finish(body)
                };
                let name = *numbered_names.entry(("ctor", variant_idx)).or_insert_with(|| {
                    bump.alloc_str(fmt_msg(format_args!("ctor#{variant_idx}"), scratch).as_str())
                });
                seen.finish_fn(world, ground_tys, seen_statics, functions,
                    &built, name, None)?;
                continue;
            }

            // 4. Special case: builtin `Clone::clone` for tuples / closures / fn items / fn pointers.
            if clone_fn == Some(instance.item)
                && args_buf.len() == 1
                && args_buf.first().map_or(false, |&arg| matches!(
                    ground_tys.view().node(arg),
                    Ok(PNode::Tuple(_) | PNode::Closure { .. } | PNode::FnDef(_, _) | PNode::FnPtr(_, _))
                ))
            {
                let is_copy = match world.lang_item_raw(LangItem::Copy) {
                    Some(copy_tr) => holds(world, copy_tr, &args_buf, ground_tys, scratch)
                        .map_err(|err| BootstrapError::Build(fmt_msg(
                            format_args!("Copy selection for {instance:?}: {err:?}"), alloc,
                        )))?,
                    None => false,
                };
                let pre_eval = Map::new(MapOpts { hasher: FixedState, alloc: scratch, capacity: Some(4) });
                let built = {
                    let mut subst = Subst { args: &args_buf, ground: ground_tys, scratch };
                    let adts = BodyBuildAdts::new(world, instance.item, None, &pre_eval, scratch_bump);
                    let body = build_builtin_clone(instance.item, is_copy, &mut subst, &adts, scratch).map_err(
                        |err| {
                            BootstrapError::Build(fmt_msg(
                                format_args!("builtin Clone::clone build failed: {err:?}"),
                                alloc,
                            ))
                        },
                    )?;
                    adts.finish(body)
                };
                seen.finish_fn(world, ground_tys, seen_statics, functions,
                    &built, "core::clone::Clone::clone", None)?;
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
            let explicit = match &fn_sig_owned.symbol {
                Ok(symbol) => symbol.map(|name| name.raw),
                Err(why) => return Err(BootstrapError::Front(Text::from_str_in(why.as_str(), alloc))),
            };
            if fn_sig_owned.header.abi == blaze_typeck::Abi::LlvmIntrinsic {
                return Err(BootstrapError::Build(fmt_msg(
                    format_args!("target intrinsic {fn_name} ({explicit:?}) cannot be emitted as an external symbol"),
                    alloc,
                )));
            }
            if BuildAbi::from_typeck(fn_sig_owned.header.abi).is_none() {
                return Err(BootstrapError::Build(fmt_msg(
                    format_args!("unsupported ABI {:?} for {fn_name}", fn_sig_owned.header.abi.name()),
                    alloc,
                )));
            }
            // A bodyless trait method can supply a virtual call's ABI. It cannot
            // supply a direct reference unless selection found an implementation.
            if !fn_sig_owned.has_body {
                if cursor < entry_roots {
                    return Err(BootstrapError::Front(fmt_msg(
                        format_args!("entry point {fn_name} has no body"), alloc,
                    )));
                }
                if info.foreign_abi.is_none() {
                    return Err(BootstrapError::Build(fmt_msg(
                        format_args!("direct reference to {fn_name} {instance:?} has no body or foreign declaration"),
                        alloc,
                    )));
                }
                let name = world.foreign_name(instance.item, explicit.unwrap_or(fn_name))?;
                with alloc = seen.storage { seen.bindings.push(Binding::Foreign(name)); }
                continue;
            }
            let export_c_name = explicit;

            // Check body once (cached across all monomorphizations of this generic function).
            world.ensure_body_checked(instance.item, ground_tys, layouts, codes)?;

            // Only AOT shares pointer templates. Avoid lexing the definition
            // for each individually requested monomorphization.
            let mut reusable = false;
            if requested.is_none() && export_c_name.is_none() && cursor >= entry_roots {
                if let (Some(nonnull), Some(&arg)) = (pointer_candidate(world, instance, &mut pointer_candidates), args_buf.first()) {
                    reusable = pointer_template_eligible(world, instance.item, nonnull, arg,
                        ground_tys, layouts, &mut pointer_starts, work, scratch).is_some();
                }
            }
            if reusable {
                if let Some(&first) = pointer_templates.get(&instance.item) {
                    seen.finish_pointer(functions, first, alloc)?;
                    continue;
                }
            }
            let mut pre_eval = Map::new(MapOpts {
                hasher: FixedState, alloc: scratch, capacity: requested.is_none().then_some(16),
            });
            pre_evaluate_body_consts(
                world, instance.item, &args_buf, ground_tys, layouts,
                codes, &mut pre_eval, alloc, scratch,
            )?;
            let display_name = *display_names.entry(instance.item).or_insert_with(|| {
                let krate_name = names.krate(info.krate).name;
                bump.alloc_str(fmt_msg(format_args!("{krate_name}::{fn_name}"), scratch).as_str())
            });
            let built = loop {
                let entry = world.checked_bodies.get(&instance.item).ok_or_else(|| BootstrapError::Front(fmt_msg(
                    format_args!("missing checked body for {:?}", instance.item), alloc,
                )))?;
                let zir_view = entry.zir.view();
                let sig_view = world.fn_sig_view(instance.item).ok_or_else(|| {
                    BootstrapError::Front(fmt_msg(
                        format_args!("missing fn signature for `{fn_name}`"),
                        alloc,
                    ))
                })?;
                let mut subst = Subst { args: &args_buf, ground: ground_tys, scratch };
                let adts = BodyBuildAdts::new(world, instance.item, Some(&zir_view), &pre_eval, scratch_bump);
                let result = arguments::build(entry, &sig_view, &mut subst, &adts, scratch);
                if result.is_err() {
                    if let Some(request) = adts.facts.pending.take() {
                        batch.invalidate();
                        world.ensure_split(request, ground_tys, layouts, codes)?;
                        continue;
                    }
                }
                // An impl's opaque return can first become reachable while
                // grounding its caller, before the call has been enqueued.
                if let Some(owner) = world.unchecked_owner(&result) {
                    batch.invalidate();
                    world.ensure_body_checked(owner, ground_tys, layouts, codes)?;
                    continue;
                }
                let body = result.map_err(|err| {
                    if let BuildError::NoLangFn { name, .. } = &err {
                        if let Some(core) = crates.sysroot.core.filter(|_| name.starts_with("panic_const_")) {
                            let c = names.krate(core.index());
                            let note = c.notes.iter().find(|note| {
                                let loc = match note {
                                    blaze_scope::resolve::NamesNote::Expand { at: Some(loc), .. } => *loc,
                                    blaze_scope::resolve::NamesNote::Lower(lower) => lower.at,
                                    blaze_scope::resolve::NamesNote::Expand { at: None, .. }
                                    | blaze_scope::resolve::NamesNote::Root(_)
                                    | blaze_scope::resolve::NamesNote::PreludeImportOutsideRoot { .. }
                                    | blaze_scope::resolve::NamesNote::DeclsRecord { .. }
                                    | blaze_scope::resolve::NamesNote::Made { .. }
                                    | blaze_scope::resolve::NamesNote::ExternDropped { .. } => return false,
                                };
                                c.files.get(crate::index(loc.file)).map_or(false, |f| f.path.ends_with("panicking.rs"))
                            });
                            // Choose a stable module when multiple scopes report errors.
                            let mut first_module: Option<ContentId> = None;
                            let mut error = None;
                            for done in c.done.values() {
                                let scope = done.scope.as_ref();
                                if let Some(path) = c.path_of(scope.module) {
                                    if (path.ends_with("panic_const") || path.ends_with("panicking"))
                                        && first_module.map_or(true, |key| scope.module.0 < key)
                                    {
                                        if let Some(issue) = scope.errors.first() {
                                            first_module = Some(scope.module.0);
                                            error = Some(issue);
                                        }
                                    }
                                }
                            }
                            return BootstrapError::Build(fmt_msg(
                                format_args!(
                                    "AIR/LIR build failed for `{fn_name}`: core/src/panicking.rs did not register `{name}` (scope error: {error:?}, expansion note: {note:?})"
                                ),
                                alloc,
                            ));
                        }
                    }
                    let mut message = fmt_msg(
                        format_args!("AIR/LIR build failed for `{fn_name}`: {err:?}"),
                        alloc,
                    );
                    world.describe_selection_error(&err, &mut message);
                    if let BuildError::MissingRecord { item } | BuildError::NoAdt { adt: item } = &err {
                        if let Some(missing) = world.items.get(item) {
                            append_msg(&mut message, format_args!(" ({}::{:?}, {:?})", names.krate(missing.krate).name,
                                missing.name, missing.detail));
                            let mut evaluated = Buffer::new_in(scratch);
                            for (key, args) in pre_eval.keys() {
                                if key == item {
                                    evaluated.push(args.as_slice());
                                }
                            }
                            evaluated.sort_unstable();
                            for args in evaluated.iter() {
                                append_msg(&mut message, format_args!(" evaluated with {args:?}"));
                            }
                        }
                    }
                    if let BuildError::MalformedField { adt, field, .. } = &err {
                        world.describe_field(*adt, *field, &mut message);
                    }
                    if matches!(err, BuildError::Malformed { .. } | BuildError::MalformedField { .. }
                        | BuildError::AirStageB(_) | BuildError::AirLayout { .. })
                    {
                        let krate = names.krate(info.krate);
                        append_msg(&mut message, format_args!("\n  crate {} module {:?}", krate.name, krate.path_of(info.module)));
                        match source_anchor(names, &world.locations, &world.items, instance.item) {
                            Ok((file, offset, _)) => append_msg(&mut message, format_args!(" in {} at byte {offset}", file.shown)),
                            Err(gap) => append_msg(&mut message, format_args!(" source unavailable: {gap:?}")),
                        }
                        if matches!(err, BuildError::AirStageB(_) | BuildError::AirLayout { .. }) {
                            // Report the concrete instantiation and the first path that reached it,
                            // including paths promoted to shared counts at the recursion limit.
                            let ground = subst.ground.view();
                            if let BuildError::AirLayout { ground: Some(ty), .. } = &err {
                                let mut types = Buffer::new_in(alloc);
                                types.push(*ty);
                                let mut at = 0;
                                while at < types.len() && at < 24 {
                                    let ty = types[at];
                                    at += 1;
                                    if types[..at - 1].contains(&ty) { continue; }
                                    let Ok(node) = ground.node(ty) else { continue };
                                    append_msg(&mut message, format_args!("\n  layout {ty:?} {node:?}"));
                                    if let PNode::Adt(item, _) = node {
                                        world.describe_item("ADT", item, &mut message);
                                    }
                                    if ground.children_of(node, &mut types).is_err() { break; }
                                }
                            }
                            let mut ancestor = seen.current;
                            for _ in 0..8 {
                                let Some(&(_, caller)) = seen.queue.get(ancestor) else { break };
                                world.describe_item("instance", caller.item, &mut message);
                                if let Ok(args) = ground.list(caller.args) {
                                    for &ty in args.iter().take(12) {
                                        append_msg(&mut message, format_args!(" {ty:?}={:?}", ground.node(ty)));
                                    }
                                }
                                let Some(&path) = seen.paths.get(ancestor) else { break };
                                ancestor = match path {
                                    DiscoveryPath::Short { parent, .. } => parent,
                                    DiscoveryPath::Counted { parent, .. } => parent,
                                };
                            }
                            describe_checked_types(entry, &sig_view, alloc, &mut message);
                        }
                        if matches!(err, BuildError::Malformed { .. }) {
                            describe_checked_types(entry, &sig_view, alloc, &mut message);
                            describe_adt_arities(world, subst.ground.view(), &mut message);
                        }
                    }
                    BootstrapError::Build(message)
                })?;
                break adts.finish(body);
            };

            let body = &built.built;
            if reusable && body.refs.is_empty() && body.statics.is_empty()
                && body.thread_locals.is_empty() && body.vtables.is_empty() && body.traps.is_empty()
                && pointer_template_body(body.func.verified())
            {
                pointer_templates.insert(instance.item, functions.len());
            }
            seen.finish_fn(world, ground_tys, seen_statics, functions,
                &built, display_name, export_c_name)?;
        }
        used = batch.used();
        dispatched += used;
        if used != 0 { batches += 1; }
    }

    let bad_target = || BootstrapError::Build(fmt_msg(format_args!("invalid function relocation"), alloc));
    let data_target = |row: usize, outside: &mut Buffer<'a, (Symbol, &'a str)>| -> Result<Target, BootstrapError<'a>> {
        if requested.is_some() {
            match seen.lazy_name(world, row)?.0 {
                Named::Symbol(symbol) => return Ok(Target { space: Space::Func, symbol }),
                Named::C(name) => return Binding::Foreign(name).data_target(functions, outside),
                Named::WeakC(name) => {
                    let symbol = Symbol::of_name(name);
                    outside.push((symbol, name));
                    return Ok(Target { space: Space::WeakOutside, symbol });
                }
            }
        }
        let binding = *seen.bindings.get(row).ok_or_else(bad_target)?;
        binding.data_target(functions, outside)
    };
    for &(datum, word, row) in tables.fn_words.iter() {
        let data = statics.get_mut(datum).ok_or_else(bad_target)?;
        let target = data_target(row, &mut data.outside)?;
        data.words.get_mut(word).ok_or_else(bad_target)?.target = Some(target);
    }

    // Emit every sub-allocation (`Local(n > 0)`) as its own `Space::Static` datum so pointers
    // inside `&str` / `&[T]` statics resolve to their real backing bytes.
    for (index, &(st_item, root_symbol, export_c_name)) in seen_statics.definitions.iter().enumerate() {
        let missing = || BootstrapError::Build(fmt_msg(
            format_args!("missing relocation entry for static {st_item:?}"), alloc,
        ));
        let rkey = *static_records.get(index).ok_or_else(missing)?;
        let Some(rec) = world.const_store.records.get(&rkey) else {
            return Err(BootstrapError::Front(fmt_msg(
                format_args!("missing evaluated record for static {:032x}", st_item.0),
                alloc,
            )));
        };
        // DataRecord checks log2 alignments, local targets and each 8-byte addend.
        rec.data.check().map_err(|err| BootstrapError::Build(fmt_msg(
            format_args!("invalid data for static {st_item:?}: {err}"), alloc,
        )))?;
        let root_space = if world.statics.get(&st_item).map_or(false, |s| s.thread_local) {
            Space::Tls
        } else {
            Space::Static
        };
        let mut sub_symbols = Buffer::with_capacity_in(rec.data.allocs.len(), work);
        for alloc_idx in 0..rec.data.allocs.len() {
            if alloc_idx == 0 {
                sub_symbols.push(root_symbol);
            } else {
                let index = u32::try_from(alloc_idx).map_err(|_| BootstrapError::Build(fmt_msg(
                    format_args!("sub-allocation index overflow for static {st_item:?}"), alloc,
                )))?;
                let sub_key = anon_const_key(st_item, 4, index);
                sub_symbols.push(Symbol(item_symbol_id(sub_key).0));
            }
        }
        for (alloc_idx, data_alloc) in rec.data.allocs.iter().enumerate() {
            let mut bytes = Buffer::with_capacity_in(data_alloc.bytes.len(), alloc);
            bytes.extend_from_slice(data_alloc.bytes.as_slice());
            if data_alloc.align >= 32 {
                return Err(BootstrapError::Build(fmt_msg(
                    format_args!("alignment overflow for static {st_item:?}"), alloc,
                )));
            }
            let align = 1u32 << data_alloc.align;
            let mutable = (alloc_idx == 0
                && world.statics.get(&st_item).map_or(false, |s| s.mutable))
                || data_alloc.mutable;
            let mut words = Buffer::with_capacity_in(data_alloc.relocs.len(), alloc);
            let mut outside = Buffer::new_in(alloc);
            for reloc in data_alloc.relocs.iter() {
                let at = crate::index(reloc.offset);
                let addend = crate::consteval::decode_static_addend(rec, alloc_idx, at)
                    .ok_or_else(|| BootstrapError::Build(fmt_msg(
                        format_args!("invalid or uninitialized pointer in static {st_item:?} allocation {alloc_idx} at {at}"),
                        alloc,
                    )))?;
                let target = match reloc.target {
                    DataTarget::Local(idx) if crate::index(idx) == alloc_idx => None,
                    DataTarget::Local(idx) => Some(Target {
                        space: if idx == 0 { root_space } else { Space::Static },
                        symbol: *sub_symbols.get(crate::index(idx)).ok_or_else(|| BootstrapError::Build(fmt_msg(
                            format_args!("bad sub-allocation {idx} in static {st_item:?}"), alloc,
                        )))?,
                    }),
                    DataTarget::Static(skey) => {
                        let facts = world.statics.get(&skey).ok_or_else(missing)?;
                        Some(match *seen_statics.names.get(&skey).ok_or_else(missing)? {
                            Named::Symbol(symbol) => {
                                let space = if facts.thread_local { Space::Tls } else { Space::Static };
                                Target { space, symbol }
                            }
                            Named::C(name) | Named::WeakC(name) => {
                                let symbol = Symbol::of_name(name);
                                outside.push((symbol, name));
                                let space = if facts.extern_weak { Space::WeakOutside } else { Space::Outside };
                                Target { space, symbol }
                            }
                        })
                    }
                    DataTarget::Fn(fkey) => Some(
                        data_target(*static_fns.get(&fkey).ok_or_else(missing)?, &mut outside)?,
                    ),
                    DataTarget::Vtable(key) => {
                        let table = world.const_store.vtable_refs.get(&key).ok_or_else(missing)?;
                        Some(Target { space: Space::Vtable, symbol: *tables.symbols.get(table).ok_or_else(missing)? })
                    }
                };
                words.push(DataWord { at: reloc.offset, target, addend });
            }
            statics.push(CompiledStatic {
                space: if alloc_idx == 0 { root_space } else { Space::Static },
                item: st_item,
                symbol: *sub_symbols.get(alloc_idx).ok_or_else(missing)?,
                export_c_name: if alloc_idx == 0 { export_c_name } else { None },
                bytes,
                align,
                mutable,
                words,
                outside,
            });
        }
    }

    Ok(())
}

/// Written impls and specialization ancestors take precedence. A builtin
/// implementation has no impl header, but can inherit a provided method
/// (e.g. a tuple inherits Clone::clone_from). Prove only the parent goal,
/// keeping the method's own arguments on the inherited body.
fn resolve_method(
    world: &BootstrapWorld<'_, '_>,
    item: ItemKey,
    args: List,
    ground: &mut PortableTys<'_>,
    scratch: Alloc<'_>,
) -> Result<blaze_typeck::Resolved, ResolveError> {
    let result = resolve_instance(world, item, args, ground, scratch);
    if let Err(ResolveError::NoImpl { trait_, .. }) = result {
        if let Some(sig) = world.fn_sigs.get(&item).filter(|sig| sig.has_body) {
            let all = ground.view().list(args)?;
            let parent = all.get(..crate::index(sig.parent_count)).ok_or(ResolveError::NotGround { item })?;
            if holds(world, trait_, parent, ground, scratch)? {
                return Ok(blaze_typeck::Resolved { item, args });
            }
        }
    }
    result
}

/// Use the same target for the caller's hidden location argument and the linked body.
fn resolve_callee(
    world: &BootstrapWorld<'_, '_>,
    callee: Instance,
    ground: &mut PortableTys<'_>,
    scratch: Alloc<'_>,
) -> Result<Instance, BuildError> {
    if coroutines::part(world, callee, ground.view()).is_some() {
        return Ok(callee);
    }
    if let Some(item) = world.runtime_definition(callee.item) {
        return Ok(Instance { item, args: List::EMPTY });
    }
    if world.runtime_declarations.get(&callee.item).is_some() {
        return Err(BuildError::Malformed { what: "missing definition of a Rust runtime declaration" });
    }
    if world.panic_declarations.contains(&callee.item) {
        let handler = world.langs_by_name.get("panic_handler").ok_or(BuildError::Malformed {
            what: "reached panic_impl without a linked #[panic_handler]",
        })?;
        return Ok(Instance { item: *handler, args: List::EMPTY });
    }
    if world.items.get(&callee.item).map_or(false, |info| info.foreign_abi.is_some())
        && !world.raw_dylibs.contains_key(&callee.item)
    {
        let sig = world.fn_sigs.get(&callee.item).ok_or(BuildError::MissingRecord { item: callee.item })?;
        // Failed attributes have their original diagnostic at the import sink.
        if let Ok(Some(name)) = &sig.symbol {
            if let Some(&item) = world.exports.get(&name.symbol) {
                if world.statics.get(&item).is_some() {
                    return Err(BuildError::Malformed { what: "foreign function names an exported static" });
                }
                return Ok(Instance { item, args: List::EMPTY });
            }
        }
    }
    let Some(parent) = world.buckets.assoc_parents.get(&callee.item) else {
        return Ok(callee);
    };
    if world.buckets.traits.get(&parent.container).is_none() {
        return Ok(callee);
    }
    let view = ground.view();
    let args = view.list(callee.args).map_err(|_| BuildError::Malformed {
        what: "trait arguments outside the ground type table",
    })?;
    let Some(&self_ty) = args.first() else {
        return Err(BuildError::Malformed { what: "trait method missing Self" });
    };
    let node = view.node(self_ty).map_err(|_| BuildError::Malformed {
        what: "trait receiver outside the ground type table",
    })?;
    // Compiler-generated Fn shims keep the trait key. Manual implementations
    // use normal selection below.
    let callable = matches!(node, PNode::Closure { .. } | PNode::FnDef(_, _) | PNode::FnPtr(_, _));
    if callable && fn_trait_of_item(world, callee.item).is_some() {
        return Ok(callee);
    }
    let builtin_clone = (callable || matches!(node, PNode::Tuple(_)))
        && world.lang_item_raw(LangItem::Clone) == Some(parent.container)
        && parent.name == Name::of("clone");
    match resolve_method(world, callee.item, callee.args, ground, scratch) {
        Ok(r) => Ok(Instance { item: r.item, args: r.args }),
        // A virtual call uses the declaration's ABI. The builder synthesizes
        // clone for these types when there is no explicit implementation.
        Err(ResolveError::NoImpl { .. }) if builtin_clone || matches!(node, PNode::Dynamic(_)) => {
            Ok(callee)
        }
        Err(err) => Err(BuildError::Select(err)),
    }
}

/// Bind foreign aliases to local exports before asking the loader for storage.
/// Only definitions enter the initializer queue, including through data edges.
struct ReachedStatics<'s, 'a> {
    names: Map<ItemKey, Named<'a>, FixedState, Alloc<'a>>,
    definitions: Buffer<'s, (ItemKey, Symbol, Option<&'a str>)>,
}

impl<'s, 'a> ReachedStatics<'s, 'a> {
    fn reach(
        &mut self,
        world: &BootstrapWorld<'_, 'a>,
        item: ItemKey,
        alloc: Alloc<'a>,
    ) -> Result<(), BootstrapError<'a>> {
        if self.names.get(&item).is_some() {
            return Ok(());
        }
        let missing = || BootstrapError::Build(fmt_msg(format_args!("missing static declaration {item:?}"), alloc));
        let info = world.items.get(&item).ok_or_else(missing)?;
        let facts = world.statics.get(&item).ok_or_else(missing)?;
        let sig = world.fn_sigs.get(&item).ok_or_else(missing)?;
        let explicit = match &sig.symbol {
            Ok(name) => *name,
            Err(why) => return Err(BootstrapError::Front(Text::from_str_in(why.as_str(), alloc))),
        };
        let target = if info.foreign_abi.is_some() {
            if facts.thread_local {
                return Err(BootstrapError::Build(fmt_msg(
                    format_args!("foreign thread-local static {:?} is unsupported", info.name), alloc,
                )));
            }
            let link = explicit.ok_or_else(missing)?;
            let name = world.foreign_name(item, link.raw)?;
            if let Some(&owner) = world.exports.get(&link.symbol).filter(|_| !world.raw_dylibs.contains_key(&item)) {
                let definition = world.statics.get(&owner).ok_or_else(|| BootstrapError::Build(fmt_msg(
                    format_args!("foreign static {name:?} names an exported function"), alloc,
                )))?;
                if definition.thread_local {
                    return Err(BootstrapError::Build(fmt_msg(
                        format_args!("non-TLS declaration of thread-local static {name:?}"), alloc,
                    )));
                }
                self.reach(world, owner, alloc)?;
                *self.names.get(&owner).ok_or_else(missing)?
            } else if facts.extern_weak { Named::WeakC(name) } else { Named::C(name) }
        } else {
            if facts.extern_weak {
                return Err(BootstrapError::Build(fmt_msg(
                    format_args!("extern_weak requires a foreign static: {:?}", info.name), alloc,
                )));
            }
            let symbol = explicit.map_or_else(|| Symbol(item_symbol_id(item).0), |name| name.symbol);
            self.definitions.push((item, symbol, explicit.map(|name| name.raw)));
            Named::Symbol(symbol)
        };
        self.names.insert(item, target);
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum Edges<'r, 's> {
    Pending(&'r Callees<'s>),
    Selected(&'r [InstanceKey]),
}

/// RefIds index mixed-kind records. Function places independently index both
/// Built::refs and the worker's keys. Keep the original order of each. The
/// cache and inliner read even unused records, so remove dead rows as well.
fn copy_reachable<'a>(
    original: blaze_lir::Verified<'_>,
    places: &mut [u32],
    name: &str,
    scratch: Alloc<'_>,
    alloc: Alloc<'a>,
) -> Result<blaze_lir::VerifiedFunc<Alloc<'a>>, BootstrapError<'a>> {
    use blaze_lir::func::{AsmOperandKind, RefKind};
    use blaze_lir::{Field, Layout};

    let view = original.view();
    let bad_ref = || BootstrapError::Build(fmt_msg(
        format_args!("invalid reference or function place in {name}"), alloc,
    ));
    // Only a leading RefId can be rewritten. Reject a later edge even if
    // the layout also has a leading reference.
    let fields = |op: u8| blaze_lir::op::INFOS.get(usize::from(op)).map(|info| info.layout.fields());
    if places.is_empty() {
        if view.refs.iter().any(|rec| matches!(RefKind::from_word(rec.kind), Some(RefKind::Func))) {
            return Err(bad_ref());
        }
        return Ok(original.to_verified_in(alloc));
    }
    // Verified bounds every RefId in operands, relocations and assembly.
    // Function places index the independent caller-provided edge directory.
    u32::try_from(view.refs.len()).map_err(|_| bad_ref())?;
    u32::try_from(places.len()).map_err(|_| bad_ref())?;
    let mut ids = Buffer::from_elem_in(u32::MAX, view.refs.len(), scratch);
    for (at, &op) in view.ops.iter().enumerate() {
        let operands = fields(op).ok_or_else(bad_ref)?;
        if operands.iter().skip(1).any(|field| matches!(field, Field::Ref)) {
            return Err(bad_ref());
        }
        if matches!(operands.first(), Some(Field::Ref)) {
            let reference = view.operands(at).try_reference().ok_or_else(bad_ref)?;
            *ids.get_mut(reference.index()).ok_or_else(bad_ref)? = 0;
        }
    }
    for reloc in view.data_relocs {
        *ids.get_mut(crate::index(reloc.target)).ok_or_else(bad_ref)? = 0;
    }
    for operand in view.asm_operands {
        if matches!(AsmOperandKind::from_byte(operand.kind), Some(AsmOperandKind::Sym)) {
            *ids.get_mut(crate::index(operand.aux)).ok_or_else(bad_ref)? = 0;
        }
    }

    places.fill(u32::MAX);
    let mut kept = 0;
    for (rec, id) in view.refs.iter().zip(ids.iter_mut()) {
        if matches!(RefKind::from_word(rec.kind), Some(RefKind::Func)) {
            if *id == u32::MAX { continue; }
            *places.get_mut(crate::index(rec.place)).ok_or_else(bad_ref)? = 0;
        }
        *id = kept;
        kept += 1;
    }
    let mut next = 0;
    for place in places.iter_mut() {
        if *place != u32::MAX {
            *place = next;
            next += 1;
        }
    }
    if crate::index(kept) == view.refs.len() && crate::index(next) == places.len() {
        return Ok(original.to_verified_in(alloc));
    }

    let mut compact = view.to_func_in(scratch);
    for (&rec, &id) in view.refs.iter().zip(ids.iter()) {
        if id == u32::MAX { continue; }
        let row = compact.refs.get_mut(crate::index(id)).ok_or_else(bad_ref)?;
        *row = rec;
        if matches!(RefKind::from_word(rec.kind), Some(RefKind::Func)) {
            row.place = *places.get(crate::index(rec.place)).ok_or_else(bad_ref)?;
        }
    }
    compact.refs.truncate(crate::index(kept));
    // Read from the original, even if two calls share an extra offset.
    for (at, &op) in view.ops.iter().enumerate() {
        if !matches!(fields(op).ok_or_else(bad_ref)?.first(), Some(Field::Ref)) { continue; }
        let reference = view.operands(at).try_reference().ok_or_else(bad_ref)?;
        let id = *ids.get(reference.index()).ok_or_else(bad_ref)?;
        match view.op(at).info().layout {
            Layout::Data(_) => *compact.data.get_mut(at).ok_or_else(bad_ref)? = id,
            Layout::Extra(_) => {
                let offset = *view.data.get(at).ok_or_else(bad_ref)?;
                *compact.extra.get_mut(crate::index(offset)).ok_or_else(bad_ref)? = id;
            }
            Layout::None => return Err(bad_ref()),
        }
    }
    for reloc in compact.data_relocs.iter_mut() {
        reloc.target = *ids.get(crate::index(reloc.target)).ok_or_else(bad_ref)?;
    }
    for operand in compact.asm_operands.iter_mut() {
        if matches!(AsmOperandKind::from_byte(operand.kind), Some(AsmOperandKind::Sym)) {
            operand.aux = *ids.get(crate::index(operand.aux)).ok_or_else(bad_ref)?;
        }
    }
    let verified = blaze_lir::verify_in(compact.view(), scratch).map_err(|err| {
        BootstrapError::Build(fmt_msg(format_args!("invalid reference remap for `{name}`: {err}"), alloc))
    })?;
    Ok(verified.to_verified_in(alloc))
}

/// Price small wrappers after eliminating ABI temporaries. Doing this
/// once at the ownership transfer keeps every caller from redoing the work.
pub(crate) fn prepare_inline_body<'a>(
    original: blaze_lir::Verified<'_>,
    traps: &[blaze_code::record::TrapSource],
    name: &str,
    arena: &mut blaze_own::HeapArena,
    bump: Bump<'a>,
    places: &mut [u32],
) -> Result<(blaze_lir::VerifiedFunc<Alloc<'a>>, &'a [blaze_code::record::TrapSource]), BootstrapError<'a>> {
    use blaze_lir::{Block, BlockKind, Op};
    use blaze_lir::func::Inline;

    let alloc = bump.alloc();
    arena.reset();
    let scratch = arena.alloc();
    let mut unchanged = || {
        let func = copy_reachable(original, places, name, scratch, alloc)?;
        Ok((func, &*bump.alloc_slice_copy(traps)))
    };
    let view = original.view();
    let inline = FnAttrs(view.head.attrs).inline();
    let limit = crate::index(blaze_lir::inline::InlinePolicy::default().max_callee_insts);
    // Keep eliminating ABI slots even when the hint alone would admit a
    // repeat. Slot-free hinted wrappers may still shrink by pruning guards.
    if view.len() <= blaze_lir::inline::TINY_INSTS || view.len() > limit
        || (view.slots.is_empty() && (inline == Inline::None || blaze_lir::inline::tiny_body(view)))
        || view.head.attrs & (FnAttrs::NAKED | FnAttrs::COLD | FnAttrs::NORETURN) != 0
        || inline == Inline::Never
        // Shape deduplication still needs to see every address taken.
        || !view.data_relocs.is_empty() || !view.asm_operands.is_empty()
        || view.ops.contains(&Op::FuncAddr.to_byte())
    {
        return unchanged();
    }
    // A cold bounds failure is ordinary control flow. Keep unwind edges
    // out of this pass, and track trap identities across CFG pruning.
    for index in 0..view.blocks() {
        let block = Block(u32::try_from(index).map_err(|_| BootstrapError::Build(fmt_msg(
            format_args!("block index overflow in {name}"), alloc,
        )))?);
        if !matches!(view.block_kind(block), BlockKind::Normal | BlockKind::Cold)
            || !matches!(view.op(view.terminator(block)),
                Op::Jump | Op::Br | Op::Switch | Op::Return | Op::Trap | Op::Unreachable)
        {
            return unchanged();
        }
    }
    let mut mapping = crate::codegen::TrapSources::new(scratch);
    let trap_error = |err| BootstrapError::Build(fmt_msg(
        format_args!("mapping traps in inline body `{name}`: {err}"), alloc,
    ));
    let bound = match mapping.bind(view, traps, arena.bump()).map_err(trap_error)? {
        Some((ops, data)) => blaze_lir::View { ops, data, ..view },
        None => view,
    };
    let mut compact = blaze_lir::simplify::simplify_linear(bound, scratch).map_err(|err| {
        BootstrapError::Build(fmt_msg(format_args!("simplifying inline body `{name}`: {err}"), alloc))
    })?;
    let sources = mapping.restore(&mut compact, scratch).map_err(trap_error)?;
    let verified = blaze_lir::verify_in(compact.view(), scratch).map_err(|err| {
        BootstrapError::Build(fmt_msg(format_args!("invalid simplified LIR for `{name}`: {err}"), alloc))
    })?;
    if compact.view().len() >= view.len() {
        return unchanged();
    }
    Ok((copy_reachable(verified, places, name, scratch, alloc)?, bump.alloc_slice_copy(&sources)))
}

#[cfg(test)]
#[test]
fn unused_place_before_relocation_and_asm_symbol_shifts_both_targets() {
    use blaze_lir::builder::{AsmOperand, AsmPiece, DataReloc, Param, RegKind, Variadic};
    use blaze_lir::func::{AsmOperandKind, Conv, RefKind};
    use blaze_lir::{BlockKind, Builder, Full, Ty};

    let arena = blaze_own::HeapArena::new();
    let mut b = Builder::<_, Full>::new_in(64, arena.alloc());
    let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::PTR)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let _ = b.reference(RefKind::Func, 0);
    let symbol = b.reference(RefKind::Func, 2);
    let target = b.reference(RefKind::Func, 1);
    let data = b.data(&[0; 8], 3, &[DataReloc { offset: 0, target, addend: 0 }]);
    let asm = b.asm_block(
        &[AsmPiece::Operand { index: 0, modifier: None }],
        &[AsmOperand { kind: AsmOperandKind::Sym, reg: "", reg_kind: RegKind::Reg, aux: symbol.0 }],
        0, "",
    );
    b.asm(asm, Ty::NONE, &[]);
    let ptr = b.data_addr(data);
    b.ret(&[ptr]);
    let raw = crate::must_ok(b.finish_verified(), "verify relocation body");
    let mut places = [0; 3];
    let prepared = prepare_inline_body(
        raw.verified(), &[], "relocs", &mut blaze_own::HeapArena::new(), arena.bump(), &mut places,
    );
    let (func, _) = crate::must_ok(prepared, "prepare relocation body for inlining");
    let view = func.view();
    assert_eq!(places, [u32::MAX, 0, 1]);
    assert_eq!(view.refs[crate::index(view.data_relocs[0].target)].place, 0);
    assert_eq!(view.refs[crate::index(view.asm_operands[0].aux)].place, 1);
    assert_eq!(RefKind::from_word(view.reference(view.operands(ptr.index()).reference()).kind), Some(RefKind::Data));
}

#[cfg(test)]
#[test]
fn dead_call_never_reaches_discovery_and_live_places_keep_fifo_order() {
    use blaze_lir::builder::{MemAttrs, Param, Variadic};
    use blaze_lir::func::{Conv, RefKind, SlotKind};
    use blaze_lir::{BlockKind, Builder, Flags, Full, IntCond, Op, Ty};

    let arena = blaze_own::HeapArena::new();
    let alloc = arena.alloc();
    let mut b = Builder::<_, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I8)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    let dead = b.create_block(BlockKind::Cold);
    let live = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let zero = b.iconst(Ty::I8, 0);
    let check = b.icmp(IntCond::Eq, zero, zero);
    b.br(Flags::NONE, check, (live, &[]), (dead, &[]));
    b.begin(dead);
    let gone = b.reference(RefKind::Func, 1);
    let result = b.call(Flags::NONE, gone, sig, &[]);
    b.ret(&[result]);
    b.begin(live);
    // RefId order differs from function place order, with an intervening static.
    let last = b.reference(RefKind::Func, 2);
    let _ = b.reference(RefKind::Static, 0);
    let first = b.reference(RefKind::Func, 0);
    let x = b.call(Flags::NONE, last, sig, &[]);
    let y = b.call(Flags::NONE, first, sig, &[]);
    let mut value = b.binary(Op::Add, Flags::NONE, x, y);
    let slot = b.slot(1, 0, SlotKind::Temp);
    let addr = b.slot_addr(slot);
    for _ in 0..16 {
        b.store(Flags::NONE, value, addr, 0, MemAttrs::aligned(0));
        value = b.load(Ty::I8, Flags::NONE, addr, 0, MemAttrs::aligned(0));
    }
    b.ret(&[value]);
    let raw = crate::must_ok(b.finish_verified(), "verify wrapper body");
    let mut seen = with alloc = alloc { Reachability::new(3) };
    let items = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(0) });
    let mut ground = PortableTys::new_in(alloc);
    let args = crate::must_ok(ground.intern_list(&[]), "intern empty arguments");
    let prepared = seen.prepare_edges(raw.verified(), &[], "wrapper", arena.bump(), 3, |seen, place| {
        let instance = Instance { item: ItemKey(10 + u128::from(crate::len64(place))), args };
        let key = seen.key(instance, ground.view(), alloc)?;
        seen.discover(&items, key, instance, alloc)
    });
    let (func, _) = crate::must_ok(prepared, "prepare wrapper edges");
    assert_eq!(seen.queue.len(), 2);
    assert_eq!(seen.queue[0].1.item, ItemKey(10));
    assert_eq!(seen.queue[1].1.item, ItemKey(12));
    assert_eq!(seen.refs.as_slice(), &[0, 1]);
    let view = func.view();
    let mut calls = (0..view.len()).filter(|&at| view.op(at) == Op::Call)
        .map(|at| view.reference(view.operands(at).reference()).place);
    assert_eq!(calls.next(), Some(1));
    assert_eq!(calls.next(), Some(0));
    assert_eq!(calls.next(), None);
    assert_eq!(view.refs.len(), 3);
    assert_eq!(RefKind::from_word(view.refs[1].kind), Some(RefKind::Static));
    assert_eq!(view.refs[1].place, 0);
}

impl<'s, 'a> Reachability<'s, 'a> {
    fn enqueue(
        &mut self,
        world: &BootstrapWorld<'_, 'a>,
        callee: Instance,
        ground: &mut PortableTys<'a>,
        callees: &Callees<'_>,
    ) -> Result<usize, BootstrapError<'a>> {
        self.scratch.reset();
        let resolved = callees.resolve(world, callee, ground, self.scratch.alloc()).map_err(|err| {
            let name = world.items.get(&callee.item).and_then(|info| info.name).unwrap_or("<anonymous>");
            BootstrapError::Build(fmt_msg(format_args!("callee resolution failed for {name}: {err}"), world.alloc))
        })?;
        let key = self.key(resolved, ground.view(), world.alloc)?;
        self.discover(&world.items, key, resolved, world.alloc)
    }

    fn finish_fn(
        &mut self,
        world: &BootstrapWorld<'_, 'a>,
        ground: &mut PortableTys<'a>,
        statics: &mut ReachedStatics<'_, 'a>,
        functions: &mut Buffer<'a, CompiledFn<'a>>,
        body: &LoweredBody<'_>,
        display_name: &'a str,
        export_c_name: Option<&'a str>,
    ) -> Result<(), BootstrapError<'a>> {
        self.finish_built(world, ground, statics, functions, &body.built, Edges::Pending(&body.callees),
            display_name, export_c_name)
    }

    fn finish_built<A: core::alloc::Allocator>(
        &mut self,
        world: &BootstrapWorld<'_, 'a>,
        ground: &mut PortableTys<'a>,
        statics: &mut ReachedStatics<'_, 'a>,
        functions: &mut Buffer<'a, CompiledFn<'a>>,
        built: &Built<A>,
        edges: Edges<'_, '_>,
        display_name: &'a str,
        export_c_name: Option<&'a str>,
    ) -> Result<(), BootstrapError<'a>> {
        let (func, traps) = self.prepare_edges(
            built.func.verified(), &built.traps, display_name, world.bump, built.refs.len(),
            |seen, place| {
                let callee = *built.refs.get(place).ok_or_else(|| BootstrapError::Build(fmt_msg(
                    format_args!("missing reference {place} in {display_name}"), world.alloc,
                )))?;
                match edges {
                    Edges::Pending(cache) => seen.enqueue(world, callee, ground, cache),
                    Edges::Selected(keys) => {
                        let key = *keys.get(place).ok_or_else(|| BootstrapError::Build(fmt_msg(
                            format_args!("missing worker edge {place} in {display_name}"), world.alloc,
                        )))?;
                        let existing = *seen.keys.entry(callee).or_insert(key);
                        if existing != key {
                            return Err(BootstrapError::Build(fmt_msg(
                                format_args!("conflicting worker edge {place} in {display_name}"), world.alloc,
                            )));
                        }
                        seen.discover(&world.items, key, callee, world.alloc)
                    }
                }
            },
        )?;
        for &item in built.statics.iter().chain(built.thread_locals.iter()) {
            statics.reach(world, item, world.alloc)?;
        }
        let &(key, _) = self.queue.get(self.current).ok_or_else(|| BootstrapError::Build(fmt_msg(
            format_args!("missing reachability row for {display_name}"), world.alloc,
        )))?;
        self.finish_local(functions, CompiledFn {
            symbol: Symbol(key.0.0),
            display_name,
            export_c_name,
            func,
            traps,
            statics: world.bump.alloc_slice_copy(&built.statics),
            thread_locals: world.bump.alloc_slice_copy(&built.thread_locals),
            vtables: world.bump.alloc_slice_copy(&built.vtables),
            foreign: &[],
        }, world.alloc)
    }

    fn prepare_edges(
        &mut self,
        original: blaze_lir::Verified<'_>,
        traps: &[blaze_code::record::TrapSource],
        name: &str,
        bump: Bump<'a>,
        count: usize,
        mut enqueue: impl FnMut(&mut Self, usize) -> Result<usize, BootstrapError<'a>>,
    ) -> Result<(blaze_lir::VerifiedFunc<Alloc<'a>>, &'a [blaze_code::record::TrapSource]), BootstrapError<'a>> {
        // Use the unpublished tail as the old-to-new map. It survives the
        // scratch reset in enqueue. Unchanged bodies keep every place.
        let start = self.refs.len();
        let overflow = || BootstrapError::Build(fmt_msg(
            format_args!("reference index overflow in {name}"), bump.alloc(),
        ));
        let size = start.checked_add(count).ok_or_else(overflow)?;
        with alloc = self.storage { self.refs.resize(size, 0); }
        let places = self.refs.get_mut(start..).ok_or_else(overflow)?;
        let prepared = prepare_inline_body(original, traps, name, &mut self.scratch, bump, places)?;
        let mut end = start;
        for index in start..self.refs.len() {
            if *self.refs.get(index).ok_or_else(overflow)? == u32::MAX { continue; }
            let row = enqueue(self, index - start)?;
            *self.refs.get_mut(end).ok_or_else(overflow)? = u32::try_from(row).map_err(|_| overflow())?;
            end += 1;
        }
        self.refs.truncate(end);
        Ok(prepared)
    }

    fn finish_local(
        &mut self, functions: &mut Buffer<'a, CompiledFn<'a>>, function: CompiledFn<'a>, alloc: Alloc<'a>,
    ) -> Result<(), BootstrapError<'a>> {
        let id = u32::try_from(functions.len()).map_err(|_| BootstrapError::Build(fmt_msg(
            format_args!("function index overflow for {}", function.display_name), alloc,
        )))?;
        with alloc = self.storage {
            self.ends.push(self.refs.len());
            self.bindings.push(Binding::Local(WorldFnId(id)));
        }
        functions.push(function);
        Ok(())
    }

    // A later static, table or FuncAddr can expose either address. Share
    // only lowering here. Keep both names and world rows for codegen's
    // complete escape scan and final alias decision.
    fn finish_pointer(&mut self, functions: &mut Buffer<'a, CompiledFn<'a>>, first: usize, alloc: Alloc<'a>)
        -> Result<(), BootstrapError<'a>>
    {
        let &(key, _) = self.queue.get(self.current).ok_or_else(|| BootstrapError::Build(fmt_msg(
            format_args!("missing reachability row for pointer template {first}"), alloc,
        )))?;
        let template = functions.get(first).ok_or_else(|| BootstrapError::Build(fmt_msg(
            format_args!("missing pointer template {first}"), alloc,
        )))?;
        let func = template.func.verified().to_verified_in(alloc);
        let display_name = template.display_name;
        self.finish_local(functions, CompiledFn {
            symbol: Symbol(key.0.0), display_name, export_c_name: None, func,
            traps: &[], statics: &[], thread_locals: &[], vtables: &[], foreign: &[],
        }, alloc)
    }

    fn compile_world(
        &self,
        front: &BootstrapWorld<'_, 'a>,
        functions: &mut [CompiledFn<'a>],
        outlines: &mut Outlines<'_, 'a>,
        scratch: Alloc<'_>,
    ) -> Result<CompiledWorldBuilder<Alloc<'a>>, BootstrapError<'a>> {
        let invalid = || BootstrapError::Build(fmt_msg(
            format_args!("invalid compiled function or edge index"), front.alloc,
        ));
        let mut world = CompiledWorldBuilder::new_in(front.alloc);
        let mut deps: Buffer<'_, WorldFnId> = Buffer::new_in(scratch);
        let mut foreign: Buffer<'_, (u32, &'a str)> = Buffer::new_in(scratch);
        let mut start = 0;
        for (row, &binding) in self.bindings.iter().enumerate() {
            let Binding::Local(id) = binding else { continue };
            let index = crate::index(id.0);
            let function = functions.get_mut(index).ok_or_else(invalid)?;
            let item = self.queue.get(row).ok_or_else(invalid)?.1.item;
            let owner = outlines.intern(front, &mut world, item)?;
            for pos in function.func.view().data_positions {
                outlines.intern(front, &mut world, ItemKey(pos.item_key()))?;
            }
            deps.clear();
            foreign.clear();
            let end = *self.ends.get(index).ok_or_else(invalid)?;
            let edges = self.refs.get(start..end).ok_or_else(invalid)?;
            for (place, &target) in edges.iter().enumerate() {
                match *self.bindings.get(crate::index(target)).ok_or_else(invalid)? {
                    Binding::Local(callee) => deps.push(callee),
                    Binding::Foreign(name) => {
                        let place = u32::try_from(place).map_err(|_| BootstrapError::Build(fmt_msg(
                            format_args!("function reference place overflow for {item:?}"), front.alloc,
                        )))?;
                        foreign.push((place, name));
                    }
                }
            }
            start = end;
            if !foreign.is_empty() {
                function.foreign = front.bump.alloc_slice_copy(&foreign);
            }
            // LIR already owns the verified body. Only its identity, scheduling
            // facts and local reference places belong in these columns.
            let checked = CheckedBodyRow {
                fn_item: owner.0, body_off: 0, body_len: 0, body_hash: 0,
                adt_start: 0, adt_len: 0, callee_start: 0, callee_len: 0,
                opaque_start: 0, opaque_len: 0, const_start: 0, const_len: 0,
            };
            let fn_id = world.push_checked_body(checked, &[], &[], &[], &[], &[])
                .map_err(BootstrapError::World)?;
            let air = AirRow {
                fn_id: fn_id.0,
                stage_flags: if function.traps.is_empty() { 0 } else { HAS_TRAPS },
                air_off: 0, air_len: 0, air_hash: 0, dep_start: 0, dep_len: 0,
            };
            world.push_air(air, &[], &deps).map_err(BootstrapError::World)?;
        }
        Ok(world)
    }
}

/// The ground table interns all type and argument indices, so references make
/// cheap worklist keys. The linked symbols use the stable, structural keys.
struct Tables<'s, 'a> {
    symbols: Map<VtableRef, Symbol, FixedState, Alloc<'a>>,
    pending: Buffer<'s, VtableRef>,
    // (static index, word index, resolved queue row) in traversal storage.
    fn_words: Buffer<'s, (usize, usize, usize)>,
}

impl<'s, 'a> Tables<'s, 'a> {
    fn new(alloc: Alloc<'a>, scratch: Alloc<'s>) -> Self {
        Self {
            symbols: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(16) }),
            pending: Buffer::new_in(scratch),
            fn_words: Buffer::new_in(scratch),
        }
    }

    fn reach(
        &mut self,
        table: VtableRef,
        world: &BootstrapWorld<'_, 'a>,
        ground: &mut PortableTys<'a>,
        alloc: Alloc<'a>,
        scratch: Alloc<'_>,
    ) -> Result<Symbol, BootstrapError<'a>> {
        use blaze_build::vtable::{AUTO_ONLY_PRINCIPAL, WITNESS_LAYOUT_PRINCIPAL, poly_witness_key, vtable_key};
        if let Some(&symbol) = self.symbols.get(&table) {
            return Ok(symbol);
        }
        let shape = if table.principal == AUTO_ONLY_PRINCIPAL || table.principal == WITNESS_LAYOUT_PRINCIPAL {
            item_symbol_id(table.principal)
        } else {
            world.object_trait(table.principal).ok_or_else(|| BootstrapError::Build(fmt_msg(
                format_args!("no object trait for {table:?}"), alloc,
            )))?.shape
        };
        let mut args = Buffer::new_in(scratch);
        args.extend_from_slice(ground.view().list(table.args).map_err(|e| {
            BootstrapError::Build(fmt_msg(format_args!("vtable arguments: {e:?}"), alloc))
        })?);
        let key = match table.slot_mask {
            Some(mask) => poly_witness_key(table.concrete, table.principal, &args, shape, mask, ground, scratch),
            None => vtable_key(table.concrete, table.principal, &args, shape, ground, scratch),
        }.map_err(|e| BootstrapError::Build(fmt_msg(format_args!("vtable key: {e:?}"), alloc)))?;
        let symbol = Symbol(key.0.0);
        self.symbols.insert(table, symbol);
        self.pending.push(table);
        Ok(symbol)
    }

    fn materialize(
        &mut self,
        table: VtableRef,
        datum: usize,
        world: &BootstrapWorld<'_, 'a>,
        ground: &mut PortableTys<'a>,
        layouts: &mut Layouts<Alloc<'a>>,
        seen: &mut Reachability<'_, 'a>,
        alloc: Alloc<'a>,
        scratch: Alloc<'_>,
    ) -> Result<CompiledStatic<'a>, BootstrapError<'a>> {
        use blaze_build::vtable::{Shape as ObjectShape, Vtable, VtableTarget};
        let facts = WorldLayoutFacts::new(world, scratch);
        let shape = ObjectShape::of(table.principal, |key| world.object_trait(key), scratch)
            .map_err(|e| BootstrapError::Build(fmt_msg(format_args!("vtable shape: {e:?}"), alloc)))?;
        let mut cx = blaze_build::layout::LayoutCx { ground, facts: &facts, scratch };
        let id = layouts.of(table.concrete, &mut cx)
            .map_err(|e| BootstrapError::Build(fmt_msg(format_args!("vtable layout: {e:?}"), alloc)))?;
        let layout = *layouts.get(id);
        let drop = match world.langs_by_name.get("drop_in_place") {
            Some(&item) => {
                let args = ground.intern_list(&[table.concrete]).map_err(|e| {
                    BootstrapError::Build(fmt_msg(format_args!("vtable drop arguments: {e:?}"), alloc))
                })?;
                Some(Instance { item, args })
            }
            None if world.lang_item_raw(LangItem::Drop).is_none() => None,
            None => return Err(BootstrapError::Build(fmt_msg(
                format_args!("missing drop_in_place for {table:?}"), alloc,
            ))),
        };
        let mut args = Buffer::new_in(scratch);
        args.extend_from_slice(ground.view().list(table.args).map_err(|e| {
            BootstrapError::Build(fmt_msg(format_args!("vtable arguments: {e:?}"), alloc))
        })?);
        let witness = table.slot_mask.map(|mask| (mask, layout));
        let built = Vtable::build(&shape, table.concrete, &args, layout.size, layout.align_bytes(),
            drop, witness, ground, &facts, scratch, scratch)
            .map_err(|e| BootstrapError::Build(fmt_msg(format_args!("building {table:?}: {e:?}"), alloc)))?;
        let mut words = Buffer::with_capacity_in(built.relocs.len(), alloc);
        let callees = Callees::new(scratch);
        for &(at, to) in built.relocs.iter() {
            let target = match to {
                VtableTarget::Super(super_table) => Some(Target {
                    space: Space::Vtable,
                    symbol: self.reach(super_table, world, ground, alloc, scratch)?,
                }),
                VtableTarget::Fn(f) | VtableTarget::ByValueShim(f) => {
                    let callee = if matches!(to, VtableTarget::ByValueShim(_)) {
                        let resolved = callees.resolve(world, f, ground, scratch)
                            .map_err(|e| BootstrapError::Build(fmt_msg(format_args!("vtable method: {e:?}"), alloc)))?;
                        blaze_build::vtable_shim_instance(resolved, ground)
                            .map_err(|e| BootstrapError::Build(fmt_msg(format_args!("vtable shim: {e:?}"), alloc)))?
                    } else {
                        f
                    };
                    let row = seen.enqueue(world, callee, ground, &callees)?;
                    self.fn_words.push((datum, words.len(), row));
                    None
                }
            };
            words.push(DataWord { at, target, addend: 0 });
        }
        let mut bytes = Buffer::with_capacity_in(built.bytes.len(), alloc);
        bytes.extend_from_slice(built.bytes.as_slice());
        Ok(CompiledStatic {
            item: table.principal,
            space: Space::Vtable,
            symbol: *self.symbols.get(&table).ok_or_else(|| BootstrapError::Build(fmt_msg(
                format_args!("missing symbol for {table:?}"), alloc,
            )))?,
            export_c_name: None,
            bytes,
            align: 8,
            mutable: false,
            words,
            outside: Buffer::new_in(alloc),
        })
    }
}

fn build_table_helper<'a, 's>(
    instance: Instance,
    world: &BootstrapWorld<'_, '_>,
    ground: &mut PortableTys<'_>,
    alloc: Alloc<'a>,
    scratch_bump: Bump<'s>,
) -> Result<Option<LoweredBody<'s>>, BootstrapError<'a>> {
    let scratch = scratch_bump.alloc();
    if let Some(tag) = blaze_build::vtable::VwtEnumTag::of(instance, ground.view()) {
        let built = tag.build(scratch).map_err(|e| BootstrapError::Build(fmt_msg(
            format_args!("witness enum tag: {e:?}"), alloc,
        )))?;
        return Ok(Some(LoweredBody { built, callees: Callees::new(scratch) }));
    }
    let Some(target) = blaze_build::vtable_shim_of(instance, ground.view()) else {
        return Ok(None);
    };
    let mut args = Buffer::new_in(scratch);
    let mut signature = Some(target.item);
    let mut list = target.args;
    if fn_trait_of_item(world, target.item).is_some() {
        let view = ground.view();
        let types = view.list(target.args).map_err(|err| BootstrapError::Build(fmt_msg(
            format_args!("vtable shim arguments: {err:?}"), alloc,
        )))?;
        let receiver = *types.first().ok_or_else(|| BootstrapError::Build(fmt_msg(
            format_args!("missing vtable shim receiver for {target:?}"), alloc,
        )))?;
        match view.node(receiver).map_err(|err| BootstrapError::Build(fmt_msg(
            format_args!("vtable shim receiver: {err:?}"), alloc,
        )))? {
            PNode::FnDef(item, params) => {
                signature = Some(item);
                list = params;
            }
            PNode::Closure { .. } | PNode::FnPtr(_, _) => signature = None,
            PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..)
                | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..)
                | PNode::Adt(..) | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..)
                | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..)
                | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => {}
        }
    }
    args.extend_from_slice(ground.view().list(list).map_err(|e| {
        BootstrapError::Build(fmt_msg(format_args!("vtable shim arguments: {e:?}"), alloc))
    })?);
    let sig = match signature {
        None => None,
        Some(item) => Some(world.fn_sig_view(item).ok_or_else(|| BootstrapError::Build(fmt_msg(
            format_args!("no vtable method signature for {item:?}"), alloc,
        )))?),
    };
    let pre_eval = Map::new(MapOpts { hasher: FixedState, alloc: scratch, capacity: Some(0) });
    let adts = BodyBuildAdts::new(world, target.item, None, &pre_eval, scratch_bump);
    let mut subst = Subst { args: &args, ground, scratch };
    let built = blaze_build::build_vtable_shim(target, sig.as_ref(), &mut subst, &adts, scratch)
        .map_err(|e| BootstrapError::Build(fmt_msg(format_args!("building vtable shim: {e:?}"), alloc)))?;
    Ok(Some(adts.finish(built)))
}
