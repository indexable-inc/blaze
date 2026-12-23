//! A fn's body, ready for the check loop (step 2's rest). ZIR lowers its text with macro calls
//! resolved by [`ScopedBy`], then `to_typeck` converts the body with its written
//! types built by [`Builder`] into the store's table. A head the builder needs first
//! ([`Why::Need`]) is made by [`Store::ensure`] and the body converted again, at most
//! [`MOST_ROUNDS`] times. Its [`BodyScope`]: the fn's module, its generic parameters (from its
//! signature) and the traits in scope there (the names library's `traits_in_scope`).
//!
//! Taken now: a free fn (an item with text of its own). A fn of a trait or an impl is a member,
//! with no item text in the names library: [`BodyError::NoText`] names it (its parent's generics
//! and `Self` are the next piece).
//!
//! The expansion's host refuses every outside read (`env!`, `cfg!`, `include!`, a proc macro):
//! the crate's environment and cfg reach a body at the switch; until then such a call is a
//! finding of the lowering, by its range.

use std::alloc::Global;
use std::boxed::Box;
use std::format;
use std::vec::Vec;

use blaze_expand::{ExpandCx, HostAsk, HostError, HostWhy, IncludeAs, Included, MacroDefinition, Place, PlaceOf, ProcCall, Produced, TokenStream};
use blaze_hash::cap::Set;
use blaze_id::ItemKey as LibKey;
use blaze_own::{Alloc, cap::Vec as CapVec};
use crate::guarded::OwnedVec;
use blaze_scope::body_macros::Prepares;
use blaze_surface::Range;
use blaze_typeck::zir::{ArgAt, ConstGapWhy, ConstTerm, LetLayer, LetPeel, Refused, TypeckBody, Types, to_typeck};
use blaze_typeck::{ExprId, ItemKey, Name, OwnTys, PTy, PortableTys};
use blaze_zir::body::by_name::{ByName, MacroNames, NoMacro, NotExpanded, PathAt, Resolved};
use blaze_zir::body::expand::MacroLookupError;
use blaze_zir::body::{TextAt, ZirBody, ZirBodyView, form as lf};

use super::check::{BodyScope, MOST_PROGRESS_ROUNDS, MOST_ROUNDS};
use super::const_words::identifiers;
use super::heads::{CrateCfg, FnHead, HeadError, Maps, Store, Want};
use super::keys::{Keys, MemberKind, Origin, checker_of};
use super::locals::{AnonMacroContext, Enclosing};
use super::scoped::ScopedBy;
use super::source::NamesSource;
use super::spell::Spelling;
use super::type_miss::TypeMiss;
use super::types::{Bounds, Builder, ContainerParamBound, Env, HeadsArity, ParamBound, SelfGiven, SelfTy, Why};
use crate::guarded::Covariant;
use crate::resolve::Paths;

/// One immutable D189 input per member generation. RecordHost requires all
/// file indices (including the root and files referenced by macro definitions).
/// Its expansion memo and the current-file callbacks remain worker-local.
#[derive(Default)]
pub struct CrateBodyScopes<'a> {
    files: std::sync::OnceLock<Result<ScopeFiles<'a>, &'static str>>,
    deps: std::sync::OnceLock<Result<ScopeDeps<'a>, &'static str>>,
}

struct ScopeFiles<'a>(&'a [&'a blaze_scope::resolve::SourceFile<'a>]);
struct ScopeDeps<'a>(&'a blaze_scope::resolve::BodyDeps<'a, 'a>);

// SAFETY: only the constructors below can publish these. All erased
// allocators point into the borrowed thread-safe SharedBump. The outlines and
// path index are immutable, and paths and texts are copied out of worker scratch.
unsafe impl Send for ScopeFiles<'_> {}
// SAFETY: shared borrows only, with no interior mutation in SourceFile.
unsafe impl Sync for ScopeFiles<'_> {}
// SAFETY: of_dep_records constructs only InPlace slots, never a lazy
// resolver or worker-local names. DepRecord borrows immutable verified
// bytes and, for lazy checks, an atomic verification bitmap.
unsafe impl Send for ScopeDeps<'_> {}
// SAFETY: the prefix map and slots are immutable after construction.
unsafe impl Sync for ScopeDeps<'_> {}

impl<'a> CrateBodyScopes<'a> {
    /// The reader supplies paths in world space and text from the current
    /// checkout. Neither borrow needs to outlive the initializing stretch.
    pub fn files<'s>(
        &self,
        arena: &'a blaze_mem::SharedBump,
        count: usize,
        edition: blaze_surface::Edition,
        shown_from: &str,
        read: impl FnMut(u32) -> Result<(&'s str, &'s str), &'static str>,
    ) -> Result<&'a [&'a blaze_scope::resolve::SourceFile<'a>], &'static str> {
        let result = self.files.get_or_init(|| {
            blaze_scope::resolve::record_files_from_text(
                count, edition, shown_from, blaze_own::Bump::of(arena), read,
            ).map(ScopeFiles)
        });
        result.as_ref().map(|files| files.0).map_err(|why| *why)
    }

    /// Read each dependency proof once, keeping the reader's original slots.
    pub fn dependencies(
        &self,
        arena: &'a blaze_mem::SharedBump,
        count: usize,
        mut proof: impl FnMut(usize) -> Result<blaze_scope::scope_record::Verified<'a>, &'static str>,
    ) -> Result<&'a blaze_scope::resolve::BodyDeps<'a, 'a>, &'static str> {
        let result = self.deps.get_or_init(|| {
            let bump = blaze_own::Bump::of(arena);
            let alloc = bump.alloc();
            with alloc = alloc {
                let mut records = Covariant::new(CapVec::with_capacity(count.saturating_sub(1).min(4096)), alloc);
                for index in 1..count {
                    records.push((index, blaze_scope::scope_record::DepRecord::open(proof(index)?)));
                }
                let deps = blaze_scope::resolve::BodyDeps::of_dep_records(&records, count, bump);
                Ok(ScopeDeps(bump.alloc_val(deps)))
            }
        });
        result.as_ref().map(|deps| deps.0).map_err(|why| *why)
    }
}

/// What a body's lowering did not take, by its range in the item's text (or past it, in an
/// expansion appended to it).
#[derive(Debug)]
pub enum BodyFinding {
    /// A macro call whose path names no macro the expander could run. Its path and why are
    /// rendered: the expander's finding borrows its frame, which ends with the lowering.
    /// `cause` is the typed why's variant chain (`Failed(Expand(Host`), what a census counts by.
    Macro { at: Range, path: Box<str, Global>, why: Box<str, Global>, cause: Box<str, Global> },
    /// A construct ZIR does not lower yet.
    Unhandled { syntax: blaze_zir::SyntaxKind, why: lf::Why, range: Range },
    /// An error the lowering found in the text.
    Diag { kind: lf::DiagKind, range: Range },
    /// An invalid effect bound written on a body-local function pointer.
    PointerRow { error: blaze_effects::MarkError, range: Range },
    /// The fn is turned off by a `cfg`.
    CfgOut,
}

/// A program error at a macro call. The caller's edition can forbid the macro, or the
/// macro itself can report a compile-time error. Preserve the expander's message at the
/// call site, e.g. "including `x.json`: no such file".
#[derive(Debug)]
pub struct CallError {
    /// The call's range in the item's text.
    pub at: Range,
    pub path: Box<str, Global>,
    pub why: Box<str, Global>,
}

/// Whether a body call's finding is a program error ([`CallError`]). Edition policy can
/// refuse a macro during scoped lookup or expansion. Builtins can report an included
/// file that is missing, not UTF-8 or does not lex (Rust's rules), or whose path leaves what
/// the crate may read (D60 as D111 amends it: "refused by its path and the rule", an error at
/// the call naming the path and D60, blaze-cli include_outside_tests.rs), `compile_error!`, an
/// unset `env!`. Every include failure is named (no `..`), so a new kind is decided. A rule
/// that did not match may be the expander's own gap: it stays a finding of a refused body.
pub fn call_error(why: &blaze_zir::body::by_name::NotExpanded<'_>) -> bool {
    use blaze_expand::{Diagnostic as D, ExpandError, IncludeFailure as I};
    use blaze_zir::body::by_name::{Failure, NotExpanded};
    matches!(
        why,
        NotExpanded::NoMacro(NoMacro::Names(MacroLookupError::Refused { category: super::scoped::FORBIDDEN_MACRO, .. }))
        | NotExpanded::Failed(Failure::Expand(ExpandError::MacrosForbiddenInBlazeEdition { .. }))
        | NotExpanded::Failed(Failure::Diagnostic {
            diagnostic: D::Include { why: I::Missing | I::NotUtf8 | I::DoesNotLex | I::Outside, .. } | D::CompileError { .. } | D::EnvNotDefined { .. },
            ..
        })
    )
}

/// Why a fn's body is not ready for the check loop.
#[derive(Debug)]
pub enum BodyError {
    /// The names library holds no text for the item (a member of a trait or an impl, a
    /// variant), or no crate for its key.
    NoText(LibKey),
    /// Its lowering needs cfg atoms, or refused malformed input without any atoms.
    Cfg(LibKey),
    /// Its generic parameters could not be read from its signature.
    Generics { item: LibKey, why: Why },
    /// Its lowering's record is malformed (a row, a range), or its text's marks are lost: `item`
    /// is the item whose text it is (a member's container, an anonymous constant's module),
    /// `owner` the checker key of the body asked (the member itself), so both are named.
    Record { item: LibKey, owner: ItemKey, why: Why },
    /// What its lowering did not take, in the order found: expander, then constructs, then
    /// errors.
    Lowered { item: LibKey, findings: Vec<BodyFinding, Global> },
    /// Every finding of its lowering is a macro call's OWN error ([`call_error`]): the
    /// program's errors at those calls, in the order found, never a refusal ("not checked").
    /// A lowering with any other finding is [`BodyError::Lowered`], these among its findings.
    Calls { item: LibKey, errors: Vec<CallError, Global> },
    /// `to_typeck` refused it; `why` is the type builder's reason when a written type did.
    Convert { item: LibKey, refused: Refused, why: Option<Why>, expanded_type: Option<Result<Box<str>, blaze_zir::body::TextAt>> },
    /// A head the body's types need could not be made.
    Head { item: LibKey, error: HeadError },
    /// Still needing heads after [`MOST_ROUNDS`] conversions.
    Rounds { item: LibKey, last: LibKey },
    /// The body's own type table (a copy of the records' table) could not be made.
    Table { item: LibKey, error: blaze_typeck::CheckError },
    /// An identifier pattern's name, asked at the fn's module ([`ModuleValues`]), names an item
    /// no outline holds.
    PatternName { item: LibKey, error: crate::resolve::ResolveError },
    /// The traits in scope at its module could not be read.
    Traits { item: LibKey, error: blaze_scope::names::PathError },
    /// A member fn whose head the store has not made (its container's head is made first).
    NoHead(ItemKey),
    /// A member fn with no body (a required trait method): nothing to check.
    NoBody(ItemKey),
    /// The constant `item` an array length of the body (or of a head it needs) names has no
    /// value: the evaluator's refusal.
    Const { item: LibKey, error: Box<super::consts::ConstFail, Global> },
    /// [`super::lower_made::lower_made`] made `need` and the lowering asked for it again at
    /// once (no progress), or met [`super::lower_made::MOST_MADE`] makes: `after` is how many
    /// heads and constants it had made for `item`.
    Made { item: LibKey, need: super::lower_made::Needed, after: u32 },
}

// A pooled body task can return this error through a failed constant evaluation.
const _: () = {
    const fn worker_error<T: Send + 'static>() {}
    worker_error::<BodyError>();
};

impl BodyError {
    /// Length needed by type conversion or by a head the body requested.
    pub fn need_const(&self) -> Option<LibKey> {
        if matches!(self, Self::Convert { refused: Refused::Bad(_) | Refused::Text(_), .. }) {
            return None;
        }
        if matches!(self, Self::Convert { refused: Refused::Check(error), .. } if super::consts::table_infrastructure(error)) {
            return None;
        }
        if let Self::Convert { why: Some(Why::NeedConst(key, _)), .. } = self {
            return Some(*key);
        }
        let Self::Head { error, .. } = self else { return None };
        error.need_const()
    }
}

impl core::fmt::Display for BodyError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            BodyError::Const { item, error } => write!(f, "constant {:?} required by this body: {error}", checker_of(*item)),
            BodyError::NoText(k) => write!(f, "fn {k:x}: the names library holds no text for it (a member of a trait or an impl is lowered by `lower_member`)"),
            BodyError::NoHead(k) => write!(f, "member fn {k:?}: its head is not in the store, and no want makes it (it is no fn or constant of a trait or impl whose head front2 made)"),
            BodyError::NoBody(k) => write!(f, "fn {k:?}: its text has no body (a required trait method, an intrinsic or a foreign fn)"),
            BodyError::Cfg(k) => write!(f, "fn {k:x}: lowering needs unanswered cfg atoms or found malformed input"),
            BodyError::Generics { item, why } => write!(f, "fn {item:x}: its generic parameters: {why:?}"),
            BodyError::Record { item, owner, why } => write!(f, "body {owner:?} (in the text of {item:x}): its lowered record: {why:?}"),
            BodyError::Lowered { item, findings } => {
                // One line: a refusal carried as text into another body's gap (an auto trait
                // of this fn's future: opaque_auto.rs) or a report's one-line row must still
                // name what was not taken (rule 19); a newline cut the findings off there.
                write!(f, "fn {item:x}: {} things its lowering did not take", findings.len())?;
                for (i, x) in findings.iter().enumerate() {
                    write!(f, "{} {x:?}", if i == 0 { ":" } else { ";" })?;
                }
                Ok(())
            }
            BodyError::Calls { item, errors } => {
                write!(f, "fn {item:x}: {} macro calls failed with their own error", errors.len())?;
                for e in errors {
                    write!(f, "\n  the call of `{}!`: {}", e.path, e.why)?;
                }
                Ok(())
            }
            BodyError::Convert { item, refused, why, expanded_type } => {
                write!(f, "fn {item:x}: to_typeck refused {refused:?}")?;
                if let Some(text) = expanded_type {
                    match text {
                        Ok(text) => write!(f, " in expanded type `{text}`")?,
                        Err(place) => write!(f, " in an expanded type whose source range cannot be read ({place:?})")?,
                    }
                }
                write!(f, " ({why:?})")
            }
            BodyError::Head { item, error } => write!(f, "fn {item:x}: {error}"),
            BodyError::Rounds { item, last } => write!(f, "fn {item:x}: still needs the head of {last:x} after {MOST_ROUNDS} conversions"),
            BodyError::Made { item, need, after } => write!(f, "fn {item:x}: still needs {need:?} after {after} makes (at most {})", super::lower_made::MOST_MADE),
            BodyError::Traits { item, error } => write!(f, "fn {item:x}: the traits in scope at its module: {error}"),
            BodyError::Table { item, error } => write!(f, "fn {item:x}: its own type table: {error:?}"),
            BodyError::PatternName { item, error } => write!(f, "fn {item:x}: an identifier pattern's name at its module: {error:?}"),
        }
    }
}

/// Why [`ModuleValues`] could not answer.
enum ValuesFail {
    Resolve(crate::resolve::ResolveError),
    Head(HeadError),
}

/// The module's answer for an identifier pattern of a body lowered in `module`
/// ([`blaze_zir::body::ValueNames`]): the name resolved as a one-segment value path written there,
/// through the same [`Resolver::path`] a body's paths take (its `use`s, globs and the
/// prelude), and a constructor's shape from its ADT's head in the store. The first failure is
/// kept and the lowering's `Need` turned into it.
struct ModuleValues<'n, 's, S> {
    names: S,
    module: LibKey,
    store: &'s mut Store<'n>,
    keys: &'s mut Keys,
    failed: Option<ValuesFail>,
    /// The body: its crate, its item (a member's: its container) and the text it is lowered
    /// from; and its blocks' modules, scanned at the first question a block's `use` raises
    /// ([`super::glob_uses::by_uses`]).
    krate: usize,
    item: LibKey,
    /// The body's checker key: a member is found by it (locals.rs `library_item_or_member`).
    owner: ItemKey,
    text: &'n str,
    blocks: Option<super::glob_uses::PatternBlocks<'static>>,
}

impl<'n, S: NamesSource<'n>> ModuleValues<'n, '_, S> {
    /// The shape of `adt`'s variant `index` (0 for a struct), its head made when not yet.
    fn shape(&mut self, adt: LibKey, index: u32, unit: blaze_zir::body::ValueName) -> Result<blaze_zir::body::ValueName, ValuesFail> {
        use blaze_zir::body::ValueName as V;
        use blaze_typeck::CtorKind;
        let k = checker_of(adt);
        if !self.store.adts.contains_key(&k) {
            self.store.ensure(self.names, self.keys, Want::Adt(adt)).map_err(ValuesFail::Head)?;
        }
        let ctor = self.store.adts.get(&k).and_then(|a| a.variants.as_slice().get(usize::try_from(index).ok()?)).map(|v| v.ctor);
        Ok(match ctor {
            Some(CtorKind::Unit) => unit,
            Some(CtorKind::Tuple) => V::TupleCtor,
            Some(CtorKind::Braces) | None => V::Nothing,
        })
    }
    /// Maps a resolved value target to the pattern lowering's [`blaze_zir::body::ValueName`], loading
    /// an ADT head if needed for unit vs tuple constructors.
    fn target_value_name(&mut self, target: crate::resolve::Target) -> blaze_zir::body::ValueName {
        use crate::resolve::Kind;
        use blaze_zir::body::ValueName as V;
        let answer = match target.kind {
            Kind::Const => Ok(V::Const),
            Kind::Static => Ok(V::Static),
            Kind::Struct if super::source::NamesSource::is_ctor(self.names, target.key) => self.shape(target.key, 0, V::UnitStruct),
            Kind::Variant { adt, index } => self.shape(adt, index, V::UnitVariant),
            Kind::Module | Kind::Fn | Kind::Struct | Kind::Enum | Kind::Union | Kind::Trait | Kind::TraitAlias | Kind::TypeAlias
            | Kind::Macro | Kind::Builtin(..) | Kind::WideInt { .. } | Kind::Other(..) => Ok(V::Nothing),
        };
        answer.unwrap_or_else(|fail| {
            self.failed = Some(fail);
            V::Need
        })
    }
}

impl<'n, S: NamesSource<'n>> blaze_zir::body::ValueNames for ModuleValues<'n, '_, S> {
    /// The name through the `use` items of the blocks around the pattern: a named import's
    /// path, or a glob import's (a glob from `E` makes `A` the variant `E::A`), read by
    /// [`super::glob_uses::by_uses`], where the rules are quoted; its shape as
    /// [`Self::value_name`] gives a module's. A refusal there is the body's, by its name.
    fn value_name_by_uses(&mut self, view: &ZirBodyView<'_>, name: &str, uses: &[blaze_zir::body::block_uses::BlockUse<'_>], locals: &[&str]) -> Option<blaze_zir::body::ValueName> {
        use blaze_zir::body::ValueName as V;
        if self.failed.is_some() {
            return Some(V::Need);
        }
        let (names, krate, item, owner, text) = (self.names, self.krate, self.item, self.owner, self.text);
        let planted = self.store.locals.planted();
        let alloc = self.store.work_alloc();
        let kept = &self.store.locals;
        let keys: &Keys = &*self.keys;
        let blocks = self.blocks.get_or_insert_with(|| super::glob_uses::PatternBlocks::of(names, kept, keys, krate, item, owner, text, alloc));
        let target = match super::glob_uses::by_uses(&Paths { names }, self.module, item, blocks, view, name, uses, locals, planted, alloc) {
            Ok(Some(target)) => target,
            Ok(None) => return None,
            Err(gap) => {
                self.failed = Some(ValuesFail::Head(HeadError::item(gap.item, Why::Unsupported(gap.form, gap.range))));
                return Some(V::Need);
            }
        };
        Some(self.target_value_name(target))
    }

    fn value_name(&mut self, name: &str) -> blaze_zir::body::ValueName {
        use super::locals::LocalKind;
        use crate::resolve::{Ns, ResolveError};
        use blaze_zir::body::ValueName as V;
        if self.failed.is_some() {
            return V::Need;
        }
        // A nested fn/const/static's own CST contains no enclosing block `use`s or local items,
        // so `block_uses::ask` falls through here for bare identifier patterns (e.g. `CurDir`
        // inside a nested `fn` under `use std::path::Component::{CurDir, Normal};`). Search
        // enclosing blocks (named `use`, glob `use`, local `const`/`static`/ctor/`fn`) before
        // falling back to `self.module`.
        if let Some((enclosing, scope)) = self.store.locals.head(self.owner).map(|h| (h.enclosing, h.scope)) {
            let alloc = self.store.work_alloc();
            let prefix = super::scope_table::value_prefix(
                &Paths { names: self.names },
                &self.store.locals,
                enclosing,
                self.module,
                Some(scope),
                name,
                true,
                Ns::Value,
                None,
                alloc,
            );
            enum Found<'n> {
                None,
                Target(crate::resolve::Target),
                Row(super::locals::Row<'n>),
                Gap(super::locals::LocalGap),
            }
            let found = match prefix {
                Err(gap) => Found::Gap(gap),
                Ok((_, Some(hit))) => Found::Target(hit.target),
                Ok((Some(row), None)) => Found::Row(row),
                Ok((None, None)) => Found::None,
            };
            match found {
                Found::Gap(gap) => {
                    self.failed = Some(ValuesFail::Head(HeadError::item(gap.item, Why::Unsupported(gap.form, gap.range))));
                    return V::Need;
                }
                Found::Target(target) => return self.target_value_name(target),
                Found::Row(row) => match row.kind {
                    LocalKind::Const => return V::Const,
                    LocalKind::Static => return V::Static,
                    LocalKind::Fn => return V::Nothing,
                    LocalKind::Struct => {
                        if let Some(m) = row.module {
                            match (Paths { names: self.names }).path(m, false, &[name], Ns::Value) {
                                Ok(t) if super::source::NamesSource::is_ctor(self.names, t.key) => {
                                    return self.target_value_name(t);
                                }
                                Ok(_) | Err(ResolveError::Path(_)) => {}
                                Err(e @ ResolveError::NoText { .. }) => {
                                    self.failed = Some(ValuesFail::Resolve(e));
                                    return V::Need;
                                }
                            }
                        }
                    }
                    LocalKind::Use => {
                        let resolved = match super::world_paths::expand_local_use(
                            self.names,
                            &self.store.locals,
                            enclosing,
                            self.module,
                            row,
                            &[],
                            alloc,
                        ) {
                            Err(gap) => Err(ValuesFail::Head(HeadError::item(gap.item, Why::Unsupported(gap.form, gap.range)))),
                            Ok(expanded) => match (Paths { names: self.names }).path_with(
                                expanded.module,
                                expanded.dollar,
                                expanded.abs,
                                &expanded.segments,
                                Ns::Value,
                            ) {
                                Ok(t) if usize::try_from(t.consumed) == Ok(expanded.segments.len()) => Ok(Some(t)),
                                Ok(_) | Err(ResolveError::Path(_)) => Ok(None),
                                Err(e @ ResolveError::NoText { .. }) => Err(ValuesFail::Resolve(e)),
                            },
                        };
                        match resolved {
                            Ok(Some(t)) => return self.target_value_name(t),
                            Ok(None) => return V::Nothing,
                            Err(fail) => {
                                self.failed = Some(fail);
                                return V::Need;
                            }
                        }
                    }
                    LocalKind::Enum | LocalKind::Union | LocalKind::Trait | LocalKind::TypeAlias | LocalKind::Impl | LocalKind::Mod
                    | LocalKind::ExternBlock | LocalKind::ExternCrate | LocalKind::MacroRules | LocalKind::MacroDef | LocalKind::Other => {}
                },
                Found::None => {}
            }
        }
        let target = match (Paths { names: self.names }).path(self.module, false, &[name], Ns::Value) {
            Ok(t) => t,
            // Nothing by that name: the pattern binds it.
            Err(ResolveError::Path(_)) => return V::Nothing,
            Err(e @ ResolveError::NoText { .. }) => {
                self.failed = Some(ValuesFail::Resolve(e));
                return V::Need;
            }
        };
        self.target_value_name(target)
    }
}

/// Default expressions have independent path and scope numbering. Keep their
/// lowering and the pattern-resolution answers needed by typeck's own lowering.
struct DefaultExpr<'n> {
    scope_owner: ItemKey,
    slot: usize,
    lowered: ZirBody<'static, 'n>,
}

struct PatternAnswers<'a> {
    values: &'a mut dyn blaze_zir::body::ValueNames,
    answers: &'a mut OwnedVec<'static, (Name, Option<blaze_zir::body::ValueName>)>,
}

impl blaze_zir::body::ValueNames for PatternAnswers<'_> {
    fn value_name(&mut self, name: &str) -> blaze_zir::body::ValueName {
        let answer = self.values.value_name(name);
        self.answers.push_in((Name::of(name), Some(answer)));
        answer
    }

    fn value_name_by_uses(
        &mut self, view: &ZirBodyView<'_>, name: &str,
        uses: &[blaze_zir::body::block_uses::BlockUse<'_>], locals: &[&str],
    ) -> Option<blaze_zir::body::ValueName> {
        let answer = self.values.value_name_by_uses(view, name, uses, locals);
        self.answers.push_in((Name::of(name), answer));
        answer
    }
}

struct Defaults<'n> {
    exprs: OwnedVec<'static, DefaultExpr<'n>>,
    answers: OwnedVec<'static, (Name, Option<blaze_zir::body::ValueName>)>,
}

struct ReplayPatterns<'a>(&'a [(Name, Option<blaze_zir::body::ValueName>)]);

impl blaze_zir::body::ValueNames for ReplayPatterns<'_> {
    fn value_name(&mut self, name: &str) -> blaze_zir::body::ValueName {
        let Some(((key, Some(answer)), rest)) = self.0.split_first() else { return blaze_zir::body::ValueName::Need };
        if *key != Name::of(name) {
            return blaze_zir::body::ValueName::Need;
        }
        self.0 = rest;
        *answer
    }

    fn value_name_by_uses(
        &mut self, _: &ZirBodyView<'_>, name: &str, _: &[blaze_zir::body::block_uses::BlockUse<'_>], _: &[&str],
    ) -> Option<blaze_zir::body::ValueName> {
        let Some(((key, answer), rest)) = self.0.split_first() else { return Some(blaze_zir::body::ValueName::Need) };
        if *key != Name::of(name) {
            return Some(blaze_zir::body::ValueName::Need);
        }
        self.0 = rest;
        *answer
    }
}

/// Typeck owns default checking and calls back once per checked slot. Its
/// anonymous bodies have independent name, path and type tables. Prepare
/// those sites with the same converter before entering the checker.
pub(super) fn check_defaults<'n, S: NamesSource<'n>>(
    r: &mut super::check::Records<'_, 'n, S>, owner: ItemKey, signature: &ZirBodyView<'_>, subst: Option<&[PTy]>,
    read_sites: &mut OwnedVec<'static, super::reads::Read>, reads: &mut OwnedVec<'static, (blaze_typeck::Question, u64)>,
) -> Result<Option<(blaze_typeck::Needs<'static>, Vec<super::world_items::Fill, Global>)>, super::check::CheckFail> {
    use super::check::CheckFail;
    use blaze_typeck::ParamDefaultError;
    let alloc = r.store.work_alloc();
    let names = r.names;
    let Some(head) = r.store.fns.get(&owner) else {
        return Err(CheckFail::Check { owner, error: blaze_typeck::CheckError::Unported("missing parameter default signature") });
    };
    let (item, module, text) = (head.lib, head.module, head.text);
    let fail = |why| CheckFail::Head { owner, error: HeadError::item(item, why) };
    let bad = |reason: &str| fail(Why::Program(reason.into(), Range::new(0, 0)));
    let Some(krate) = names.crate_of(module) else { return Err(bad("missing parameter default crate")) };
    let Some(atoms) = names.cfg_atoms(krate) else { return Err(bad("missing parameter default cfg")) };
    let Some(edition) = names.edition_of(krate) else { return Err(bad("missing parameter default edition")) };
    let package = edition::PackageEdition {
        syntax: match edition {
            blaze_surface::Edition::E2015 => edition::Edition::Edition2015,
            blaze_surface::Edition::E2018 => edition::Edition::Edition2018,
            blaze_surface::Edition::E2021 => edition::Edition::Edition2021,
            blaze_surface::Edition::E2024 => edition::Edition::Edition2024,
        },
        blaze: names.blaze_edition(krate),
    };
    let mut cfg = CrateCfg::of(names, krate, atoms).for_parser();
    let mut defaults = Defaults { exprs: OwnedVec::new_in(alloc), answers: OwnedVec::new_in(alloc) };
    let params = signature.fn_param_rows().ok_or_else(|| bad("missing parameter default rows"))?;
    let mut values = ModuleValues {
        names, module, store: r.store, keys: r.keys, failed: None, krate, item, owner, text, blocks: None,
    };
    for slot in 0..params.len {
        let index = params.start.checked_add(slot).ok_or_else(|| bad("parameter row overflow"))?;
        let Some(at) = signature.param_default(blaze_zir::body::RowIdx(index)) else { continue };
        let range = signature.item_relative(at).ok_or_else(|| bad("parameter default in an expansion"))?;
        let scope_owner = values.keys.member(owner, MemberKind::Anon, &format!("parameter default {slot}"))
            .map_err(|clash| CheckFail::Head { owner, error: HeadError::key(clash) })?;
        let mut patterns = PatternAnswers { values: &mut values, answers: &mut defaults.answers };
        let expr = blaze_zir::body::lower_anon_const_with_extensions(
            signature.item(), range, edition, package.default_extensions(), &mut cfg, &mut patterns, alloc,
        );
        match values.failed.take() {
            Some(ValuesFail::Resolve(error)) => return Err(fail(Why::Resolve(error, range))),
            Some(ValuesFail::Head(error)) => return Err(CheckFail::Head { owner, error }),
            None => {}
        }
        let lowered = expr.map_err(|need| CheckFail::Head { owner, error: HeadError::lowering(item, need.atoms.as_slice()) })?;
        let enclosing = Enclosing { owner: scope_owner, item, krate, module, text, marks: None };
        values.store.locals.keep(names, values.keys, enclosing, &lowered.view(), alloc)
            .map_err(|error| CheckFail::Head { owner, error })?;
        defaults.exprs.push_in(DefaultExpr { scope_owner, slot: blaze_own::blaze_int::idx(slot), lowered });
    }
    drop(values);
    let Some(first) = defaults.exprs.first() else { return Err(bad("missing declared parameter defaults")) };
    let default_scope = core::cell::Cell::new(first.scope_owner);
    let Some(head) = r.store.fns.get(&owner) else { return Err(bad("missing parameter default signature")) };
    let traits = names.traits_in_scope(module, alloc).map_err(|error| bad(&format!("parameter default traits: {error:?}")))?;
    let mut trait_keys = OwnedVec::new_in(alloc);
    for &key in traits.iter() {
        trait_keys.push_in(r.keys.item(key).map_err(|clash| CheckFail::Head { owner, error: HeadError::key(clash) })?);
    }
    trait_keys.sort_unstable();
    trait_keys.dedup();
    let mut tys = PortableTys::over(&r.store.tys, alloc).map_err(|error| CheckFail::Check { owner, error })?;
    let mut misses = OwnedVec::new_in(alloc);
    let mut region_needs = BodyNeeds::new(alloc);
    let mut head_needs = BodyNeeds::new(alloc);
    let mut types = BodyTypes {
        default_scope: Some(&default_scope),
        param_subst: subst,
        mark_alloc: alloc,
        builder: Builder {
            resolver: Paths { names: r.names }, heads: &r.store.maps, marks: None, owner: None,
            owner_key: None, macro_owner: item, expanded: None, expanded_marks: None,
        },
        env: Env {
            module, params: &head.params, bounds: Bounds::Done(&head.bounds), self_: head.self_,
            self_assoc: &head.self_assoc, anon: &[], consts: &head.consts,
            body: Some(super::block_type_uses::BodyScope { locals: &r.store.locals, owner: first.scope_owner, module, alloc }),
        },
        failed: None, expanded_type: None, text: signature.item(), misses: &mut misses,
        locals: &r.store.locals, owner, async_ret: None, legacy: &r.store.fns, self_given: SelfGiven::NONE,
        region_needs: &mut region_needs, region_need_const: None, head_needs: &mut head_needs, batch_needs: false,
    };
    let mut lowered = OwnedVec::new_in(alloc);
    for expr in &defaults.exprs {
        default_scope.set(expr.scope_owner);
        let converted = with alloc = alloc { to_typeck(&expr.lowered.view(), owner, &mut tys, &mut types) };
        let converted = converted.map_err(|error| match types.failed.take() {
            Some(why) => fail(why),
            None => bad(&format!("parameter default {}: {error:?}", expr.slot)),
        })?;
        if let Some(gap) = converted.const_gaps.first() {
            return Err(bad(&format!("parameter default {}: {gap:?}", expr.slot)));
        }
        lowered.push_in(converted);
    }
    if let Some(why) = types.region_need_const.take() {
        return Err(fail(why));
    }
    if let Some(&item) = types.region_needs.order.first() {
        return Err(fail(Why::Need(item)));
    }
    if !types.misses.is_empty() {
        return Err(bad("unresolved written type in parameter default"));
    }
    let mut sites = OwnedVec::new_in(alloc);
    for (expr, converted) in defaults.exprs.iter().zip(lowered.iter()) {
        let spell = Spelling::of_in_typed(&expr.lowered.view(), alloc, item).map_err(fail)?;
        let blocks = super::block_traits::of(names, &r.store.locals, expr.scope_owner, module, krate, &trait_keys, alloc);
        sites.push_in(super::spell::DefaultSite {
            scope_owner: expr.scope_owner, blocks,
            spell, marks: &converted.path_marks, namespaces: &converted.path_ns,
        });
    }
    default_scope.set(first.scope_owner);
    let active = core::sync::atomic::AtomicUsize::new(0);
    let spell = Spelling::defaults(&active, &sites);
    let blocks = super::block_traits::BlockTraits::module(alloc);
    let scope = BodyScope {
        owner, module, params: &head.params, self_: &head.self_, spell: &spell, traits: &trait_keys,
        blocks: &blocks, path_marks: &[], path_ns: &[],
    };
    let world = super::check::world_at(r, &scope);
    let mut values = ReplayPatterns(&defaults.answers);
    let mut checked = OwnedVec::new_in(alloc);
    let result = with alloc = alloc {
        blaze_typeck::named_args::check_zir_param_defaults_with_reads(
            signature, owner, package, &world, &mut cfg, &mut values, &mut tys, &mut types,
            |slot, list| {
                checked.push_in((slot, list));
                if let Some(next) = sites.as_slice().get(checked.len()) {
                    default_scope.set(next.scope_owner);
                }
                active.store(checked.len(), core::sync::atomic::Ordering::Relaxed);
            },
        )
    }.map(|flags| Covariant::new(flags, alloc));
    let gaps = world.gaps.into_inner();
    if !gaps.is_empty() {
        return Err(CheckFail::Gap { owner, gaps });
    }
    let flags = match result {
        Err(ParamDefaultError::Need(mut needs)) => {
            // The executable check must not prefetch in the caller's scope.
            let shared = |q: &blaze_typeck::Question| !super::reads::declaration_only(q);
            needs.questions.retain(shared);
            needs.missing.retain(shared);
            needs.first = needs.first.filter(shared).or_else(|| needs.missing.first().copied());
            return Ok(Some((needs, world.fills.into_inner())));
        }
        Err(ParamDefaultError::Lower(error)) => return Err(bad(&format!("lowering parameter default: {error:?}"))),
        Err(ParamDefaultError::Invalid { slot, checked }) => {
            let diags = checked.diags.iter().map(|d| {
                (d.code, d.at, format!("parameter default {slot}: {:?}", d.code).into_boxed_str())
            }).collect();
            return Err(super::check::said(r, owner, diags, alloc));
        }
        Ok(flags) => flags,
    };
    if !values.0.is_empty() || checked.len() != defaults.exprs.len()
        || head.param_defaults.as_slice().get(..flags.len()) != Some(flags.as_slice())
        || head.param_defaults.iter().skip(flags.len()).any(|flag| *flag)
    {
        return Err(bad("parameter default flags disagree with the declaration"));
    }
    for (((slot, list), expr), converted) in checked.iter().zip(defaults.exprs.iter()).zip(lowered.iter()) {
        if *slot != expr.slot {
            return Err(bad("parameter default slot disagrees with the declaration"));
        }
        let mut questions = OwnedVec::new_in(alloc);
        let mut answers = OwnedVec::new_in(alloc);
        for (&q, &hash) in list.questions().iter().zip(list.rows.column::<1>()) {
            if super::reads::declaration_only(&q) {
                questions.push_in(q);
                answers.push_in(hash);
            } else {
                reads.push_in((q, hash));
            }
        }
        if !questions.is_empty() {
            let buckets = match r.buckets.as_ref() {
                Some(b) => {
                    let seen = super::buckets::Seen::of_checked_body(names, module)
                        .map_err(|error| bad(&format!("parameter default {slot}: {error:?}")))?;
                    Some((b, seen))
                }
                None => None,
            };
            let rows = super::reads::facts_with_buckets(
                &questions, Some(&answers), checker_of(module), &converted.paths, &converted.segments, buckets, alloc,
            ).map_err(|error| bad(&format!("parameter default {slot}: {error:?}")))?;
            read_sites.extend_in(rows.iter().map(|&row| super::reads::at_default(owner, *slot, row)));
        }
    }
    Ok(None)
}

/// A fn's body converted for the checker, its types in the store's table.
pub struct Body<'n> {
    pub item: LibKey,
    pub owner: ItemKey,
    pub module: LibKey,
    /// The body's lowering: its view spells the body's names ([`Spelling::of`]).
    pub lowered: ZirBody<'static, 'n>,
    pub typeck: blaze_typeck::zir::Guarded<'static, TypeckBody>,
    /// Original expression IDs for checked calls and executable call lookups.
    pub(super) call_plans: Option<blaze_own::Box<super::borrows::CallArguments<'static>, Alloc<'static>>>,
    /// The body's own types (closures, futures, holes, written types the records' table
    /// lacked), numbered after the records' table (`Store::tys`) as it stood when the body was
    /// lowered: read with it, `tys.view(&store.tys)`. A record is answered from `Store::tys`
    /// alone, which never holds a body's type, whatever bodies were checked before.
    pub tys: OwnTys<'static>,
    pub params: OwnedVec<'static, (Name, u32)>,
    pub self_: SelfTy,
    /// The traits in scope at `module`, checker keys, sorted.
    pub traits: OwnedVec<'static, ItemKey>,
    /// The traits in scope at each block whose list is not `traits`: the blocks' `use`s
    /// ([`super::block_traits`]).
    pub blocks: super::block_traits::BlockTraits,
    /// Each written type that names nothing (E0412, [`TypeMiss`]): converted as the error type,
    /// reported by the check beside its own findings (front2 check.rs `check_rounds_as`).
    pub type_misses: OwnedVec<'static, TypeMiss>,
    /// Rewritten item text produced by comptime `inline for` unrolling (`None` for ordinary bodies).
    pub expanded_text: Option<&'n str>,
    /// Original generic owner and concrete ground arguments for a monomorphized `inline for`
    /// specialization (`None` for ordinary bodies).
    pub param_subst: Option<(ItemKey, OwnedVec<'static, PTy>)>,
}

impl<'n> Body<'n> {
    /// The scope the check loop resolves the body's paths in; `spell` is
    /// `Spelling::of(&self.lowered.view())`.
    pub fn scope<'s>(&'s self, spell: &'s Spelling<'s>) -> BodyScope<'s> {
        BodyScope {
            owner: self.owner,
            module: self.module,
            params: &self.params,
            self_: &self.self_,
            spell,
            traits: &self.traits,
            blocks: &self.blocks,
            path_marks: &self.typeck.path_marks,
            path_ns: &self.typeck.path_ns,
        }
    }
}

/// ZIR's cfg-aware BodyCx forwards the edition but has no library lookup.
/// Carry the defining crate's permission on the definition across that boundary.
struct BodyMacros<M, L> {
    scope: M,
    library: L,
}

impl<'d, M: MacroNames<'d>, L: Fn(blaze_id::CrateItemKey) -> bool> MacroNames<'d> for BodyMacros<M, L> {
    fn resolve<'a>(&self, path: &str, at: PathAt, kind: blaze_expand::ProcKind, alloc: Alloc<'a>) -> Result<Resolved<'d, 'a>, NoMacro<'a>>
    where
        'd: 'a,
    {
        match self.scope.resolve(path, at, kind, alloc)? {
            Resolved::Def(def) => {
                let library = (self.library)(def.at().site.krate);
                Ok(Resolved::Def(def.with_library_macro(library)))
            }
            kept @ (Resolved::Prepared(_) | Resolved::Failed { .. }) => Ok(kept),
        }
    }

    fn local_site(&self) -> Option<blaze_expand::DefSite> {
        self.scope.local_site()
    }

    fn expansion_block(&self, expansions: blaze_zir::body::Expansions<'_>, call: Range) -> Result<Option<LibKey>, &'static str> {
        self.scope.expansion_block(expansions, call)
    }
}

/// Keep the resolver and its expansion buffers local to one lowering. Only
/// the lowered record and owned diagnostics survive the resolver borrow.
pub(super) fn with_expander<'d: 'a, 'a, C: ExpandCx, R, E>(
    names: &'d dyn MacroNames<'d>,
    host: C,
    alloc: Alloc<'a>,
    lower: impl FnOnce(&mut ByName<'d, 'a, C>) -> Result<R, E>,
) -> Result<R, E> {
    let mut expand = ByName::with_names(names, host, alloc);
    lower(&mut expand)
}

/// Signature expansion knows the caller's edition but refuses all host reads.
pub(super) struct NoHost(pub(super) Option<edition::BlazeEdition>);

fn refused(ask: HostAsk) -> HostError {
    HostError { ask, why: HostWhy::Refused }
}

impl ExpandCx for NoHost {
    fn blaze_edition(&self) -> Option<edition::BlazeEdition> {
        self.0
    }

    fn allows_library_macros(&self, _: blaze_id::CrateItemKey) -> bool {
        // Signature expansion supplies no graph. Only a marked definition can opt in.
        false
    }

    fn env(&self, _: &str) -> Result<Option<&str>, HostError> {
        Err(refused(HostAsk::Env))
    }

    fn cfg(&self, _: &TokenStream<'_>) -> Result<bool, HostError> {
        Err(refused(HostAsk::Cfg))
    }

    fn include(&self, _: &str, _: IncludeAs) -> Result<Included<'_>, HostError> {
        Err(refused(HostAsk::Include))
    }

    fn place(&self, _: PlaceOf) -> Result<Place<'_>, HostError> {
        Err(refused(HostAsk::Place))
    }

    fn run_proc_macro<'a>(&self, _: &MacroDefinition<'_>, _: ProcCall<'_>, _: Alloc<'a>) -> Result<Produced<'a>, HostError> {
        Err(refused(HostAsk::ProcMacro))
    }
}

/// Keep first-request order for diagnostics and dependency reads. Only wide batches
/// need a separate membership index, which is never iterated.
struct BodyNeeds {
    order: Covariant<'static, CapVec<LibKey>>,
    index: Covariant<'static, Set<LibKey>>,
}

impl BodyNeeds {
    fn new(alloc: Alloc<'static>) -> Self {
        Self { order: Covariant::new(CapVec::new(), alloc), index: Covariant::new(Set::new(), alloc) }
    }

    fn clear(&mut self) {
        self.order.clear();
        self.index.clear();
    }

    fn insert(&mut self, key: LibKey) -> bool {
        let alloc = self.order.get().1;
        let added = if self.index.is_empty() {
            !self.order.contains(&key)
        } else {
            with alloc = alloc { self.index.insert(key) }
        };
        if added {
            with alloc = alloc {
                self.order.push(key);
                if self.order.len() == 17 {
                    for &old in self.order.iter() {
                        self.index.insert(old);
                    }
                }
            }
        }
        added
    }
}

/// A body's written types: built by [`Builder`] where its fn's names hold; the builder's
/// reason kept, since `to_typeck`'s refusal has no room for it.
struct BodyTypes<'b, S> {
    default_scope: Option<&'b core::cell::Cell<ItemKey>>,
    param_subst: Option<&'b [PTy]>,
    builder: Builder<'b, Maps, S>,
    /// The check's allocator. A constant request survives this lowering round.
    mark_alloc: Alloc<'static>,
    env: Env<'b>,
    failed: Option<Why>,
    /// The expanded spelling for a refusal whose item-relative range points to the call.
    expanded_type: Option<blaze_zir::body::BodyRange>,
    /// The item's text, which a written type's range is relative to: a [`TypeMiss`] reads its
    /// path there.
    text: &'b str,
    /// Each written type that names nothing (E0412), converted as the error type so the rest of
    /// the body is checked.
    misses: &'b mut OwnedVec<'static, TypeMiss>,
    /// The items declared in bodies, and whose body this is: a path through a type alias is
    /// expanded only where no item of the body takes its first segment
    /// ([`super::world_paths::AliasPaths`]).
    locals: &'b super::locals::Locals<'b>,
    owner: ItemKey,
    /// An `async fn`'s written return type (its id in the body's view) and the type its head
    /// made of it in return position ([`super::async_output`]): the coroutine's output
    /// `to_typeck` reads, never lowered again in the body's env (which has no return opaques).
    /// A denied signature without a Future projection has no output type.
    async_ret: Option<(lf::TypeId, Option<PTy>)>,
    /// The fn heads made so far (`Store::fns`): a callee's `#[rustc_legacy_const_generics]`
    /// positions ([`Types::legacy_term`]).
    legacy: &'b dyn LegacyPositions,
    /// Enclosing container `Self` regions, impl trait regions, and container + fn parameter bounds
    /// handed to `RegionSink::set_given` when laying closure parameter annotations (`&Self`, `P::Cx`).
    self_given: SelfGiven<'b>,
    /// Heads requested via `Why::Need` by [`Self::closure_param_regions`]'s `Builder::ty_regions`
    /// (e.g. a type named inside an omitted defaulted type argument whose pre-built `PTy` let
    /// `BodyTypes::ty` succeed on a seeded `Head::Adt` without loading that head). Ensured by
    /// `lower_at` before accepting the round so `closure_param_regions` never silently drops
    /// shared elided regions.
    region_needs: &'b mut BodyNeeds,
    /// A const evaluation (`Why::NeedConst`) requested by [`Self::closure_param_regions`].
    region_need_const: Option<Why>,
    /// Heads requested via `Why::Need` by [`Self::ty`] during a round that can ensure heads
    /// (`batch_needs == true`): collected across the whole body in one pass instead of aborting
    /// at the first missing head (so large generated bodies naming hundreds of distinct types,
    /// like `syntax/tests/view/accessors.rs::check`, convert in ~2 rounds instead of O(N) rounds).
    head_needs: &'b mut BodyNeeds,
    /// Whether [`Self::ty`] may record `Why::Need` in `head_needs` and continue scanning the body.
    /// False on `lower_again` (`into.is_some()`), where missing heads cannot be added to the table.
    batch_needs: bool,
}

/// A fn's `#[rustc_legacy_const_generics(..)]` positions, by its key: what
/// [`BodyTypes::legacy_term`](Types::legacy_term) reads of the fn heads made so far, as a
/// trait object so the body's types need no lifetime of the heads' texts.
trait LegacyPositions {
    /// The positions as written (heads.rs `FnHead::legacy_const_generics`, empty for a fn
    /// without the attribute); `None` while the fn's head is not made.
    fn legacy_positions(&self, item: ItemKey) -> Option<&[u32]>;
}

impl LegacyPositions for super::rows::Rows<ItemKey, FnHead<'_>, Alloc<'static>> {
    fn legacy_positions(&self, item: ItemKey) -> Option<&[u32]> {
        self.get(&item).map(|head| head.legacy_const_generics.as_slice())
    }
}

impl<'b, S> BodyTypes<'b, S> {
    // Default expressions have their own block numbering on both conversion passes.
    // Keep the function as the owner of the signature and generic parameters.
    fn scope_owner(&self) -> ItemKey {
        self.default_scope.map_or(self.owner, core::cell::Cell::get)
    }

    fn scope_env(&self) -> Env<'b> {
        let mut env = self.env;
        if let Some(body) = &mut env.body {
            body.owner = self.scope_owner();
        }
        env
    }
}

impl<'n, S: NamesSource<'n>> Types for BodyTypes<'_, S> {
    fn ty(&mut self, view: &ZirBodyView<'_>, t: lf::TypeId, tys: &mut PortableTys<'_>) -> Result<PTy, Refused> {
        if let Some((at, out)) = self.async_ret {
            if at == t {
                return match out {
                    Some(output) => self.instantiate(output, tys),
                    None => tys.intern(blaze_typeck::PNode::Error).map_err(Refused::from),
                };
            }
        }
        let range = view.type_range(t)?;
        let mut env = self.scope_env();
        // A const expression or type macro that the builder reads as text still needs
        // the block containing that text. Only the item's own bytes index this table.
        // Each written path, including every path inside an expansion, has its own scope.
        if let Some(r) = view.item_relative(range) {
            if let Some(body) = self.locals.body(self.scope_owner()) {
                if let Some(block) = body.blocks.iter().rev().find(|b| b.open <= r.start && r.start < b.close) {
                    env.module = block.module;
                }
            }
        }
        match self.builder.ty(tys, &env, view, t) {
            Ok(ty) => self.instantiate(ty, tys),
            Err(Why::Need(k)) if self.batch_needs => {
                self.head_needs.insert(k);
                tys.intern(blaze_typeck::PNode::Error).map_err(Refused::from)
            }
            Err(why) => {
                // A type the body's module does not resolve, in a body with a glob import in
                // a block: the name may be the glob's to give, which the type builder (it
                // reads at one module) does not ask. Refused by that name, never as a
                // program that names nothing (super::glob_uses, "Owed").
                let why = match why {
                    Why::Resolve(_, r) if super::glob_uses::any_glob(self.locals, self.scope_owner()) => Why::Unsupported(super::glob_uses::TYPE_THROUGH_GLOB, r),
                    why => why,
                };
                // A path the names library decided names nothing: the program's E0412, the type
                // the error type, the body checked for everything else (type_miss.rs).
                if let Why::Resolve(crate::resolve::ResolveError::Path(e), r) = &why {
                    let names = self.builder.resolver.names;
                    let miss = if range.in_expansion() {
                        // A bare type name has exactly one segment and no children whose
                        // lookup could have failed. Its spelling is in the expansion, while
                        // the diagnostic belongs on the invocation that produced it.
                        'bare: {
                            let lf::TypeRef::Path(p) = view.ty(t)? else { break 'bare None };
                            let [segment] = view.segments(view.path(p)?)? else { break 'bare None };
                            let lf::Segment { kind: lf::SegKind::Ident, has_args: false, name: Some(n), .. } = lf::Segment::decode(*segment)? else {
                                break 'bare None;
                            };
                            let name = view.name_text(n)?;
                            let Ok(len) = u32::try_from(name.len()) else { break 'bare None };
                            TypeMiss::of(names, name, *e, Range::new(0, len), tys.alloc()).map(|miss| TypeMiss { at: *r, ..miss })
                        }
                    } else {
                        TypeMiss::of(names, self.text, *e, *r, tys.alloc())
                    };
                    if let Some(miss) = miss {
                        self.misses.push_in(miss);
                        return tys.intern(blaze_typeck::PNode::Error).map_err(Refused::from);
                    }
                }
                if range.in_expansion() && !matches!(why, Why::Need(_) | Why::NeedConst(..)) {
                    self.expanded_type = Some(range);
                }
                self.failed = Some(why);
                Err(Refused::Form { what: "a written type", range: view.site(range)? })
            }
        }
    }

    /// `[x; N]`'s length, as a written array type's ([`Builder::array_len`]): a literal, or a
    /// constant item's value once evaluated ([`Why::NeedConst`] until then).
    fn repeat_len(&mut self, view: &ZirBodyView<'_>, len: ExprId) -> Result<u64, Refused> {
        let at = view.expr_range(len)?;
        let range = view.site(at)?;
        let text = view.text_at(at)?.trim();
        self.builder.array_len(&self.scope_env(), text, range, self.mark_alloc).map_err(|why| {
            self.failed = Some(why);
            Refused::Form { what: "an array repeat length", range }
        })
    }

    /// A const argument that is no literal, read by the one home for written constants
    /// ([`Builder::const_term`]: `{ e }` as `e`, a const parameter, a constant item's value;
    /// its type left to the checker, which takes the parameter's), except a path to an enum's
    /// variant (`{ AtomicOrdering::SeqCst }`, `adt_const_params`), which is that variant's
    /// value ([`PortableTys::variant_value`]). OWED: a variant of a generic enum, or one with
    /// fields, is taken as a unit variant of a plain enum; the checker's equality with the
    /// parameter's type is what refuses it.
    fn const_arg(&mut self, view: &ZirBodyView<'_>, c: lf::ConstIdx, tys: &mut PortableTys<'_>) -> Result<PTy, Refused> {
        self.const_arg_in(view, c, tys, None, None)
    }

    fn method_const_term(&mut self, view: &ZirBodyView<'_>, c: lf::ConstIdx, scope: lf::ScopeId, tys: &mut PortableTys<'_>) -> Result<ConstTerm, Refused> {
        let made = self.const_arg_in(view, c, tys, None, Some(scope));
        self.arg_term(made, view, c, None)
    }

    /// [`Types::const_term`], typed by the parameter the argument fills when the path's item
    /// is known ([`BodyTypes::arg_param`]): the Reference, "Constant evaluation", "Const
    /// context": a const generic argument is a const context, so `enc_16lsd::<{
    /// U128_MAX_DEC_N - 16 }>(..)` (the pinned core, library/core/src/fmt/num.rs, `impl
    /// u128`'s `_fmt_inner`) is an anonymous constant of `OFFSET`'s type `usize`, evaluated
    /// once, where the checker's hole took any value. A parameter whose type is not known
    /// here (a method's, an associated fn's, a path a block of the body may name) is the
    /// checker's, as before.
    fn const_term_at(&mut self, view: &ZirBodyView<'_>, c: lf::ConstIdx, at: ArgAt, tys: &mut PortableTys<'_>) -> Result<ConstTerm, Refused> {
        let range = view.site(view.const_range(c)?)?;
        let made = match self.arg_param(view, at) {
            Ok(want) => {
                let scope = view.path(at.path)?.scope;
                self.const_arg_in(view, c, tys, want, scope)
            }
            Err(why) => {
                self.failed = Some(why);
                Err(Refused::Form { what: "a const argument", range })
            }
        };
        self.arg_term(made, view, c, Some(at))
    }

    /// A call argument at a `#[rustc_legacy_const_generics]` position, written as an
    /// expression: rustc (compiler/rustc_ast_lowering/src/expr.rs `lower_legacy_const_generics`)
    /// makes it the fn's next own const generic argument, an anonymous constant, so
    /// `vshrq_n_u32(v, 32 - 12)` is `vshrq_n_u32::<{ 32 - 12 }>(v)` (chacha20 0.10.2's neon
    /// `rotate_left!`, t1545). Valued by the one home for written constants
    /// ([`BodyTypes::const_text_in`]) at the declared type of that parameter: the `j`th
    /// listed position fills own const parameter `j` (the attribute's check admits only const
    /// generics on such a fn: blaze-diagnostics checks/attrs/check.rs). A callee this does not
    /// resolve to a fn with that position listed is `None`, and the checker refuses the
    /// argument by name (blaze-typeck rules/legacy_const.rs).
    fn legacy_term(&mut self, view: &ZirBodyView<'_>, path: blaze_typeck::PathIdx, position: u32, arg: ExprId, tys: &mut PortableTys<'_>) -> Result<Option<ConstTerm>, Refused> {
        let at = view.expr_range(arg)?;
        let range = view.site(at)?;
        let callee = match self.legacy_callee(view, path) {
            Ok(Some(callee)) => callee,
            Ok(None) => return Ok(None),
            Err(why) => {
                self.failed = Some(why);
                return Err(Refused::Form { what: "the callee of a call with a legacy const generic argument", range });
            }
        };
        let callee_key = checker_of(callee);
        if callee_key != self.owner {
            // `#[rustc_legacy_const_generics(..)]` lives in `FnHead::legacy_const_generics`
            // (head_record v6): record the callee's `Head` cell so adding, removing, or editing
            // the attribute invalidates this caller while body-only edits to `callee` never do
            // (rule 21, rule 77).
            self.builder.resolver.names.impls_read(super::tables::recorder::TableRead::Head {
                item: callee_key.0.to_be_bytes(),
                part: 0,
            });
        }
        let Some(positions) = self.legacy.legacy_positions(callee_key) else {
            // The head is not made. Making it costs this body a whole conversion round (and
            // the seeded path cannot add one), so it is asked for only when the callee's outer
            // attributes write the attribute at all: a fn whose outer attributes do not has no
            // listed position, and its argument is an ordinary value. Reading through
            // `seeded_text_of` avoids recording a coarse `TableRead::Text` on `callee`; the
            // `Head` cell recorded above covers any attribute/signature edit on `callee`.
            let written = self.builder.resolver.names.seeded_text_of(callee).is_some_and(|t| has_legacy_const_attr_in_prefix(t.text));
            if !written {
                return Ok(None);
            }
            self.failed = Some(Why::Need(callee));
            return Err(Refused::Form { what: "the callee of a call with a legacy const generic argument", range });
        };
        let Some(j) = positions.iter().position(|&p| p == position) else { return Ok(None) };
        let want = match super::types::Heads::const_params(self.builder.heads, callee) {
            Some(consts) => consts.iter().find(|(i, _)| usize::try_from(*i) == Ok(j)).map(|&(_, t)| t),
            None => {
                self.failed = Some(Why::Need(callee));
                return Err(Refused::Form { what: "the callee of a call with a legacy const generic argument", range });
            }
        };
        let scope = scope_within(view, at)?;
        let made = self.const_text_in(view, at, tys, want, scope, "a legacy const generic argument");
        self.written_term(made, view, at, None).map(Some)
    }

    /// [`Types::const_arg`], with what blaze cannot value yet a GAP ([`const_gap`]): the body
    /// is converted with a hole there and goes on to its check, which reports the gap
    /// (check.rs, `Gap::BodyConst`). Every other refusal stays one (`Why::Need`,
    /// `Why::NeedConst`: the driver makes the record and converts again; a program's error).
    fn const_term(&mut self, view: &ZirBodyView<'_>, c: lf::ConstIdx, tys: &mut PortableTys<'_>) -> Result<ConstTerm, Refused> {
        let made = self.const_arg(view, c, tys);
        self.arg_term(made, view, c, None)
    }

    /// `[x; len]`'s length as a const term, by the one home for written constants
    /// ([`Builder::const_term`], at `usize`: the Reference, "Array expressions"): `_` a hole,
    /// the fn's own const parameter its `ConstParam` (`[0u8; N]`), a literal or a constant's
    /// value a `ConstValue` ([`Why::NeedConst`] until the driver has evaluated it), an
    /// expression naming an item of the body a constant of the body ([`BodyTypes::body_anon`]),
    /// and a gap for an expression over a generic parameter (`[0u8; N * 2]`).
    fn repeat_term(&mut self, view: &ZirBodyView<'_>, len: ExprId, tys: &mut PortableTys<'_>) -> Result<ConstTerm, Refused> {
        let at = view.expr_range(len)?;
        let range = view.site(at)?;
        let text = view.text_at(at)?.trim();
        let usize_node = blaze_typeck::PNode::Uint(blaze_typeck::UintTy::Usize);
        // A `const` item declared in the body comes first (`const MOST: usize = ..; [x; MOST]`:
        // front2/const_open.rs `local_const`): a block's item shadows the module's name.
        let made = match super::const_open::local_const(&self.builder.resolver, self.builder.marks, self.locals, self.scope_owner(), self.env.module, self.builder.heads, view, len, text, range) {
            Ok(Some(value)) => match super::types::intern(tys, usize_node) {
                Ok(ty) => self.builder.evaluated_term(tys, self.env.module, text, value, ty, range),
                Err(why) => Err(why),
            },
            Ok(None) => {
                // Replaying a block creates its inner scope again. Its containing
                // scope is the one from which the synthetic member inherits names.
                let scope = match view.expr(len)? {
                    lf::Expr::Block { scope, .. } => view.scope(scope)?.parent,
                    lf::Expr::Missing | lf::Expr::Lit(..) | lf::Expr::Local { .. } | lf::Expr::Path(..) | lf::Expr::Paren(..) | lf::Expr::If { .. }
                    | lf::Expr::Let { .. } | lf::Expr::Match { .. } | lf::Expr::Loop { .. } | lf::Expr::Break { .. } | lf::Expr::Continue { .. }
                    | lf::Expr::Return { .. } | lf::Expr::Become { .. } | lf::Expr::Yield { .. } | lf::Expr::Call { .. } | lf::Expr::MethodCall { .. }
                    | lf::Expr::Field { .. } | lf::Expr::TupleField { .. } | lf::Expr::Unary { .. } | lf::Expr::Binary { .. } | lf::Expr::Assign { .. }
                    | lf::Expr::AssignOp { .. } | lf::Expr::Ref { .. } | lf::Expr::OutRef { .. } | lf::Expr::Cast { .. } | lf::Expr::Tuple { .. }
                    | lf::Expr::Array { .. } | lf::Expr::Repeat { .. } | lf::Expr::Struct { .. } | lf::Expr::Index { .. } | lf::Expr::ReflectedField { .. }
                    | lf::Expr::Closure { .. } | lf::Expr::FormatArgs { .. } | lf::Expr::MacroCall { .. } | lf::Expr::Asm { .. }
                    | lf::Expr::OffsetOf { .. } | lf::Expr::Underscore | lf::Expr::Await(..) | lf::Expr::Do(..) | lf::Expr::Defer(..)
                    | lf::Expr::Record { .. } | lf::Expr::InlineFor { .. } | lf::Expr::InferredVariant { .. } => scope_within(view, at)?,
                };
                let local = match scope {
                    Some(scope) => {
                        let marks = with alloc = self.mark_alloc { view.marks_in(at) }?;
                        self.body_anon(view.text_at(at)?, &marks, Some(scope), usize_node, range, tys)
                    }
                    None => None,
                };
                match local {
                    Some(made) => made,
                    None => self.builder.const_term(tys, &self.scope_env(), text, range, &|tys| super::types::intern(tys, usize_node)),
                }
            }
            Err(why) => Err(why),
        };
        self.term(tys, made, text, "an array repeat length", range)
    }

    /// A generic argument of a body path written as one plain name (`foo::<N>()`,
    /// `W::<SIZE>`). The Reference, "Generic parameters", "Const generics": "When there is
    /// ambiguity if a generic argument could be resolved as either a type or const argument,
    /// it is always resolved as a type." So, as a written type's argument is decided
    /// ([`Builder::path_args`], the same rule): a type parameter, or a name the names library
    /// answers as a type, is a type ([`Types::ty`]); a const parameter of the fn is its
    /// `ConstParam`; a name that resolves as a value is a constant ([`Builder::const_term`],
    /// its type left to the checker, which takes the parameter's). A name that resolves as
    /// neither is read as a type, whose refusal names it. An item the body declares takes
    /// part in the same order (const_open.rs `local_arg`): a type in scope first (a block's
    /// type, then a type parameter or the module's type), and only a name that is no type is
    /// tried as a `const` of the body, before the fn's const parameters and the module's
    /// values, which a block's item shadows.
    fn name_arg(&mut self, view: &ZirBodyView<'_>, t: lf::TypeId, name: &str, tys: &mut PortableTys<'_>) -> Result<ConstTerm, Refused> {
        use crate::resolve::{Kind, Ns};
        use super::const_open::LocalArg;
        let range = view.site(view.type_range(t)?)?;
        // Its refusal (a local constant not evaluated yet, a local value that is no constant)
        // stands only once the name is known to be no type.
        let local = super::const_open::local_arg(&self.builder.resolver, self.builder.marks, self.locals, self.scope_owner(), self.env.module, self.builder.heads, view, t, name, range);
        if matches!(local, Ok(Some(LocalArg::Type))) {
            return Types::ty(self, view, t, tys).map(ConstTerm::Is);
        }
        let param = self.env.params.iter().find(|(n, _)| *n == Name::of(name)).map(|&(_, i)| i);
        let is_const = param.is_some_and(|i| self.env.consts.iter().any(|(c, _)| *c == i));
        // Only "no binding" is "no type" (as types.rs `names_a_type`): any other failure of the
        // type namespace (records not held, a refused call, an ambiguity) is read as a type,
        // whose builder resolves the same name and refuses it by that failure (a `Need`
        // included), never as a constant.
        let a_type = !is_const
            && (param.is_some()
                || match self.builder.resolver.path(self.env.module, false, &[name], Ns::Type) {
                    Ok(f) => f.consumed == 1 && matches!(f.kind, Kind::Struct | Kind::Enum | Kind::Union | Kind::TypeAlias | Kind::Builtin(_) | Kind::WideInt { .. }),
                    Err(crate::resolve::ResolveError::Path(e)) if e.why == blaze_scope::names::Why::NotFound => false,
                    Err(_) => true,
                });
        if a_type {
            return Types::ty(self, view, t, tys).map(ConstTerm::Is);
        }
        match local {
            // A local `const` is that constant's value, stamped with its evaluated primitive type
            // when known (or left to the checker otherwise).
            Ok(Some(LocalArg::Const(bits, eval_ty))) => {
                let node = eval_ty.unwrap_or(blaze_typeck::PNode::Infer);
                let made = match super::types::intern(tys, node) {
                    Ok(ty) => self.builder.intern_value(tys, self.env.module, name, ty, bits, range),
                    Err(why) => Err(why),
                };
                return self.term(tys, made, name, "a const argument", range);
            }
            Err(why) => return self.term(tys, Err(why), name, "a const argument", range),
            Ok(Some(LocalArg::Type) | None) => {}
        }
        if !is_const {
            match self.builder.resolver.path(self.env.module, false, &[name], Ns::Value) {
                Ok(_) => {}
                // No value either: read as a type, whose refusal names it (E0412).
                Err(crate::resolve::ResolveError::Path(e)) if e.why == blaze_scope::names::Why::NotFound => {
                    return Types::ty(self, view, t, tys).map(ConstTerm::Is);
                }
                // Not told (records not held, a refused call, an ambiguity): refused by that
                // failure, never a type's "cannot find".
                Err(error) => return self.term(tys, Err(Why::Resolve(error, range)), name, "a const argument", range),
            }
        }
        let made = self.builder.const_term(tys, &self.scope_env(), name, range, &|tys| super::types::intern(tys, blaze_typeck::PNode::Infer));
        self.term(tys, made, name, "a const argument", range)
    }

    /// A path through a type alias whose aliased type fixes arguments (`type Call<P, C> =
    /// Raw<P, C, u8>;`, `Call::new(..)`): the aliased type's arguments for the alias's
    /// segment ([`super::world_paths::AliasPaths::expand`], where the rule is quoted). An
    /// alias whose head is not made yet is `Why::Need`: the body is converted again once it
    /// is, as for a written type.
    fn alias_args(
        &mut self,
        view: &ZirBodyView<'_>,
        path: blaze_typeck::PathIdx,
        ns: blaze_typeck::zir::PathNs,
        written: &[&[blaze_typeck::PTy]],
        tys: &mut PortableTys<'_>,
        out: &mut dyn FnMut(blaze_typeck::PTy),
    ) -> Result<Option<u32>, Refused> {
        let paths = super::world_paths::AliasPaths { builder: &self.builder, env: &self.scope_env(), locals: self.locals, owner: self.scope_owner() };
        match paths.expand(view, path, ns, written, tys, out) {
            Ok(at) => Ok(at),
            Err(why) => {
                self.failed = Some(why);
                Err(Refused::Form { what: "a path through a type alias", range: view.site(view.path_range(path)?)? })
            }
        }
    }

    /// The check reports every const gap of a body (check.rs `check_body_counted`:
    /// `Gap::BodyConst`), so a body with one is converted and checked, never passed clean.
    fn takes_const_gaps(&self) -> bool {
        true
    }

    fn closure_param_regions(
        &mut self,
        view: &ZirBodyView<'_>,
        t: lf::TypeId,
        tys: &mut PortableTys<'_>,
        closure: blaze_typeck::ExprId,
        param: u32,
        out: &mut dyn FnMut(blaze_typeck::ClosureParamRegion),
    ) -> bool {
        self.written_regions(view, t, tys, closure, param, WrittenPeel::None, out)
    }

    fn let_closure_regions(
        &mut self,
        view: &ZirBodyView<'_>,
        t: lf::TypeId,
        peel: LetPeel,
        tys: &mut PortableTys<'_>,
        closure: blaze_typeck::ExprId,
        out: &mut dyn FnMut(blaze_typeck::ClosureParamRegion),
    ) -> bool {
        self.written_regions(view, t, tys, closure, u32::MAX, WrittenPeel::Explicit(peel), out)
    }

    fn callable_type_regions(
        &mut self,
        view: &ZirBodyView<'_>,
        t: lf::TypeId,
        tys: &mut PortableTys<'_>,
        expr: blaze_typeck::ExprId,
        slot: u32,
        out: &mut dyn FnMut(blaze_typeck::ClosureParamRegion),
    ) -> bool {
        self.written_regions(view, t, tys, expr, slot, WrittenPeel::AutoCallable, out)
    }
}

#[derive(Clone, Copy)]
enum WrittenPeel {
    None,
    Explicit(LetPeel),
    AutoCallable,
}

/// Count only the groups for which a parameter annotation needs evidence of sharing.
/// An elision site and a root binder variable have separate number spaces.
fn written_region_kinds<'a>(
    slots: &[super::types::Slot],
    whole_record: bool,
    alloc: Alloc<'a>,
) -> impl Fn(super::types::Slot) -> Option<blaze_typeck::WrittenRegion> + 'a {
    use blaze_hash::cap::Map;
    use blaze_typeck::{WrittenRegion, regions::Region};
    use super::types::SlotKind;

    let group = |kind| match kind {
        SlotKind::Elided(id) => Some((false, id)),
        SlotKind::Late { binder: 0, var } | SlotKind::Given(Region::Late { binder: 0, var }) => Some((true, var)),
        SlotKind::Static | SlotKind::Named(..) | SlotKind::Late { .. } | SlotKind::Bound(_) | SlotKind::Given(_) | SlotKind::ObjectDefault(_) => None,
    };
    let mut counts = Covariant::new(Map::new(), alloc);
    if !whole_record && slots.len() > 1 {
        with alloc = alloc {
            for slot in slots {
                if let Some(key) = group(slot.kind) {
                    let count = counts.entry(key).or_insert(0u8);
                    *count = (*count + 1).min(2);
                }
            }
        }
    }
    move |slot: super::types::Slot| match slot.kind {
        SlotKind::Static | SlotKind::Given(Region::Static) => Some(WrittenRegion::Static),
        SlotKind::Named(..) | SlotKind::Given(Region::Param(_)) => Some(WrittenRegion::Named),
        kind => {
            let key @ (late, id) = group(kind)?;
            if whole_record || (*counts).get(&key) == Some(&2) {
                Some(if late { WrittenRegion::Late(id) } else { WrittenRegion::Elided(id) })
            } else {
                None
            }
        }
    }
}

impl<'n, S: NamesSource<'n>> BodyTypes<'_, S> {
    /// The one recorder of a closure's written regions, for [`Types::closure_param_regions`]
    /// (`peel` `None`: parameter `param`'s annotation `t`, walked from its root) and
    /// [`Types::let_closure_regions`] (`peel` `Some`, `param` `u32::MAX`: the type `t` a `let`
    /// writes above the closure, the layers `peel` names taken off its made type first). The
    /// written type is made with its regions ([`Builder::ty_regions`], a type alias expanded:
    /// the Reference, "Type aliases"), then walked in the made type's slot order, each region
    /// recorded at its structural `(path, own)`: `Named` (the enclosing item's, or `Self`'s),
    /// `Static`, `Inferred` (`_`), `Elided(id)` and `Late(var)` (a variable of the root's own
    /// binder). A parameter's annotation records an elided or late region only when two
    /// positions share it (one alone is a region of its own, as unrecorded); a `let`'s records
    /// every one, so its record is whole: a position with no record is one this walk did not
    /// reach.
    ///
    /// A `let`'s expected type, after its layers, is one of:
    /// - a fn pointer `fn(A, B) -> R`: its inputs at `step(ROOT, i)`, its output after;
    /// - a trait object `dyn Fn*(A, B) -> R` (`+ 'o`, `+ Send`; `for<'x>` on the bound): its
    ///   principal's arguments tuple's elements at `step(ROOT, i)` and its `Output` projection's
    ///   term at `step(ROOT, n)`, as for a fn pointer, its own variables (the `for<..>`, the
    ///   sugar's elided inputs, dyn_regions) `Late { binder: 0 }` since no layer above it is a
    ///   binder; its object lifetime bound and the projection's copy of the arguments are no
    ///   position of the closure's signature and are skipped;
    /// - anything else (a type parameter, an opaque type, a principal whose arguments are no
    ///   one tuple, a projection other than `Output`): nothing recorded (`false`).
    ///
    /// `false`, nothing recorded, on any failure: a head not made (asked for), a region
    /// refusal, a layer the made type does not have, or a walk out of step with the slots.
    #[expect(clippy::too_many_arguments, reason = "the written type, its table, the closure, the parameter, the layers and the sink")]
    fn written_regions(
        &mut self,
        view: &ZirBodyView<'_>,
        t: lf::TypeId,
        tys: &mut PortableTys<'_>,
        closure: blaze_typeck::ExprId,
        param: u32,
        peel: WrittenPeel,
        out: &mut dyn FnMut(blaze_typeck::ClosureParamRegion),
    ) -> bool {
        let Ok(range) = view.type_range(t) else { return false };
        let mut env = self.scope_env();
        if let Some(r) = view.item_relative(range) {
            if let Some(body) = self.locals.body(self.scope_owner()) {
                if let Some(block) = body.blocks.iter().rev().find(|b| b.open <= r.start && r.start < b.close) {
                    env.module = block.module;
                }
            }
        }
        let mut sink = super::types::RegionSink::new_in(self.mark_alloc);
        sink.set_given(self.self_given);
        let made = match self.builder.ty_regions(tys, &env, view, t, &mut sink) {
            Ok(made) => made,
            Err(Why::Need(k)) => {
                self.region_needs.insert(k);
                return false;
            }
            Err(why @ Why::NeedConst(..)) => {
                if self.region_need_const.is_none() {
                    self.region_need_const = Some(why);
                }
                return false;
            }
            Err(_) => return false,
        };
        if sink.refused().is_some() {
            return false;
        }
        let &[frag] = sink.frags() else { return false };
        let slots = sink.slots_of(frag);
        let tys = tys.view();
        let arity = HeadsArity { heads: self.builder.heads, opaques: &[], names: self.builder.resolver.names };
        let mark_alloc = self.mark_alloc;
        let slots_in = |ty: PTy| -> Option<usize> { super::types::subtree(tys, ty, &arity, mark_alloc).ok().and_then(|s| usize::try_from(s.slots).ok()) };
        let root_path = blaze_typeck::ClosureParamRegion::ROOT;
        let mut cursor = 0usize;
        // Each frame: a type, its path, and whether its slots are skipped (no position of the
        // closure's signature: a trait object's `Output` projection's copy of the arguments).
        let mut stack: [(PTy, u64, bool); 64] = [(PTy(0), 0, false); 64];
        let mut sp = 0usize;
        let end = match peel {
            WrittenPeel::None => {
                let Some(dst) = stack.get_mut(0) else { return false };
                *dst = (made, root_path, false);
                sp = 1;
                slots.len()
            }
            WrittenPeel::Explicit(_) | WrittenPeel::AutoCallable => {
                let mut root = made;
                match peel {
                    WrittenPeel::Explicit(peel) => {
                        for i in 0..peel.len() {
                            let Ok(node) = tys.node(root) else { return false };
                            match peel.layer(i) {
                                // `&'r T`: its one slot, then `T`'s.
                                Some(LetLayer::Ref) => {
                                    let blaze_typeck::PNode::Ref(_, inner) = node else { return false };
                                    cursor += 1;
                                    root = inner;
                                }
                                // `Box<T, A>`: its own lifetimes (none), then `T`'s slots first.
                                Some(LetLayer::Box) => {
                                    let blaze_typeck::PNode::Adt(k, l) = node else { return false };
                                    let Some(nl) = super::types::declared_lifetimes(
                                        self.builder.heads,
                                        self.builder.resolver.names,
                                        k,
                                        super::types::Declared::Adt,
                                    ) else {
                                        return false;
                                    };
                                    let Ok(args) = tys.list(l) else { return false };
                                    let Some(&first) = args.first() else { return false };
                                    let Ok(nl) = usize::try_from(nl) else { return false };
                                    cursor += nl;
                                    root = first;
                                }
                                None => return false,
                            }
                        }
                    }
                    WrittenPeel::AutoCallable => {
                        for _ in 0..16 {
                            let Ok(node) = tys.node(root) else { return false };
                            match node {
                                blaze_typeck::PNode::Ref(_, inner) => {
                                    cursor += 1;
                                    root = inner;
                                }
                                blaze_typeck::PNode::Adt(k, l) => {
                                    let Some(nl) = super::types::declared_lifetimes(
                                        self.builder.heads,
                                        self.builder.resolver.names,
                                        k,
                                        super::types::Declared::Adt,
                                    ) else {
                                        return false;
                                    };
                                    if nl != 0 {
                                        break;
                                    }
                                    let Ok(args) = tys.list(l) else { return false };
                                    if args.is_empty() || args.len() > 2 {
                                        break;
                                    }
                                    let Some(&first) = args.first() else { return false };
                                    root = first;
                                }
                                blaze_typeck::PNode::Bool | blaze_typeck::PNode::Char | blaze_typeck::PNode::Int(..) | blaze_typeck::PNode::Uint(..)
                                | blaze_typeck::PNode::Float(..) | blaze_typeck::PNode::Str | blaze_typeck::PNode::Never | blaze_typeck::PNode::Tuple(..)
                                | blaze_typeck::PNode::Record(..) | blaze_typeck::PNode::Union(..) | blaze_typeck::PNode::OutRef(..) | blaze_typeck::PNode::Ptr(..)
                                | blaze_typeck::PNode::Array(..) | blaze_typeck::PNode::Slice(..) | blaze_typeck::PNode::Pat(..) | blaze_typeck::PNode::FnDef(..)
                                | blaze_typeck::PNode::FnPtr(..) | blaze_typeck::PNode::Closure { .. } | blaze_typeck::PNode::Future(..) | blaze_typeck::PNode::Coroutine { .. }
                                | blaze_typeck::PNode::Param(..) | blaze_typeck::PNode::Alias { .. } | blaze_typeck::PNode::Opaque(..) | blaze_typeck::PNode::Infer
                                | blaze_typeck::PNode::Error | blaze_typeck::PNode::ConstValue { .. } | blaze_typeck::PNode::ConstParam(..)
                                | blaze_typeck::PNode::Dynamic(..) | blaze_typeck::PNode::ExTrait(..) | blaze_typeck::PNode::ExProj { .. }
                                | blaze_typeck::PNode::ExAuto(..) | blaze_typeck::PNode::Foreign(..) => break,
                            }
                        }
                    }
                    WrittenPeel::None => return false,
                }
                let Some(root_slots) = slots_in(root) else { return false };
                let Some(end) = cursor.checked_add(root_slots) else { return false };
                if end > slots.len() {
                    return false;
                }
                match tys.node(root) {
                    Ok(blaze_typeck::PNode::FnPtr(..)) => {
                        let Some(dst) = stack.get_mut(0) else { return false };
                        *dst = (root, root_path, false);
                        sp = 1;
                    }
                    Ok(blaze_typeck::PNode::Dynamic(preds)) => {
                        let Ok(preds) = tys.list(preds) else { return false };
                        let mut in_preds = 0usize;
                        for &p in preds {
                            let Some(n) = slots_in(p) else { return false };
                            in_preds += n;
                        }
                        // The object's own slot (its lifetime bound) comes first; no position
                        // of the closure's signature.
                        if root_slots != in_preds + 1 {
                            return false;
                        }
                        cursor += 1;
                        let mut frames: [(PTy, u64, bool); 64] = [(PTy(0), 0, false); 64];
                        let mut nf = 0usize;
                        let mut push = |f: (PTy, u64, bool), nf: &mut usize| -> bool {
                            let Some(dst) = frames.get_mut(*nf) else { return false };
                            *dst = f;
                            *nf += 1;
                            true
                        };
                        let mut inputs: Option<u32> = None;
                        let mut output = false;
                        for &p in preds {
                            let Ok(pn) = tys.node(p) else { return false };
                            match pn {
                                // The principal (`Fn*`, which the closure's `SigFrom::Object`
                                // says): one arguments tuple, no own lifetime.
                                blaze_typeck::PNode::ExTrait(_, l) => {
                                    if inputs.is_some() {
                                        return false;
                                    }
                                    let Ok(&[tup]) = tys.list(l) else { return false };
                                    let Ok(blaze_typeck::PNode::Tuple(el)) = tys.node(tup) else { return false };
                                    let (Some(whole), Some(args)) = (slots_in(p), slots_in(tup)) else { return false };
                                    if whole != args {
                                        return false;
                                    }
                                    let Ok(elems) = tys.list(el) else { return false };
                                    for (i, &elem) in elems.iter().enumerate() {
                                        let Ok(i) = u32::try_from(i) else { return false };
                                        let Some(path) = blaze_typeck::ClosureParamRegion::push_step(root_path, i) else { return false };
                                        if !push((elem, path, false), &mut nf) {
                                            return false;
                                        }
                                    }
                                    let Ok(n) = u32::try_from(elems.len()) else { return false };
                                    inputs = Some(n);
                                }
                                // `FnOnce::Output = R`: its copy of the arguments skipped, `R` the
                                // signature's output; no own lifetime.
                                blaze_typeck::PNode::ExProj { name, args, term, .. } if name == Name::of("Output") => {
                                    let Some(n) = inputs else { return false };
                                    if output {
                                        return false;
                                    }
                                    output = true;
                                    let Ok(args) = tys.list(args) else { return false };
                                    let Some(mut inner) = slots_in(term) else { return false };
                                    for &a in args {
                                        let Some(s) = slots_in(a) else { return false };
                                        inner += s;
                                        if !push((a, 0, true), &mut nf) {
                                            return false;
                                        }
                                    }
                                    if slots_in(p) != Some(inner) {
                                        return false;
                                    }
                                    let Some(path) = blaze_typeck::ClosureParamRegion::push_step(root_path, n) else { return false };
                                    if !push((term, path, false), &mut nf) {
                                        return false;
                                    }
                                }
                                blaze_typeck::PNode::ExAuto(_) => {}
                                blaze_typeck::PNode::Bool | blaze_typeck::PNode::Char | blaze_typeck::PNode::Int(..) | blaze_typeck::PNode::Uint(..)
                                | blaze_typeck::PNode::Float(..) | blaze_typeck::PNode::Str | blaze_typeck::PNode::Never | blaze_typeck::PNode::Tuple(..)
                                | blaze_typeck::PNode::Record(..) | blaze_typeck::PNode::Union(..) | blaze_typeck::PNode::Ref(..) | blaze_typeck::PNode::OutRef(..)
                                | blaze_typeck::PNode::Ptr(..) | blaze_typeck::PNode::Array(..) | blaze_typeck::PNode::Slice(..) | blaze_typeck::PNode::Pat(..)
                                | blaze_typeck::PNode::Adt(..) | blaze_typeck::PNode::FnDef(..) | blaze_typeck::PNode::FnPtr(..) | blaze_typeck::PNode::Closure { .. }
                                | blaze_typeck::PNode::Future(..) | blaze_typeck::PNode::Coroutine { .. } | blaze_typeck::PNode::Param(..)
                                | blaze_typeck::PNode::Alias { .. } | blaze_typeck::PNode::Opaque(..) | blaze_typeck::PNode::Infer | blaze_typeck::PNode::Error
                                | blaze_typeck::PNode::ConstValue { .. } | blaze_typeck::PNode::ConstParam(..) | blaze_typeck::PNode::Dynamic(..)
                                | blaze_typeck::PNode::ExProj { .. } | blaze_typeck::PNode::Foreign(..) => return false,
                            }
                        }
                        if inputs.is_none() {
                            return false;
                        }
                        let Some(frames) = frames.get(..nf) else { return false };
                        for &f in frames.iter().rev() {
                            let Some(dst) = stack.get_mut(sp) else { return false };
                            *dst = f;
                            sp += 1;
                        }
                    }
                    Ok(blaze_typeck::PNode::Bool | blaze_typeck::PNode::Char | blaze_typeck::PNode::Int(..) | blaze_typeck::PNode::Uint(..)
                    | blaze_typeck::PNode::Float(..) | blaze_typeck::PNode::Str | blaze_typeck::PNode::Never | blaze_typeck::PNode::Tuple(..)
                    | blaze_typeck::PNode::Record(..) | blaze_typeck::PNode::Union(..) | blaze_typeck::PNode::Ref(..) | blaze_typeck::PNode::OutRef(..)
                    | blaze_typeck::PNode::Ptr(..) | blaze_typeck::PNode::Array(..) | blaze_typeck::PNode::Slice(..) | blaze_typeck::PNode::Pat(..)
                    | blaze_typeck::PNode::Adt(..) | blaze_typeck::PNode::FnDef(..) | blaze_typeck::PNode::Closure { .. } | blaze_typeck::PNode::Future(..)
                    | blaze_typeck::PNode::Coroutine { .. } | blaze_typeck::PNode::Param(..) | blaze_typeck::PNode::Alias { .. }
                    | blaze_typeck::PNode::Opaque(..) | blaze_typeck::PNode::Infer | blaze_typeck::PNode::Error | blaze_typeck::PNode::ConstValue { .. }
                    | blaze_typeck::PNode::ConstParam(..) | blaze_typeck::PNode::ExTrait(..) | blaze_typeck::PNode::ExProj { .. }
                    | blaze_typeck::PNode::ExAuto(..) | blaze_typeck::PNode::Foreign(..)) | Err(_) => return false,
                }
                end
            }
        };
        let kind_of = written_region_kinds(slots, !matches!(peel, WrittenPeel::None), mark_alloc);
        let mut steps = 0u32;
        while let Some(top) = sp.checked_sub(1) {
            sp = top;
            steps += 1;
            if steps > 128 {
                return false;
            }
            let Some(&(ty, path, skip)) = stack.get(top) else { return false };
            if skip {
                let Some(n) = slots_in(ty) else { return false };
                let Some(next_cursor) = cursor.checked_add(n) else { return false };
                cursor = next_cursor;
                continue;
            }
            let Ok(node) = tys.node(ty) else { return false };
            match node {
                blaze_typeck::PNode::Ref(_, inner) => {
                    let Some(&slot) = slots.get(cursor) else { return false };
                    cursor += 1;
                    if let Some(kind) = kind_of(slot) {
                        out(blaze_typeck::ClosureParamRegion { closure, param, path, own: 0, kind });
                    }
                    let Some(next) = blaze_typeck::ClosureParamRegion::push_step(path, 0) else { return false };
                    let Some(dst) = stack.get_mut(sp) else { return false };
                    *dst = (inner, next, false);
                    sp += 1;
                }
                blaze_typeck::PNode::Ptr(_, inner)
                | blaze_typeck::PNode::Slice(inner)
                | blaze_typeck::PNode::Array(inner, _)
                | blaze_typeck::PNode::Pat(inner, _) => {
                    let Some(next) = blaze_typeck::ClosureParamRegion::push_step(path, 0) else { return false };
                    let Some(dst) = stack.get_mut(sp) else { return false };
                    *dst = (inner, next, false);
                    sp += 1;
                }
                blaze_typeck::PNode::Tuple(l) | blaze_typeck::PNode::FnPtr(l, _) => {
                    let Ok(elems) = tys.list(l) else { return false };
                    for (ci, &child) in elems.iter().enumerate().rev() {
                        let Ok(ci_u32) = u32::try_from(ci) else { return false };
                        let Some(next) = blaze_typeck::ClosureParamRegion::push_step(path, ci_u32) else { return false };
                        let Some(dst) = stack.get_mut(sp) else { return false };
                        *dst = (child, next, false);
                        sp += 1;
                    }
                }
                blaze_typeck::PNode::Adt(k, l) => {
                    let Some(nl) = super::types::declared_lifetimes(
                        self.builder.heads,
                        self.builder.resolver.names,
                        k,
                        super::types::Declared::Adt,
                    ) else {
                        return false;
                    };
                    for own in 0..nl {
                        let Some(&slot) = slots.get(cursor) else { return false };
                        cursor += 1;
                        if let Some(kind) = kind_of(slot) {
                            out(blaze_typeck::ClosureParamRegion { closure, param, path, own, kind });
                        }
                    }
                    let Ok(args) = tys.list(l) else { return false };
                    for (ci, &child) in args.iter().enumerate().rev() {
                        let Ok(ci_u32) = u32::try_from(ci) else { return false };
                        let Some(next) = blaze_typeck::ClosureParamRegion::push_step(path, ci_u32) else { return false };
                        let Some(dst) = stack.get_mut(sp) else { return false };
                        *dst = (child, next, false);
                        sp += 1;
                    }
                }
                blaze_typeck::PNode::Alias { trait_, name, args } => {
                    let Some(trait_count) = super::types::declared_lifetimes(
                        self.builder.heads,
                        self.builder.resolver.names,
                        trait_,
                        super::types::Declared::Trait,
                    ) else {
                        return false;
                    };
                    let Some(own_count) = super::types::declared_lifetimes(
                        self.builder.heads,
                        self.builder.resolver.names,
                        trait_,
                        super::types::Declared::Assoc(name),
                    ) else {
                        return false;
                    };
                    let Some(nl) = trait_count.checked_add(own_count) else { return false };
                    for own in 0..nl {
                        let Some(&slot) = slots.get(cursor) else { return false };
                        cursor += 1;
                        if let Some(kind) = kind_of(slot) {
                            out(blaze_typeck::ClosureParamRegion { closure, param, path, own, kind });
                        }
                    }
                    let Ok(arg_list) = tys.list(args) else { return false };
                    for (ci, &child) in arg_list.iter().enumerate().rev() {
                        let Ok(ci_u32) = u32::try_from(ci) else { return false };
                        let Some(next) = blaze_typeck::ClosureParamRegion::push_step(path, ci_u32) else { return false };
                        let Some(dst) = stack.get_mut(sp) else { return false };
                        *dst = (child, next, false);
                        sp += 1;
                    }
                }
                blaze_typeck::PNode::Dynamic(_) => {
                    let arity = HeadsArity { heads: self.builder.heads, opaques: &[], names: self.builder.resolver.names };
                    let Ok(sub) = super::types::subtree(tys, ty, &arity, self.mark_alloc) else { return false };
                    let Ok(total) = usize::try_from(sub.slots) else { return false };
                    if total > 0 {
                        let Some(&slot) = slots.get(cursor) else { return false };
                        if let Some(kind) = kind_of(slot) {
                            out(blaze_typeck::ClosureParamRegion { closure, param, path, own: 0, kind });
                        }
                        let Some(next_cursor) = cursor.checked_add(total) else { return false };
                        if next_cursor > slots.len() {
                            return false;
                        }
                        cursor = next_cursor;
                    }
                }
                blaze_typeck::PNode::Infer => {
                    out(blaze_typeck::ClosureParamRegion {
                        closure,
                        param,
                        path,
                        own: 0,
                        kind: blaze_typeck::WrittenRegion::Inferred,
                    });
                }
                blaze_typeck::PNode::Bool
                | blaze_typeck::PNode::Char
                | blaze_typeck::PNode::Int(_)
                | blaze_typeck::PNode::Uint(_)
                | blaze_typeck::PNode::Float(_)
                | blaze_typeck::PNode::Str
                | blaze_typeck::PNode::Never
                | blaze_typeck::PNode::Param(_)
                | blaze_typeck::PNode::ConstValue { .. }
                | blaze_typeck::PNode::ConstParam(_)
                | blaze_typeck::PNode::Error => {}
                blaze_typeck::PNode::Record(..) | blaze_typeck::PNode::Union(..) | blaze_typeck::PNode::OutRef(..) | blaze_typeck::PNode::FnDef(..)
                | blaze_typeck::PNode::Closure { .. } | blaze_typeck::PNode::Future(..) | blaze_typeck::PNode::Coroutine { .. }
                | blaze_typeck::PNode::Opaque(..) | blaze_typeck::PNode::ExTrait(..) | blaze_typeck::PNode::ExProj { .. } | blaze_typeck::PNode::ExAuto(..)
                | blaze_typeck::PNode::Foreign(..) => return false,
            }
        }
        // The walk consumed exactly the root's slots (a let's layers' slots before them, and
        // `Box`'s allocator's after them, are no position of the closure's signature).
        cursor == end
    }
}

/// The gap a refused const term of a BODY is, when blaze cannot value it yet (the body goes
/// on with a hole): an expression over a generic parameter (types.rs `const_value_bits`
/// refuses it by these words: blaze-typeck's type form has no node for an unevaluated
/// expression), or an anonymous constant whose type is not known where the body is converted
/// ([`Why::ConstPath`]). A refusal carrying a cause stays a refusal.
fn const_gap(why: &Why, written: &str) -> Option<ConstGapWhy> {
    match why {
        Why::Unsupported(what, _) if *what == "a constant expression over a generic parameter" => Some(ConstGapWhy::OverGeneric),
        Why::ConstPath(text, _) => blaze_typeck::zir::GapText::quote(written, text).map(ConstGapWhy::AnonInBody),
        Why::Need(..) | Why::Unsupported(..) | Why::UnsupportedIn(..) | Why::Program(..) | Why::Resolve(..) | Why::NoCheckerType(..)
        | Why::AssocNotFound(..) | Why::AssocAmbiguous(..) | Why::TwoPrincipals(..) | Why::TypeMacro(..) | Why::PatternType(..)
        | Why::NeedConst(..) | Why::Regions(..) | Why::Infrastructure(..) => None,
    }
}

impl<'n, S: NamesSource<'n>> BodyTypes<'_, S> {
    /// Instantiate each written type or constant before it enters the immutable typeck body.
    /// Alias expansion then sees the instantiated arguments and needs no second substitution.
    fn instantiate(&self, ty: PTy, tys: &mut PortableTys<'_>) -> Result<PTy, Refused> {
        match self.param_subst {
            Some(args) => tys.subst(ty, args).map_err(Refused::Check),
            None => Ok(ty),
        }
    }

    /// A made const term: the term, its gap ([`const_gap`]), or the refusal `what` at `range`
    /// with the builder's reason kept.
    fn term(&mut self, tys: &mut PortableTys<'_>, made: Result<PTy, Why>, written: &str, what: &'static str, range: Range) -> Result<ConstTerm, Refused> {
        match made {
            Ok(t) => self.instantiate(t, tys).map(ConstTerm::Is),
            Err(why) => match const_gap(&why, written) {
                Some(gap) => Ok(ConstTerm::Gap(gap)),
                None => {
                    self.failed = Some(why);
                    Err(Refused::Form { what, range })
                }
            },
        }
    }

    /// A made const argument as a term: the term, its gap when the builder's reason is one
    /// ([`const_gap`]), or the refusal. A GAT receiver needs its value for the projection,
    /// so a gap there retains the evaluator's reason and the argument's site.
    fn arg_term(&mut self, made: Result<PTy, Refused>, view: &ZirBodyView<'_>, c: lf::ConstIdx, at: Option<ArgAt>) -> Result<ConstTerm, Refused> {
        let written = view.const_range(c)?;
        self.written_term(made, view, written, at)
    }

    /// [`BodyTypes::arg_term`] of a constant written at `written` of the body (a const
    /// argument's text, or a legacy const generic argument's expression).
    fn written_term(&mut self, made: Result<PTy, Refused>, view: &ZirBodyView<'_>, written: blaze_zir::body::BodyRange, at: Option<ArgAt>) -> Result<ConstTerm, Refused> {
        let refused = match made {
            Ok(t) => return Ok(ConstTerm::Is(t)),
            Err(refused) => refused,
        };
        let Some(why) = &self.failed else { return Err(refused) };
        let text = match why {
            Why::ConstPath(..) => view.text_at(written)?,
            Why::Need(..) | Why::Unsupported(..) | Why::UnsupportedIn(..) | Why::Program(..) | Why::Resolve(..) | Why::NoCheckerType(..)
            | Why::AssocNotFound(..) | Why::AssocAmbiguous(..) | Why::TwoPrincipals(..) | Why::TypeMacro(..) | Why::PatternType(..)
            | Why::NeedConst(..) | Why::Regions(..) | Why::Infrastructure(..) => "",
        };
        let Some(gap) = const_gap(why, text) else { return Err(refused) };
        if let Some(at) = at {
            if gat_segment(view, at)?.is_some() {
                return Err(Refused::Form {
                    what: "an unvalued const argument on a generic associated type's segment in a value path (`<T as Tr>::Out::<{ .. }>::x`)",
                    range: view.site(written)?,
                });
            }
        }
        self.failed = None;
        self.expanded_type = None;
        Ok(ConstTerm::Gap(gap))
    }

    /// [`Types::const_arg`] of the argument `c`: its parameter's type `want` when known (else
    /// a hole the checker fills), and `scope`, the block its path is written in when known
    /// (an expression naming an item of the body is then a constant of the body,
    /// [`BodyTypes::body_anon`]).
    fn const_arg_in(&mut self, view: &ZirBodyView<'_>, c: lf::ConstIdx, tys: &mut PortableTys<'_>, want: Option<PTy>, scope: Option<lf::ScopeId>) -> Result<PTy, Refused> {
        self.const_text_in(view, view.const_range(c)?, tys, want, scope, "a const argument")
    }

    /// The constant written at `at` of the body (a const argument's text, or a legacy const
    /// generic argument's expression): [`BodyTypes::const_arg_in`]'s reading, refused as
    /// `what`. One home for both, so `f::<{ 32 - 12 }>(a)` and `f(a, 32 - 12)` under
    /// `#[rustc_legacy_const_generics(1)]` are valued alike, as rustc lowers the second to the
    /// first.
    fn const_text_in(&mut self, view: &ZirBodyView<'_>, at: blaze_zir::body::BodyRange, tys: &mut PortableTys<'_>, want: Option<PTy>, scope: Option<lf::ScopeId>, what: &'static str) -> Result<PTy, Refused> {
        let range = view.site(at)?;
        let source = view.text_at(at)?;
        let marks = with alloc = self.mark_alloc { view.marks_in(at) }?;
        let mut text = source.trim();
        if let Some(inner) = text.strip_prefix('{').and_then(|t| t.strip_suffix('}')) {
            text = inner.trim();
        }
        let want_ty = |tys: &mut PortableTys<'_>| match want {
            Some(t) => Ok(t),
            None => super::types::intern(tys, blaze_typeck::PNode::Infer),
        };
        let made = match self.const_variant(source, text, &marks, scope, range) {
            Err(why) => Err(why),
            Ok(Some((adt, index))) => return tys.variant_value(checker_of(adt), index).map_err(Refused::from),
            Ok(None) => {
                let node = match want {
                    Some(t) => tys.view().get(t).copied(),
                    None => None,
                };
                // A braced pointer-sized literal (`{ 1usize }`, `{ -1isize }`) skipped the
                // target-unaware ZIR literal fast path. When its explicit suffix
                // disagrees with the expected parameter type (e.g. `{ 1usize }` for `const B:
                // bool`), evaluate it at its own inferred type so `blaze-typeck` reports E0308
                // while preserving target-aware overflow checking.
                let digits = text.strip_prefix('-').map_or(text, str::trim_start);
                let ptr_lit_mismatch = parser::LexedStr::single_token(parser::Edition::CURRENT, digits)
                    .is_some_and(|(kind, _)| kind.is_literal())
                    && ((text.ends_with("usize") && node != Some(blaze_typeck::PNode::Uint(blaze_typeck::UintTy::Usize)))
                        || (text.ends_with("isize") && node != Some(blaze_typeck::PNode::Int(blaze_typeck::IntTy::Isize))));
                let eval_want_ty = |tys: &mut PortableTys<'_>| {
                    if ptr_lit_mismatch {
                        super::types::intern(tys, blaze_typeck::PNode::Infer)
                    } else {
                        want_ty(tys)
                    }
                };
                // Of a type the checker finds (`Infer`): an expression naming an item of the
                // body is still the body's constant, never read at the module, where the name
                // means another item; it is filed with its type left to the checker when that
                // type is its own (anon.rs `written_ty`: std's `Ipv4Addr` `Display`,
                // `DisplayBuffer::<{ LONGEST_IPV4_ADDR.len() }>::new()`), else refused by its
                // text.
                let local = self.body_anon(source, &marks, scope, node.unwrap_or(blaze_typeck::PNode::Infer), range, tys);
                match local {
                    Some(made) => made,
                    None => self.builder.const_term(tys, &self.scope_env(), text, range, &eval_want_ty),
                }
            }
        };
        match made {
            Ok(t) => self.instantiate(t, tys),
            Err(why) => {
                self.failed = Some(why);
                Err(Refused::Form { what, range })
            }
        }
    }

    /// A variant path has its own const representation. Its first token uses the
    /// same hygiene as the scalar expression we would otherwise copy.
    fn const_variant(
        &self,
        source: &str,
        text: &str,
        marks: &[(u32, blaze_zir::body::mark_site::TextMark)],
        scope: Option<lf::ScopeId>,
        range: Range,
    ) -> Result<Option<(LibKey, u32)>, Why> {
        if !text.contains("::") {
            return Ok(None);
        }
        let abs = text.starts_with("::");
        let rest = text.strip_prefix("::").unwrap_or(text);
        let mut segments = Covariant::new(CapVec::new(), self.mark_alloc);
        for word in rest.split("::").map(str::trim) {
            let ident = word.strip_prefix("r#").unwrap_or(word);
            if word != "$crate" && (ident.is_empty() || !ident.chars().all(|c| c == '_' || c.is_alphanumeric())) {
                return Ok(None);
            }
            with alloc = self.mark_alloc { segments.push(word); }
        }
        let Some((&first, rest)) = segments.as_slice().split_first() else { return Ok(None) };
        let offset = blaze_scope::expansion_origins::offset_in(source, first)
            .ok_or(Why::Unsupported("the first segment of an enum constant is outside the argument text", range))?;
        let mark = marks.binary_search_by_key(&offset, |m| m.0).ok().and_then(|i| marks.get(i)).map(|m| m.1);
        let site = super::item_site::marked_site(self.builder.resolver.names, mark, first, abs, self.env.module, range)?;
        let mut module = site.module;
        let mut dollar = site.dollar_crate;
        let mut absolute = abs;
        let mut through = None;
        if !abs {
            let (row, hit) = super::scope_table::value_prefix(
                &self.builder.resolver, self.locals, self.scope_owner(), self.env.module, scope.map(|s| s.0), first, false, crate::resolve::Ns::Value, mark, self.mark_alloc,
            ).map_err(|gap| Why::Unsupported(gap.form, range))?;
            if let Some(hit) = hit {
                let mut path = hit.path;
                with alloc = self.mark_alloc { path.extend_from_slice(rest); }
                through = Some(path);
                module = hit.at;
                absolute = hit.abs;
                dollar = hit.dollar;
            } else if let Some(row) = row {
                let Some(at) = row.module else { return Ok(None) };
                module = at;
            }
        }
        let segments = through.as_ref().map_or(segments.as_slice(), |path| path.as_slice());
        let found = self.builder.resolver.path_with(module, dollar, absolute, segments, crate::resolve::Ns::Value);
        Ok(match found {
            Ok(crate::resolve::Target { consumed, kind: crate::resolve::Kind::Variant { adt, index }, .. }) if usize::try_from(consumed) == Ok(segments.len()) => Some((adt, index)),
            Ok(_) | Err(_) => None,
        })
    }

    /// Whether the constant expression `text`, written in block `scope` of this body, names an
    /// item declared in the body ([`super::locals::Locals::find`] in either namespace, from
    /// that block outwards). Each identifier is asked (a number's digits and suffix are one
    /// token, never an identifier); one that only a block's glob `use` gives is not seen.
    fn names_body_item(&self, edition: parser::Edition, text: &str, scope: u32) -> bool {
        use super::locals::LocalNs;
        identifiers(edition, text).any(|ident| self.locals.find(self.scope_owner(), Some(scope), ident, LocalNs::Value).is_some() || self.locals.find(self.scope_owner(), Some(scope), ident, LocalNs::Type).is_some())
    }

    /// File a constant with its enclosing scope for block items, macro calls and
    /// expansion marks. The marks start relative to `source`, including its whitespace.
    fn body_anon(&self, source: &str, marks: &[(u32, blaze_zir::body::mark_site::TextMark)], scope: Option<lf::ScopeId>, ty: blaze_typeck::PNode, range: Range, tys: &mut PortableTys<'_>) -> Option<Result<PTy, Why>> {
        let edition = super::const_words::module_edition(self.builder.resolver.names, self.env.module);
        let text = source.trim();
        let inner = text.strip_prefix('{').and_then(|t| t.strip_suffix('}')).map_or(text, str::trim);
        // Macro names occupy neither the value nor the type namespace. Even a
        // module macro needs this body's textual cut when the call is replayed.
        let local = scope.is_some_and(|scope| {
            blaze_zir::nested::has_macro_call(inner) || self.names_body_item(edition, inner, scope.0)
        });
        if !local && marks.is_empty() {
            return None;
        }
        if !local {
            // A literal, inference hole or standalone const parameter already has a
            // contextual reading. None of these has an item path to resolve.
            let digits = inner.strip_prefix('-').map_or(inner, str::trim_start);
            if matches!(inner, "_" | "true" | "false")
                || self.env.params.iter().any(|(n, _)| *n == Name::of(inner))
                || parser::LexedStr::single_token(edition, digits).is_some_and(|(kind, _)| kind.is_literal())
            {
                return None;
            }
            // An expression that names nothing (`12 - 4`, chacha20's `32 - $r` from a
            // `literal` fragment): its marks place no name, so it is read where an unmarked
            // one is, with no block. Hygiene (the Reference, "Macros by example", "Hygiene")
            // is about where names resolve. Before (tempo t1935d, 7 lines; ladder
            // legacy_const_anon_arg_run), such an argument had no path to take a block from
            // (`scope_within`) and was refused "whose enclosing block is missing".
            if identifiers(edition, inner).next().is_none() {
                return None;
            }
        }
        let Some(scope) = scope else {
            return Some(Err(Why::Unsupported("an anonymous constant with marked tokens whose enclosing block is missing", range)));
        };
        // Keep braces belonging to the expression: its block may declare its own items.
        let (Ok(leading), Ok(len)) = (u32::try_from(source.len() - source.trim_start().len()), u32::try_from(text.len())) else {
            return Some(Err(Why::Unsupported("an anonymous constant past the source offset limit", range)));
        };
        let marks = trim_marks(marks, leading, len);
        // `Self` where it is a ground type (`Self::BITS` in `impl DecodeValue for u128`) is no
        // parameter: the constant is filed with it in scope. A generic parameter, or a `Self`
        // that is not ground, leaves the expression with no value here.
        let self_ = super::const_open::ground_self(tys.view(), &self.scope_env(), edition, text);
        if self_.is_none() && super::anon::named(edition, text, self.env.params).any() {
            return Some(Err(Why::Unsupported("a constant expression over a generic parameter", range)));
        }
        let Some(ask) = super::anon::Ask::in_body(self.env.module, ty, edition, text, self.scope_owner(), scope.0, self_) else {
            // A type with no written name (not `bool`, `char` or an integer): no item text
            // can be made of it, refused by the expression's name.
            return Some(Err(Why::ConstPath(Box::from(text), range)));
        };
        let ask = ask.attach_marks(marks, leading, self.mark_alloc);
        let need = ask.need;
        let bits = match super::anon::body_value(self.builder.heads, ask, range) {
            Ok(bits) => bits,
            Err(why) => return Some(Err(why)),
        };
        let val_ty = if ty == blaze_typeck::PNode::Infer {
            super::types::Heads::const_ty(self.builder.heads, need).unwrap_or(ty)
        } else {
            ty
        };
        Some(super::types::intern(tys, val_ty).and_then(|t| self.builder.intern_value(tys, self.env.module, text, t, bits, range)))
    }

    /// The free fn a call's plain-path callee `path` names, resolved as [`BodyTypes::arg_param`]
    /// resolves a path (the module's names at the path's own spelling and site): `None` for
    /// any other item, a path a generic parameter or a block of the body may name, or a path
    /// the module does not resolve whole. Those are the checker's to read (blaze-typeck
    /// rules/legacy_const.rs reads its own callee).
    fn legacy_callee(&self, view: &ZirBodyView<'_>, path: blaze_typeck::PathIdx) -> Result<Option<LibKey>, Why> {
        use crate::resolve::{Kind, Ns};
        let Ok((abs, texts, segs, range)) = super::types::path_texts_of(view, path, false) else { return Ok(None) };
        let Some(&first) = texts.first() else { return Ok(None) };
        if segs.iter().any(|s| !matches!(s.kind, lf::SegKind::Ident | lf::SegKind::Crate | lf::SegKind::DollarCrate | lf::SegKind::SelfMod | lf::SegKind::Super)) {
            return Ok(None);
        }
        if self.env.params.iter().any(|(n, _)| *n == Name::of(first)) {
            return Ok(None);
        }
        if self.locals.head(self.scope_owner()).is_some() {
            return Ok(None);
        }
        if let Some(b) = self.locals.body(self.scope_owner()) {
            if b.rows.iter().any(|r| r.name == first || r.name == super::glob_uses::GLOB) {
                return Ok(None);
            }
        }
        let site = super::item_site::written_site(&self.builder.resolver, self.builder.marks, self.env.module, view, path, abs, first, range)?;
        let Ok(found) = self.builder.resolver.path_with(site.module, site.dollar_crate, abs, texts.as_slice(), Ns::Value) else { return Ok(None) };
        if usize::try_from(found.consumed) != Ok(texts.len()) || !matches!(found.kind, Kind::Fn) {
            return Ok(None);
        }
        Ok(Some(found.key))
    }

    /// The declared type of the const parameter that the argument at `at` fills, when the
    /// path's segment names an item this body's module resolves (the Reference, "Generic
    /// parameters", "Const generics": an argument's type is its parameter's): a free fn's, an
    /// ADT's, a trait's (its arguments follow `Self`) or a type alias's const parameters, as
    /// its head filed them ([`super::types::Heads::const_params`]). A head not made yet is
    /// [`Why::Need`] (the driver makes it and converts again, `lower_at`). `None`: the type is
    /// the checker's to find: a value member after an anchor or a generic parameter, an associated
    /// item (`Ty::f::<{..}>`), or a path whose first segment a block of the body may name (a
    /// local item, a named or glob import), which the module's names do not see.
    fn arg_param(&self, view: &ZirBodyView<'_>, at: ArgAt) -> Result<Option<PTy>, Why> {
        use crate::resolve::{Kind, Ns};
        use super::types::{Bounded, Heads};
        // Resolve the anchor's trait at its own spelling, including a macro's `$crate`.
        // Both ArgAt and the GAT head number own parameters from zero and erase lifetimes.
        if let Some((path, name)) = gat_segment(view, at)? {
            let (abs, names, _, r) = super::types::path_texts(view, path)?;
            let Bounded::Trait(owner) = self.builder.bound_target(&self.scope_env(), view, path, abs, &names, r)? else { return Ok(None) };
            let heads = self.builder.heads;
            if !heads.trait_has_assoc(owner, name).ok_or(Why::Need(owner))? {
                return Ok(None);
            }
            let Some(params) = heads.assoc_const_params(owner, name) else {
                return if !heads.trait_members_made(owner) {
                    Err(Why::Need(owner))
                } else {
                    Err(Why::Unsupported("a generic associated type whose declared const parameters are missing", r))
                };
            };
            return Ok(params.iter().find(|(i, _)| *i == at.index).map(|&(_, ty)| ty));
        }
        let Ok((abs, texts, segs, range)) = super::types::path_texts_of(view, at.path, false) else { return Ok(None) };
        let Ok(seg) = usize::try_from(at.segment) else { return Ok(None) };
        if seg >= texts.len() || segs.iter().take(seg + 1).any(|s| !matches!(s.kind, lf::SegKind::Ident | lf::SegKind::Crate | lf::SegKind::DollarCrate | lf::SegKind::SelfMod | lf::SegKind::Super)) {
            return Ok(None);
        }
        let Some(upto) = texts.get(..=seg) else { return Ok(None) };
        let ns = if seg + 1 == texts.len() { Ns::Value } else { Ns::Type };
        let mark = super::item_site::path_mark(self.builder.marks, view, at.path, range)?;
        let (owner, scope) = match self.locals.scope_or_declared(self.scope_owner(), view.path(at.path)?.scope.map(|s| s.0)) {
            Some((o, s)) => (o, Some(s)),
            None => (self.scope_owner(), None),
        };
        let Some(resolved) = super::world_paths::resolve_body_path(
            &self.builder.resolver,
            self.locals,
            owner,
            self.env.module,
            self.env.params,
            self.env.consts,
            scope,
            abs,
            upto,
            ns,
            mark,
            self.mark_alloc,
        )
        .map_err(|gap| Why::Unsupported(gap.form, range))?
        else {
            return Ok(None);
        };
        if usize::try_from(resolved.consumed).ok() != Some(upto.len()) {
            return Ok(None);
        }
        let found = resolved.target;
        let index = match found.kind {
            Kind::Trait => at.index + 1,
            Kind::Fn | Kind::Struct | Kind::Enum | Kind::Union | Kind::TypeAlias => at.index,
            Kind::Module | Kind::Const | Kind::Static | Kind::TraitAlias | Kind::Variant { .. } | Kind::Macro | Kind::Builtin(..)
            | Kind::WideInt { .. } | Kind::Other(..) => return Ok(None),
        };
        let Some(consts) = super::types::Heads::const_params(self.builder.heads, found.key) else { return Err(Why::Need(found.key)) };
        // No const parameter at that place: the checker's to report (E0747), with its own
        // reading of the arguments.
        Ok(consts.iter().find(|(i, _)| *i == index).map(|&(_, t)| t))
    }
}

/// The trait path and associated type of an argument on `Out` in `<T as Tr>::Out::<A>::x`.
fn gat_segment(view: &ZirBodyView<'_>, at: ArgAt) -> Result<Option<(blaze_typeck::PathIdx, Name)>, lf::BadRow> {
    if at.segment == 1 {
        if let [first, assoc, _] = view.segments(view.path(at.path)?)? {
            if let lf::Segment { kind: lf::SegKind::Anchor, trait_: Some(tr), .. } = lf::Segment::decode(*first)? {
                if let Some(name) = lf::Segment::decode(*assoc)?.name {
                    if let lf::TypeRef::Path(path) = view.ty(tr)? {
                        return Ok(Some((path, Name(view.name(name)?))));
                    }
                }
            }
        }
    }
    Ok(None)
}

/// The block of the first path written inside `at` (an expression's range), which is the
/// block the expression's names are read in; `None` when no path is written there (the
/// expression names nothing).
fn scope_within(view: &ZirBodyView<'_>, at: blaze_zir::body::BodyRange) -> Result<Option<lf::ScopeId>, Refused> {
    for p in 0..view.paths.len() {
        let Ok(index) = u32::try_from(p) else {
            return Err(Refused::Form { what: "a body past the path index limit", range: view.site(at)? });
        };
        let p = blaze_typeck::PathIdx(index);
        let r = view.path_range(p)?;
        if at.cover(r) == Some(at) {
            if let Some(scope) = view.path(p)?.scope {
                return Ok(Some(scope));
            }
        }
    }
    Ok(None)
}

/// Lowers and converts the body of the free fn `item`, making the heads its written types need.
/// `prepared` is the build's one set of prepared macro definitions (each kept by its item's
/// key), shared by every body the build lowers.
pub fn lower_fn<'n, S: NamesSource<'n>>(names: S, prepared: &Prepares<'n>, keys: &mut Keys, store: &mut Store<'n>, item: LibKey) -> Result<Body<'n>, BodyError> {
    lower_fn_into(names, prepared, keys, store, item, None)
}

/// Where a lowering's types go: THE ONE SEAM between the paths (rule 78), each tested equal
/// by the cost test (crates/blaze-ladder/tests/front2_tables_cost.rs: equal answers).
enum TypesInto<'t> {
    /// A fresh overlay of the store's table each round; the body keeps its own part.
    Overlay,
    /// The store's own table (the seeded path: a body's private store over stable columns).
    Store,
    /// Another, finished table (`lower_again`).
    Again(&'t mut PortableTys<'static>),
}

/// Lowers `body`'s fn again, its types into `into` (a copy of `store.tys` made after every
/// head it needs: a head it would still need is a refusal), for a driver that reads every
/// body and record from one table (the run path's seam). The returned body's own `tys` is
/// empty: its types are `into`'s.
pub fn lower_again<'n, S: NamesSource<'n>>(names: S, prepared: &Prepares<'n>, keys: &mut Keys, store: &mut Store<'n>, body: &Body<'n>, into: &mut PortableTys<'static>) -> Result<Body<'n>, BodyError> {
    if let Some(text) = body.expanded_text {
        let subst = body.param_subst.as_ref().map(|(orig, args)| (*orig, args.as_slice()));
        return lower_body_with_text(names, prepared, keys, store, body.item, body.owner, text, subst, Some(into));
    }
    match keys.library_in(names, body.owner) {
        Some(lib) => lower_fn_into(names, prepared, keys, store, lib, Some(into)),
        None => lower_member_into(names, prepared, keys, store, body.owner, Some(into)),
    }
}

/// The rows from `marks_in` are ordered by offset. Keep the trimmed range for rebasing when copied.
pub(super) fn trim_marks(
    marks: &[(u32, blaze_zir::body::mark_site::TextMark)],
    leading: u32,
    len: u32,
) -> &[(u32, blaze_zir::body::mark_site::TextMark)] {
    let first = marks.partition_point(|&(start, _)| start < leading);
    let tail = marks.get(first..).unwrap_or_default();
    let keep = tail.partition_point(|&(start, _)| start - leading < len);
    tail.get(..keep).unwrap_or_default()
}

fn copy_scratch<'a, T: Copy>(src: &[T]) -> Covariant<'a, CapVec<T>> using alloc: Alloc<'a> {
    Covariant::new(CapVec::from_slice(src), alloc)
}

/// Lowers `owner`'s body from rewritten item text `text` (produced by `inline for` unrolling),
/// optionally substituting generic parameter indices with concrete `subst` arguments from `orig`.
pub(crate) fn lower_body_with_text<'n, S: NamesSource<'n>>(
    names: S,
    prepared: &Prepares<'n>,
    keys: &mut Keys,
    store: &mut Store<'n>,
    item: LibKey,
    owner: ItemKey,
    text: &'n str,
    param_subst: Option<(ItemKey, &[PTy])>,
    into: Option<&mut PortableTys<'static>>,
) -> Result<Body<'n>, BodyError> {
    let head_key = param_subst.map_or(owner, |(orig, _)| orig);
    let head = store.fns.get(&head_key).ok_or(BodyError::NoHead(head_key))?;
    let krate = names.crate_of(head.lib).ok_or(BodyError::NoText(head.lib))?;
    let alloc = store.work_alloc();
    let container = head.container;
    let at = Enclosing { item, owner, krate, module: head.module, text, marks: None };
    let site = Site::from_head(at, head_key, head, alloc);
    let subst_slice = param_subst.map(|(_, args)| args);
    let mut body = lower_at(names, prepared, keys, store, site, into, subst_slice, parser::Extensions::RECORDS)?;
    body.expanded_text = Some(text);
    if let Some((orig, args)) = param_subst {
        let store_alloc = store.work_alloc();
        let kept_args = OwnedVec::from_slice_in(args, store_alloc);
        body.param_subst = Some((orig, kept_args));
        body.params.clear();
        if let Some(spec_head) = store.fns.get(&owner) {
            body.self_ = spec_head.self_;
        }
    }
    complete_member(names, keys, store, container, &mut body)?;
    Ok(body)
}

fn lower_fn_into<'n, S: NamesSource<'n>>(names: S, prepared: &Prepares<'n>, keys: &mut Keys, store: &mut Store<'n>, item: LibKey, into: Option<&mut PortableTys<'static>>) -> Result<Body<'n>, BodyError> {
    let krate = names.crate_of(item).ok_or(BodyError::NoText(item))?;
    let owner = checker_of(item);
    // The body's tokens keep their expansion marks. Its generic names, types and bounds
    // have already been resolved at their declaration in the function head.
    let (module, text, marks) = match store.locals.head(owner) {
        Some(h) => (h.module, h.text, h.marks),
        None => {
            let it = names.text_of(item).ok_or(BodyError::NoText(item))?;
            let marks = super::item_site::item_marks(names, item, it.text).map_err(|e| BodyError::Generics { item, why: e.why() })?;
            (it.module, it.text, marks)
        }
    };
    if !store.fns.contains_key(&owner) && into.is_none() {
        store.ensure(names, keys, Want::Fn(item)).map_err(|error| BodyError::Head { item, error })?;
    }
    let head = store.fns.get(&owner).ok_or(BodyError::NoHead(owner))?;
    let alloc = store.work_alloc();
    let at = Enclosing { item, owner, krate, module, text, marks };
    let site = Site::from_head(at, owner, head, alloc);
    lower_at(names, prepared, keys, store, site, into, None, parser::Extensions::NONE)
}

/// Lowers and converts the body of the member fn `key` of a trait or an impl, in the env its
/// head was made in ([`FnHead`]: the Reference's rule, Items > Generics and Implementations:
/// the container's generic parameters are in scope in its associated items, before the item's
/// own; `Self` is the implementing type in an impl, and the trait's implicit type parameter,
/// index 0, in a trait). A trait's fn's head must be made (a callee the checker picked always
/// has one); an impl's fn's is made here when it is not yet ([`Want::MemberFn`]).
pub fn lower_member<'n, S: NamesSource<'n>>(names: S, prepared: &Prepares<'n>, keys: &mut Keys, store: &mut Store<'n>, key: ItemKey) -> Result<Body<'n>, BodyError> {
    lower_member_into(names, prepared, keys, store, key, None)
}

fn lower_member_into<'n, S: NamesSource<'n>>(names: S, prepared: &Prepares<'n>, keys: &mut Keys, store: &mut Store<'n>, key: ItemKey, into: Option<&mut PortableTys<'static>>) -> Result<Body<'n>, BodyError> {
    // A member's head is made when it is used: a body asked before any check typed a call of
    // it (drop glue, an impl's fn a trait question selected, a trait's provided method) makes
    // it here, by the want that makes it (`member_head_want`), its container's head first.
    if !store.fns.contains_key(&key) && !store.fn_gaps.contains_key(&key) {
        if let Some(want) = super::heads::member_head_want(names, keys, key) {
            store.ensure(names, keys, want).map_err(|error| BodyError::Head { item: want.key(), error })?;
        } else if let Some(&want) = store.where_const_owners.get(&key) {
            store.ensure_where_const_head(names, keys, key).map_err(|error| BodyError::Head { item: want.key(), error })?;
        }
    }
    let (head_lib, head_text, head_text_inline, head_has_body) = match store.fns.get(&key) {
        Some(head) => (head.lib, head.text, head.text_inline, head.has_body),
        // A head refused is its `fn_gaps` row (`Store::member_fn_head` files it and lets the
        // container's head go on): that reason, never "no head" (census r16: 455 fns of tempo
        // were `NoHead` whose head had been refused for a reason of its own).
        None => return Err(refused_head(names, keys, store, key)),
    };
    if !head_has_body {
        return Err(BodyError::NoBody(key));
    }
    if head_text_inline {
        store.ensure_field_default_site(names, head_lib, key, head_text).map_err(|why| BodyError::Record { item: head_lib, owner: key, why })?;
    }
    let head: &FnHead<'n> = match store.fns.get(&key) {
        Some(head) => head,
        None => return Err(refused_head(names, keys, store, key)),
    };
    let krate = names.crate_of(head.lib).ok_or(BodyError::NoText(head.lib))?;
    // The marks of the member's text, as its head read them (heads/member_fn.rs, heads.rs
    // `trait_members`): the expansion of the call in the container's body that wrote it, or
    // else the container's own (front2 item_site.rs `head_marks`). A derived impl's `default`
    // writes `crate::default::Default::default()`, its `crate` core's only by its mark.
    let marks = if head.text_inline {
        store.anon_marks.get(&key).copied()
    } else {
        match keys.origin(key) {
            Some(Origin::Member { kind: MemberKind::Anon, .. }) => store.anon_marks.get(&key).copied(),
            Some(Origin::Member { kind, name, .. }) => {
                let item_kind = match kind {
                    MemberKind::Fn => blaze_surface::ItemKind::Function,
                    MemberKind::Const => blaze_surface::ItemKind::Const,
                    MemberKind::Type => blaze_surface::ItemKind::TypeAlias,
                    // A constructor has no text of its own and no body.
                    MemberKind::Ctor | MemberKind::Anon => return Err(BodyError::NoBody(key)),
                };
                super::item_site::head_marks(names, head.lib, name, item_kind, head.text).map_err(|lost| BodyError::Record { item: head.lib, owner: key, why: lost.why() })?
            }
            // A head in `store.fns` under a key front2 never filed as a member: lowered here only
            // by a caller's mistake (a free fn is `lower_fn`'s).
            Some(Origin::Item(_)) | None => {
                let why = Why::Program(format!("{key:?} has a head but is filed as no member of a trait, an impl or a module (a free fn is lowered by `lower_fn`)").into_boxed_str(), Range::new(0, 0));
                return Err(BodyError::Record { item: head.lib, owner: key, why });
            }
        }
    };
    let alloc = store.work_alloc();
    let at = Enclosing { item: head.lib, owner: key, krate, module: head.module, text: head.text, marks };
    let site = Site::from_head(at, key, head, alloc);
    let container = head.container;
    let mut body = lower_at(names, prepared, keys, store, site, into, None, parser::Extensions::NONE)?;
    complete_member(names, keys, store, container, &mut body)?;
    Ok(body)
}

fn complete_member<'n, S: NamesSource<'n>>(names: S, keys: &mut Keys, store: &mut Store<'n>, container: Option<ItemKey>, body: &mut Body<'n>) -> Result<(), BodyError> {
    // The body's own trait is in scope in it, imported or not (own_trait.rs: `impl
    // core::hash::Hash for X { .. self.field.hash(state) .. }`); `traits` stays sorted.
    if let Some(c) = container {
        if matches!(store.trait_defs.probe(c), super::heads::CacheHit::Unknown) && store.impl_or_provisional(c).is_none() {
            if let Some(lib) = keys.library_in(names, c) {
                let parent_want = match names.detail_of(lib) {
                    Some(blaze_surface::ItemDetail::Impl) => Some(Want::Impl(lib)),
                    Some(blaze_surface::ItemDetail::Trait) => Some(Want::Head(lib)),
                    Some(blaze_surface::ItemDetail::Fn { .. } | blaze_surface::ItemDetail::Struct | blaze_surface::ItemDetail::Enum
                    | blaze_surface::ItemDetail::Union | blaze_surface::ItemDetail::TraitAlias | blaze_surface::ItemDetail::Const { .. }
                    | blaze_surface::ItemDetail::Static { .. } | blaze_surface::ItemDetail::TypeAlias | blaze_surface::ItemDetail::Mod { .. }
                    | blaze_surface::ItemDetail::Use { .. } | blaze_surface::ItemDetail::ExternCrate { .. } | blaze_surface::ItemDetail::ExternBlock { .. }
                    | blaze_surface::ItemDetail::MacroRules { .. } | blaze_surface::ItemDetail::MacroDef | blaze_surface::ItemDetail::MacroCall { .. }
                    | blaze_surface::ItemDetail::Variant { .. } | blaze_surface::ItemDetail::Field { .. } | blaze_surface::ItemDetail::Error
                    | blaze_surface::ItemDetail::Unhandled { .. }) | None => None,
                };
                if let Some(parent_want) = parent_want {
                    store.ensure(names, keys, parent_want).map_err(|error| BodyError::Head { item: lib, error })?;
                }
            }
        }
    }
    if let Some(own) = super::own_trait::of_member(names, keys, store, container).map_err(|e| BodyError::NoHead(e.0))? {
        if let Err(at) = body.traits.binary_search(&own) {
            body.traits.insert_shift_in(at, own);
            body.blocks.add(own, store.work_alloc());
        }
    }
    Ok(())
}

/// Why the member `key` has no head in the store: its head was refused (its `fn_gaps` row,
/// named with its container: [`BodyError::Head`]), else no want made it ([`BodyError::NoHead`]:
/// a key whose container's head was never made, or that is no trait's or impl's member).
fn refused_head<'n, S: NamesSource<'n>>(names: S, keys: &Keys, store: &Store<'n>, key: ItemKey) -> BodyError {
    let Some(why) = store.fn_gaps.get(&key) else { return BodyError::NoHead(key) };
    // A gap is filed only by a container's head being made, so its container has a library
    // key; one that has none is no member front2 filed, and has no head.
    let Some(Origin::Member { container, .. }) = keys.origin(key) else { return BodyError::NoHead(key) };
    let Some(lib) = keys.library_in(names, *container) else { return BodyError::NoHead(key) };
    // `Why` is no `Clone` (it holds a resolver's error): the gap's words, as world_items.rs
    // `fn_row` files a refused head.
    let said = Why::Program(format!("member {key:?}: its head was refused: {why:?}").into_boxed_str(), Range::new(0, 0));
    BodyError::Head { item: lib, error: HeadError::item(lib, said) }
}

/// Where a body is lowered: its item (a member's is its container), its checker key, text and
/// the names its types are read with.
struct Site<'n> {
    at: Enclosing<'n>,
    /// Checker key whose head regions (`Store::regions`) hold this fn's declared `where` bounds.
    regions_owner: ItemKey,
    /// Enclosing trait or impl container (`FnHead::container`), for `Self` / impl-trait / container bounds.
    container: Option<ItemKey>,
    params: OwnedVec<'static, (Name, u32)>,
    /// The const generic parameters among `params` ([`Env::consts`]).
    consts: Covariant<'static, CapVec<(u32, PTy)>>,
    bounds: Covariant<'static, CapVec<ParamBound>>,
    self_: SelfTy,
    self_assoc: Covariant<'static, CapVec<(Name, PTy)>>,
}

impl<'n> Site<'n> {
    fn from_head(at: Enclosing<'n>, regions_owner: ItemKey, head: &FnHead<'n>, alloc: Alloc<'static>) -> Self {
        Self {
            at,
            regions_owner,
            container: head.container,
            params: OwnedVec::from_slice_in(&head.params, alloc),
            consts: with alloc = alloc { copy_scratch(&head.consts) },
            bounds: with alloc = alloc { copy_scratch(&head.bounds) },
            self_: head.self_,
            self_assoc: with alloc = alloc { copy_scratch(&head.self_assoc) },
        }
    }
}

/// The gate of a base-less struct expression `S { a: 1, .. }` (RFC 3681,
/// `default_field_values`): on unasked in a blaze edition (the crate's `std` is bstd, D126);
/// in a Rust edition it needs `#![feature(default_field_values)]` at the crate root
/// (`NamesSource::has_feature`, as front2/heads.rs `field_default_allowed`), refused without
/// it, naming the feature, at the expression.
fn defaults_gate<'n, S: NamesSource<'n>>(names: S, krate: usize, typeck: &TypeckBody) -> Result<(), Why> {
    let Some(i) = typeck.exprs.iter().position(|e| matches!(e, blaze_typeck::Expr::Struct { base: blaze_typeck::StructBase::Defaults, .. })) else {
        return Ok(());
    };
    let range = typeck.expr_ranges.get(i).map_or(Range::new(0, 0), |r| Range::new(r.start, r.end));
    match (names.std_is(krate), names.has_feature(krate, "default_field_values")) {
        (Some(blaze_unit_graph::StdIs::Bstd(_)), _) | (Some(blaze_unit_graph::StdIs::Rust), Some(true)) => Ok(()),
        (Some(blaze_unit_graph::StdIs::Rust), Some(false)) => Err(Why::Program(
            Box::from("a struct expression with `..` and no base needs `#![feature(default_field_values)]` at the crate root in a Rust edition (on unasked in a blaze edition)"),
            range,
        )),
        (Some(blaze_unit_graph::StdIs::Rust), None) => {
            Err(Why::Program(Box::from("a struct expression with `..` and no base: the crate root's features are not answered"), range))
        }
        (None, _) => Err(Why::Program(Box::from("a struct expression with `..` and no base: the crate's edition (which `std` it names) is not answered"), range)),
    }
}

/// How many bodies a local item can be declared inside, one in another, for [`body_at`]: a
/// chain longer than this is no program's (each level is a body's block in its enclosing
/// body's text); one longer is not placed (`line!()` refused by name), never cut short.
const MOST_LOCAL_LEVELS: usize = 64;

/// Where the body lowered from `text` under `item` (checker key `owner`) stands in its file
/// (body_host.rs [`super::body_host::BodyAt`]): the library body the names place, the free fn
/// or member whose body `text` is ([`super::locals::library_item_or_member`]: a member by its
/// container, kind and name), at 0; a local item's, its outermost
/// enclosing library body's, at the local's place in it, walked out through each enclosing
/// body's [`super::locals::LocalHead::range`] (rule 71: item-relative to the end). A local a
/// macro call wrote ([`super::locals::LocalHead::copied`]) is placed at that call: every call
/// in its copy is (core `line!`: "the first macro invocation leading up to the expansion"), so
/// the offsets inside it are dropped. `None`: no library body (an anonymous constant's
/// rendering, a chain past [`MOST_LOCAL_LEVELS`]).
fn body_at<'n, S: NamesSource<'n>>(names: S, keys: &Keys, store: &Store<'n>, at: Enclosing<'n>, direct: Option<LibKey>) -> Option<super::body_host::BodyAt<'n>> {
    if let Some(lib) = direct {
        return Some(super::body_host::BodyAt { lib, off: 0, sub: 0, fixed: false, edits: &[] });
    }
    let Enclosing { item, owner, text, .. } = at;
    let mut key = owner;
    let mut off = 0u32;
    let mut fixed = false;
    for _ in 0..MOST_LOCAL_LEVELS {
        let Some(h) = store.locals.head(key) else {
            if let Some(ha) = store.locals.head_anon(key) {
                let header_off = names
                    .seeded_text_of(ha.owner_item)
                    .and_then(|it| it.impl_header.and_then(|hdr| blaze_scope::expansion_origins::offset_in(it.text, hdr)))
                    .unwrap_or(0);
                if let Some((_, _, root_call_offset)) = ha.expansion {
                    let base = header_off.checked_add(root_call_offset)?;
                    return Some(super::body_host::BodyAt { lib: ha.owner_item, off: base, sub: 0, fixed: true, edits: &[] });
                }
                let base = header_off.checked_add(ha.expr_offset)?;
                if fixed {
                    let rel = super::anon::orig_offset(ha.edits, off.checked_sub(ha.prefix)?)?;
                    return Some(super::body_host::BodyAt { lib: ha.owner_item, off: base.checked_add(rel)?, sub: 0, fixed: true, edits: &[] });
                }
                if let Some(rel) = off.checked_sub(ha.prefix) {
                    let rel = super::anon::orig_offset(ha.edits, rel)?;
                    return Some(super::body_host::BodyAt { lib: ha.owner_item, off: base.checked_add(rel)?, sub: 0, fixed: false, edits: &[] });
                }
                let sub = ha.prefix.checked_sub(off)?;
                return Some(super::body_host::BodyAt { lib: ha.owner_item, off: base, sub, fixed: false, edits: ha.edits });
            }
            // A library body: the lowered body itself (a free fn: its item; a member: the member
            // whose text it is, never its container, whose first byte is not the member's), or
            // the enclosing body a local was declared in, lowered from its own item's or
            // member's text.
            // A MEMBER by its container, kind and name (locals.rs `library_item_or_member`), never
            // by its text's slice: tempo's check refused `line!()` in 167 bodies, every one a
            // method, none of its free fns (tracing's callsite statics in `handle_tip`, `run`,
            // ..: rt-loop a2210; blaze-cli engine_check_tests.rs
            // `engine_check_checks_a_tracing_event_in_a_method`).
            let lib = if key == owner {
                match keys.library_in(names, owner) {
                    Some(lib) if lib == item => item,
                    Some(_) | None => super::locals::library_item_or_member(names, keys, item, owner, text)?,
                }
            } else {
                match keys.library_in(names, key) {
                    Some(lib) => lib,
                    None => {
                        let head = store.fns.get(&key)?;
                        super::locals::library_item_or_member(names, keys, head.lib, key, head.text)?
                    }
                }
            };
            return Some(super::body_host::BodyAt { lib, off, sub: 0, fixed, edits: &[] });
        };
        if h.copied {
            off = h.range.start;
            fixed = true;
        } else {
            off = off.checked_add(h.range.start)?;
        }
        key = h.enclosing;
    }
    None
}

#[expect(clippy::too_many_arguments, reason = "internal body lowering entry point")]
fn lower_at<'n, S: NamesSource<'n>>(names: S, prepared: &Prepares<'n>, keys: &mut Keys, store: &mut Store<'n>, site: Site<'n>, mut into: Option<&mut PortableTys<'static>>, param_subst: Option<&[PTy]>, extra_extensions: parser::Extensions) -> Result<Body<'n>, BodyError> {
    let Site { at: enclosing, regions_owner, container, params, consts, bounds, self_, self_assoc } = site;
    let Enclosing { item, owner, krate, module, text, marks } = enclosing;
    // The body's local items keep these marks for their own heads and bodies (locals.rs
    // `LocalHead::marks`).
    let text_marks = marks;
    // Proved once that `text` is a slice of the text its marks are of (rule 74): the lowering
    // takes its text from the proof.
    let marks = match marks {
        Some(m) => Some(blaze_zir::body::mark_site::ItemMarks::of(text, m).map_err(|miss| BodyError::Record { item, owner, why: Why::Program(format!("{miss}").into_boxed_str(), Range::new(0, 0)) })?),
        None => None,
    };
    // The store's per-body work allocator: the body, its types and its block traits are kept for the check.
    let alloc = store.work_alloc();
    let edition = names.edition_of(krate).ok_or(BodyError::NoText(item))?;
    let atoms = names.cfg_atoms(krate).ok_or(BodyError::NoText(item))?;

    // The body's blocks the names library made modules: a call in one, written by hand or by
    // an expansion, reads its path there (scoped.rs `body_blocks`). Uses `store.locals.body_block_modules`
    // so top-level items/members, local fns/consts/statics whose blocks the names library wrote
    // (`Locals::library_twin`), AND head-level anonymous constants mapped onto their enclosing item
    // all resolve block-local items and macro imports.
    let (blocks, scope_body) = names.crate_key(krate).map_or((None, None), |crate_key| {
        let nested = with alloc = alloc { blaze_zir::nested::scan(text) };
        let (hand, body) = store.locals.body_block_modules(names, keys, crate_key, item, owner, text, &nested, alloc);
        (hand.map(|hand| super::scoped::body_blocks_from(crate_key, nested, hand, alloc)), body)
    });
    // Only solved names have no read recorder or record error log. Over records, repeat
    // seeded_text_of, each_member and every candidate's read_member_body at their old sites.
    // A local twin or a head anonymous constant can own blocks at a different source offset.
    let direct = scope_body.filter(|&lib| {
        if names.solved().is_none() || store.locals.head(owner).is_some() || store.locals.head_anon(owner).is_some() {
            return false;
        }
        match keys.origin(owner) {
            Some(Origin::Item(k)) => *k == item && lib == item,
            Some(Origin::Member { container, kind: MemberKind::Fn | MemberKind::Const, .. }) => {
                matches!(keys.origin(*container), Some(Origin::Item(k)) if *k == item)
                    && store.locals.head(*container).is_none()
                    && store.fns.get(&owner).is_some_and(|h| !h.text_inline && core::ptr::eq(h.text, text))
            }
            Some(Origin::Member { kind: MemberKind::Type | MemberKind::Ctor | MemberKind::Anon, .. }) | None => false,
        }
    });
    // The crate's host, the one item-level expansion answers from (census 13, brief 13): env,
    // includes, proc macros; `NoHost` refused them all.
    // Placed by the body it is (a local item's: its enclosing item's), so `line!()` in a local
    // static's initializer counts where the static is (tempo rt-loop a2000: tracing's callsite
    // statics, checked as bodies of their own, were placed at their local key: refused).
    let at = body_at(names, keys, store, enclosing, direct);
    // A block's lexical walk applies the enclosing body's cut on the way out.
    // Using the block itself as owner keeps ScopedBy from jumping to its parent.
    let (macro_module, macro_owner) = match store.locals.anon_macro_context(owner) {
        Some(AnonMacroContext::Block(block)) => (block, block),
        Some(AnonMacroContext::Head(lib)) => (module, lib),
        Some(AnonMacroContext::Body(outer)) => {
            let lib = store.fns.get(&outer)
                .and_then(|head| store.locals.library_body(names, keys, head.lib, outer, head.text))
                .or_else(|| keys.library_in(names, outer))
                .unwrap_or(item);
            (module, lib)
        }
        None => (module, scope_body.or_else(|| at.map(|place| place.lib)).unwrap_or(item)),
    };
    // A shared preparation may have been built by a Rust caller without a library mark.
    let blaze_edition = names.blaze_edition(krate);
    let strict = blaze_expand::denies_rust_macros(blaze_edition);
    let scoped = BodyMacros {
        scope: ScopedBy {
            names, module: macro_module, prepared: (!strict).then_some(prepared),
            blocks: blocks.as_ref().map(super::scoped::BodyBlocks::modules),
        }.with_owner(macro_owner),
        library: move |key| strict && super::body_host::library_macros(names, key),
    };
    let arena = blaze_own::Erased::new(store.locals.frame);
    let includes = super::body_host::IncludeFiles::new(arena.bump());
    let mut included_sites = Covariant::new(blaze_hash::cap::Map::new(), arena.bump().alloc());
    let host = super::body_host::BodyHost::of_body(names, store.sources, krate, item, at, module, Some(&includes), alloc);
    let body_sources = store.sources;
    let record = |why: Why| BodyError::Record { item, owner, why };
    let malformed = |cause| record(Why::body_source(item, cause));
    let (lowered, mut findings, calls) = with_expander(&scoped, host, alloc, |expand| {
        let mut values = ModuleValues { names, module, store: &mut *store, keys: &mut *keys, failed: None, krate, item, owner, text, blocks: None };
        let extensions = super::body_host::item_extensions(names, krate, item).with(extra_extensions);
        let context = if matches!(self_, SelfTy::Trait(_)) {
            blaze_zir::body::ItemContext::Trait
        } else {
            blaze_zir::body::ItemContext::TopLevel
        };
        let mut crate_cfg = CrateCfg::of(names, krate, atoms).for_parser();
        let lowered = {
            let mut tracked = includes.track(expand, &mut included_sites);
            match marks {
                Some(marks) => blaze_zir::body::lower_body_expanding_marked_in_context_with_extensions(marks, edition, context, extensions, &mut crate_cfg, &mut values, &mut tracked, alloc),
                None => blaze_zir::body::lower_body_expanding_in_context_with_extensions(text, edition, context, extensions, &mut crate_cfg, &mut values, &mut tracked, alloc),
            }
        };
        // D111: a body call's proc-macro read outside the member is a finding at the call, filed
        // through the item host's one filing (body_left.rs), whatever the body's own outcome.
        if let Some(sources) = body_sources {
            let file_read = !expand.call_reads().is_empty() && expand.reads().list().iter().any(|read| {
                use blaze_expand::{ReadAnswer, ReadKind};
                (read.kind == ReadKind::ProcMacro && expand.reads().subject(read).starts_with("file:"))
                    || (matches!(read.kind, ReadKind::IncludeBytes | ReadKind::IncludeStr) && matches!(read.answer, ReadAnswer::Digest(_)))
            });
            let file = core::cell::OnceCell::new();
            let calling = || file.get_or_init(|| {
                let package = sources.folder(krate)?;
                super::body_host::body_file(names, krate, item)?.package.in_package(package, alloc)
            }).as_deref();
            let place = if file_read {
                super::body_left::body_place(names, krate, item, text.len(), calling)
            } else {
                None
            };
            super::body_left::file_body_left_reads(sources, krate, place, expand.call_reads(), expand.reads(), alloc);
            super::body_left::file_body_left_includes(sources, krate, place, calling, &included_sites, expand.call_reads(), expand.reads(), alloc);
        }
        match values.failed {
            Some(ValuesFail::Resolve(error)) => return Err(BodyError::PatternName { item, error }),
            Some(ValuesFail::Head(error)) => return Err(BodyError::Head { item, error }),
            None => {}
        }
        let lowered = lowered.map_err(|need| BodyError::Head { item, error: HeadError::lowering(item, need.atoms.as_slice()) })?;
        let mut findings = Vec::new_in(Global);
        // The calls whose finding is a program error ([`call_error`]): each also stays a
        // finding below, so a lowering with any other finding is refused exactly as before.
        let mut calls: Vec<CallError, Global> = Vec::new_in(Global);
        for m in expand.findings() {
            if call_error(&m.why) {
                // At its site (rule 71): the call itself, or the outermost call in the item's text
                // whose expansion wrote it (`dep::missing_of!()` writing `env!("UNSET")`), the range
                // the lowering's own note of it is mapped to below. Before, the raw range (past the
                // item's text) never equalled that site, so the note stayed a finding of its own and
                // an unset `env!` a macro wrote printed "not checked" (check_body_env.rs, t82).
                let at = lowered.view().call_site(m.at).map_err(malformed)?;
                calls.push(CallError { at, path: Box::from(m.path.as_str()), why: format!("{}", m.why).into_boxed_str() });
            }
            let cause = match &m.why {
                NotExpanded::NoMacro(NoMacro::Names(MacroLookupError::Refused { category, .. })) => {
                    format!("NoMacro(Names(Refused({category}").into_boxed_str()
                }
                why => {
                    let debug = format!("{why:?}");
                    // The host's ask follows the variant chain when a host refused.
                    let ask = debug.split_once("ask: ").map(|(_, rest)| crate::class_chain::class_chain(rest, 1));
                    let chain = crate::class_chain::class_chain(&debug, 4);
                    match ask {
                        Some(ask) => format!("{chain} {ask}").into_boxed_str(),
                        None => chain,
                    }
                }
            };
            findings.push(BodyFinding::Macro { at: m.at, path: Box::from(m.path.as_str()), why: format!("{}", m.why).into_boxed_str(), cause });
        }
        Ok((lowered, findings, calls))
    })?;
    // The body converter reads the mode from the view's copy of the header.
    // Restore the signature's erased mode here so borrow checking and code
    // selection see the same mode as type checking, including for ghost fn.
    let mut view = lowered.view();
    if let Some(head) = store.fns.get(&owner) {
        let flags = view.head.get_mut(blaze_zir::body::head::FLAGS).ok_or(BodyError::NoHead(owner))?;
        *flags = blaze_zir::body::machine::sig::with_fn_mode(*flags, head.qualifiers.fn_mode());
    }
    for u in view.unhandled() {
        let range = view.site(u.range).map_err(malformed)?;
        // ZIR marks a refusal during lookup as NotExpanded and one during expansion as
        // ExpansionFailed. Drop the duplicate note only at a reported program error.
        if matches!(u.why, lf::Why::ExpansionFailed | lf::Why::NotExpanded) && calls.iter().any(|c| c.at == range) {
            continue;
        }
        findings.push(BodyFinding::Unhandled { syntax: blaze_zir::syntax_kind(u.syntax), why: u.why, range });
    }
    for d in view.diags() {
        let d = d.map_err(|row| malformed(TextAt::Row(row)))?;
        let range = view.site(d.range).map_err(malformed)?;
        findings.push(BodyFinding::Diag { kind: d.kind, range });
    }
    if view.cfg_out() {
        findings.push(BodyFinding::CfgOut);
    }
    if !findings.is_empty() {
        // Every finding a call's own error: the program's errors at its calls.
        if calls.len() == findings.len() {
            return Err(BodyError::Calls { item, errors: calls });
        }
        return Err(BodyError::Lowered { item, findings });
    }
    // Check written bounds before local types become effect-erased FnPtr nodes.
    let config = blaze_driver::edition::UnitDriverConfig::new(blaze_edition);
    let effect_edition = config.effect_edition();
    if let Some((error, range)) = super::heads::pointer_row_error(&view, effect_edition).map_err(record)? {
        findings.push(BodyFinding::PointerRow { error, range });
        return Err(BodyError::Lowered { item, findings });
    }
    // The items declared in the body: kept for the command (their text, keys and blocks).
    store.locals.keep(names, keys, enclosing, &view, alloc).map_err(|error| BodyError::Head { item, error })?;

    // An `async fn`'s coroutine output is its written return type in RETURN position (the
    // Reference, "Async functions": `async fn f() -> T` is `fn f() -> impl Future<Output = T>`;
    // an `impl Trait` in `T` is one of `f`'s opaques): the head's `T`, read from the head
    // ([`super::async_output`]). Both free and member bodies enter with their head made.
    let async_ret = match super::async_output::written(&view) {
        None => None,
        Some(t) => match super::async_output::of(store, owner) {
            Some(output) => Some((t, Some(output))),
            // No Future projection in this denied signature. Avoid re-lowering
            // return opaques in a body context before the coroutine diagnostic.
            None if config.denies_async() && store.fns.contains_key(&owner) => Some((t, None)),
            None => return Err(BodyError::NoHead(owner)),
        },
    };

    // Where the body's written types are read when no block of its own is a module: a local
    // item's at the module its HEAD read them at (locals.rs `LocalHead::names_at`: its block's
    // module, whose chain reaches the blocks around it and then the body's module), not its
    // enclosing body's module. Its signature is lowered again with its body, and a signature's
    // path has no block scope for the blocks' imports to answer (block_type_uses.rs
    // `through_use`): alloc's `custom_owner_from_box` writes `use core::ptr::NonNull;` and then
    // `unsafe fn drop_box_raw<T: ?Sized>(ptr: NonNull<T>)` in its block, whose head resolved
    // `NonNull` there while its body read it at `alloc::io::error`: E0412 (ladder rungs f3-dyn,
    // x0-ref-11, x0-ref-12). Any other body: its own module.
    let types_at = store.locals.head(owner).map_or(module, |h| h.names_at);
    note_body_record_field_names(&view, &store.maps).map_err(|why| BodyError::Record { item, owner, why })?;
    let mut last = item;
    let mut typeck = None;
    let mut given_param_bounds: OwnedVec<'static, ContainerParamBound> = OwnedVec::new_in(alloc);
    let mut seen_needs = BodyNeeds::new(alloc);
    let mut head_needs = BodyNeeds::new(alloc);
    let mut region_needs = BodyNeeds::new(alloc);
    let mut type_misses = OwnedVec::new_in(alloc);
    for round in 0..MOST_PROGRESS_ROUNDS {
        head_needs.clear();
        region_needs.clear();
        type_misses.clear();
        let mut given_self = None;
        let mut given_impl_trait = None;
        given_param_bounds.clear();
        if let Some(c) = container {
            if let Some(cr) = store.container_regions.get(&c) {
                if matches!(self_, SelfTy::Ty(..)) {
                    if let Some(sr) = cr.self_regions.as_deref().map(CapVec::as_slice) {
                        given_self = Some(with alloc = alloc { copy_scratch(sr) });
                    }
                    if let Some(tr) = cr.trait_regions.as_deref().map(CapVec::as_slice) {
                        given_impl_trait = Some(with alloc = alloc { copy_scratch(tr) });
                    }
                }
                if let Some(filed) = store.regions.made(c) {
                    let arity = HeadsArity { heads: &store.maps, opaques: &[], names };
                    super::heads::extract_elaborated_param_bounds(
                        store.tys.view(),
                        &store.regions,
                        &arity,
                        &filed.regions().clauses,
                        &mut given_param_bounds,
                        alloc,
                    );
                } else {
                    for pb in &cr.param_bounds {
                        let regs = OwnedVec::from_slice_in(&pb.regions, alloc);
                        given_param_bounds.push_in(ContainerParamBound { param: pb.param, trait_: pb.trait_, regions: regs });
                    }
                }
            } else if let Some(filed) = store.regions.made(c) {
                // Frozen `Head::Impl` / `Head::Trait` records carry `life: None` (lifetime parts
                // are made on demand), so `Store::file_heads` skips `restore_container` and leaves
                // `store.container_regions` empty even though `store.regions.made(c)` holds the
                // impl's `impl_header` columns (`Self` and impl-trait) and clauses.
                let h = filed.regions();
                if let SelfTy::Ty(self_ty, _) = self_ {
                    if let Some((self_col, trait_col)) = h.impl_header.as_ref() {
                        if self_col.ty() == self_ty {
                            given_self = Some(with alloc = alloc { copy_scratch(self_col.as_slice()) });
                            if let Some(tc) = trait_col.as_ref() {
                                given_impl_trait = Some(with alloc = alloc { copy_scratch(tc.as_slice()) });
                            }
                        }
                    }
                }
                let arity = HeadsArity { heads: &store.maps, opaques: &[], names };
                super::heads::extract_elaborated_param_bounds(
                    store.tys.view(),
                    &store.regions,
                    &arity,
                    &h.clauses,
                    &mut given_param_bounds,
                    alloc,
                );
            }
        }
        if let Some(filed) = store.regions.made(regions_owner) {
            let arity = HeadsArity { heads: &store.maps, opaques: &[], names };
            super::heads::extract_elaborated_param_bounds(
                store.tys.view(),
                &store.regions,
                &arity,
                &filed.regions().clauses,
                &mut given_param_bounds,
                alloc,
            );
        }
        let self_given = SelfGiven {
            self_: given_self.as_ref().map(|regions| regions.as_slice()),
            impl_trait: given_impl_trait.as_ref().map(|regions| regions.as_slice()),
            param_bounds: &given_param_bounds,
        };
        let mut types = BodyTypes {
            default_scope: None,
            param_subst,
            mark_alloc: alloc,
            // Every word's mark is in the lowered record (`ZirBodyView::mark_of_path`): an expansion's
            // lowered into the body, and the item's own when a macro wrote it
            // (`lower_body_expanding_marked`), so the builder needs no second copy of them.
            builder: Builder { resolver: Paths { names }, heads: &store.maps, marks: None, owner: None, owner_key: Some(owner), macro_owner, expanded: None, expanded_marks: None },
            // A written type's first segment is asked of the blocks' named imports first
            // (super::block_type_uses): a block holding only `use`s is no module to read at.
            env: Env {
                module: types_at,
                params: &params,
                bounds: Bounds::Done(&bounds),
                self_,
                self_assoc: &self_assoc,
                anon: &[],
                consts: &consts,
                body: Some(super::block_type_uses::BodyScope { locals: &store.locals, owner, module, alloc }),
            },
            failed: None,
            expanded_type: None,
            text,
            misses: &mut type_misses,
            locals: &store.locals,
            owner,
            async_ret,
            legacy: &store.fns,
            self_given,
            region_needs: &mut region_needs,
            region_need_const: None,
            head_needs: &mut head_needs,
            batch_needs: into.is_none(),
        };
        // Each round converts into a fresh overlay of the records' table (read in place, never
        // copied): a refused round's types are dropped with it, none reaches `store.tys`, and
        // what the body keeps is only its own types (`OwnTys`), read over `store.tys` again.
        // THE SEEDED PATH (a body's private store, seeded from frozen head records: tables
        // task.rs `check_body`) has NO OVERLAY: the store's table is over stable columns and
        // only this body's check reads it, so the body is lowered straight into it, as
        // `lower_again` lowers into its table, and one table numbers every type once: a head
        // imported into it during the check gets an id no body type has, and the check's view
        // (`OwnTys::in_base`, live) reads it. A refused round's types stay in that private
        // table, unread. The lowering path keeps its overlay (`TypesInto`, the one seam).
        let again_now = into.is_some();
        let target = match (into.as_deref_mut(), store.seeds.is_some()) {
            (Some(t), _) => TypesInto::Again(t),
            (None, true) => TypesInto::Store,
            (None, false) => TypesInto::Overlay,
        };
        let mut convert = |tys: &mut PortableTys<'_>| with alloc = alloc { to_typeck(&view, owner, tys, &mut types) };
        let (converted, kept) = match target {
            TypesInto::Again(t) => (convert(t), None),
            TypesInto::Store => {
                let converted = convert(&mut store.tys);
                let kept = converted.is_ok().then(|| OwnTys::in_base(alloc));
                (converted, kept)
            }
            TypesInto::Overlay => {
                let mut own = PortableTys::over(&store.tys, alloc).map_err(|error| BodyError::Table { item, error })?;
                let converted = convert(&mut own);
                let kept = match converted {
                    Ok(_) => Some(own.keep_in(alloc).map_err(|error| BodyError::Table { item, error })?),
                    Err(_) => None,
                };
                (converted, kept)
            }
        };
        let BodyTypes { failed, expanded_type, region_need_const, .. } = types;
        let head_needs = head_needs.order.as_slice();
        let region_needs = region_needs.order.as_slice();
        let want_of = |store: &Store<'n>, k: LibKey| match (Paths { names }).detail(k) {
            Some(blaze_surface::ItemDetail::Fn { .. }) => Want::Fn(k),
            Some(blaze_surface::ItemDetail::Struct | blaze_surface::ItemDetail::Enum | blaze_surface::ItemDetail::Union | blaze_surface::ItemDetail::Trait
            | blaze_surface::ItemDetail::TraitAlias | blaze_surface::ItemDetail::Impl | blaze_surface::ItemDetail::Const { .. }
            | blaze_surface::ItemDetail::Static { .. } | blaze_surface::ItemDetail::TypeAlias | blaze_surface::ItemDetail::Mod { .. }
            | blaze_surface::ItemDetail::Use { .. } | blaze_surface::ItemDetail::ExternCrate { .. } | blaze_surface::ItemDetail::ExternBlock { .. }
            | blaze_surface::ItemDetail::MacroRules { .. } | blaze_surface::ItemDetail::MacroDef | blaze_surface::ItemDetail::MacroCall { .. }
            | blaze_surface::ItemDetail::Variant { .. } | blaze_surface::ItemDetail::Field { .. } | blaze_surface::ItemDetail::Error
            | blaze_surface::ItemDetail::Unhandled { .. }) | None => store.need(k),
        };
        let mut ensure_batch = |store: &mut Store<'n>, extra: Option<LibKey>, last: &mut LibKey| -> Result<bool, BodyError> {
            let mut any_new = false;
            for k in extra.into_iter().chain(head_needs.iter().copied()).chain(region_needs.iter().copied()) {
                *last = k;
                any_new |= seen_needs.insert(k);
                let need = want_of(store, k);
                store.ensure(names, keys, need).map_err(|error| BodyError::Head { item, error })?;
            }
            Ok(any_new)
        };
        let conversion_error = |refused, why| {
            // Own the spelling so it outlives the lowering and store.
            let expanded_type = expanded_type.map(|at| view.text_at(at).map(Box::<str>::from));
            BodyError::Convert { item, refused, why, expanded_type }
        };
        match converted {
            Ok(b) => {
                if !head_needs.is_empty() || !region_needs.is_empty() {
                    if again_now {
                        let first = head_needs.first().or_else(|| region_needs.first()).copied().unwrap_or(item);
                        return Err(BodyError::Convert {
                            item,
                            refused: Refused::Form { what: "a closure parameter's regions", range: Range::new(0, 0) },
                            why: Some(Why::Need(first)),
                            expanded_type: None,
                        });
                    }
                    let any_new = ensure_batch(store, None, &mut last)?;
                    if round + 1 >= MOST_ROUNDS && !any_new {
                        break;
                    }
                    continue;
                }
                if let Some(why @ Why::NeedConst(_, range)) = region_need_const {
                    return Err(BodyError::Convert {
                        item,
                        refused: Refused::Form { what: "a closure parameter's regions", range },
                        why: Some(why),
                        expanded_type: None,
                    });
                }
                // Lowered into another table (`lower_again`): the body keeps no types of its own.
                let kept = match kept {
                    Some(k) => k,
                    None => OwnTys::none(alloc),
                };
                typeck = Some((b, kept));
                break;
            }
            // A fn whose text has no body (an intrinsic's or a foreign fn's declaration, met
            // before its head was made): the table's to say how it is called, never a lowering.
            Err(Refused::NoBody) => return Err(BodyError::NoBody(owner)),
            // A malformed record cannot be repaired by making a pending head.
            Err(refused @ (Refused::Bad(_) | Refused::Text(_))) => return Err(conversion_error(refused, failed)),
            Err(refused @ Refused::Check(error)) if super::consts::table_infrastructure(&error) =>
                return Err(conversion_error(refused, failed)),
            Err(refused) => match failed {
                // Lowered again into a finished table: a head it lacks cannot be added there.
                Some(why @ Why::Need(_)) if again_now => return Err(BodyError::Convert { item, refused, why: Some(why), expanded_type: None }),
                Some(Why::Need(k)) => {
                    let any_new = ensure_batch(store, Some(k), &mut last)?;
                    if round + 1 >= MOST_ROUNDS && !any_new {
                        break;
                    }
                }
                _ if !again_now && !head_needs.is_empty() => {
                    // Earlier types in this round saw missing heads (`PNode::Error` placeholders);
                    // ensure all discovered heads and re-convert cleanly before reporting any error.
                    let any_new = ensure_batch(store, None, &mut last)?;
                    if round + 1 >= MOST_ROUNDS && !any_new {
                        break;
                    }
                }
                why => return Err(conversion_error(refused, why)),
            },
        }
    }
    let Some((typeck, tys)) = typeck else { return Err(BodyError::Rounds { item, last }) };
    defaults_gate(names, krate, &typeck).map_err(|why| BodyError::Record { item, owner, why })?;
    let in_scope = names.traits_in_scope(module, alloc).map_err(|error| BodyError::Traits { item, error })?;
    let mut traits = OwnedVec::with_capacity_in(in_scope.len(), alloc);
    for &k in in_scope.iter() {
        let _ = keys.item(k);
        traits.push_in(checker_of(k));
    }
    traits.sort_unstable();
    traits.dedup();
    // The traits a block's `use` brings into scope there (tracing's `use
    // $crate::__macro_support::Callsite as _;` in the block its macros expand to).
    let blocks = super::block_traits::of(names, &store.locals, owner, module, krate, &traits, alloc);

    if Store::view_has_record_type(&view) {
        let rec_owner = store
            .locals
            .local_head_owner(names, owner, text)
            .or_else(|| direct.or_else(|| store.locals.library_body(names, keys, item, owner, text)).map(|body_lib| (body_lib, text)));
        let rec_lib = rec_owner.map_or(item, |(k, _)| k);
        let body_env = Env { module, params: &params, bounds: Bounds::Done(&bounds), self_, self_assoc: &self_assoc, anon: &[], consts: &consts, body: None };
        store.register_record_defaults(names, keys, rec_lib, owner, rec_owner, &body_env, text_marks, &view).map_err(|why| BodyError::Record { item, owner, why })?;
    }

    drop(view);
    Ok(Body { item, owner, module, lowered, typeck, call_plans: None, tys, params, self_, traits, blocks, type_misses, expanded_text: None, param_subst: None })
}

/// Records the field name spellings of every structural record literal and record pattern in
/// `view` into `maps.record_field_names` so `inline for` unrolling can spell anonymous record
/// fields even across function boundaries.
fn note_body_record_field_names(view: &ZirBodyView<'_>, maps: &super::heads::Maps) -> Result<(), Why> {
    use super::types::Heads as _;
    // ZIR form::Expr::decode and Pat::decode keep their tag numbers private. Only
    // prefilter here: the decoder still validates the flags of each candidate.
    const EXPR_RECORD: u16 = 37;
    const PAT_RECORD: u16 = 16;
    for (i, node) in view.exprs.iter().enumerate() {
        if node.tag != EXPR_RECORD {
            continue;
        }
        let Ok(idx) = u32::try_from(i) else { break };
        let Ok(blaze_zir::body::Expr::Record { fields, .. }) = view.expr(ExprId(idx)) else { continue };
        let Ok(rows) = view.rows(fields) else { continue };
        for &row in rows {
            let Ok(fi) = blaze_zir::body::form::FieldInit::decode(row) else { continue };
            let Ok(hash) = view.name(fi.name) else { continue };
            let Ok(r) = view.name_range(fi.name) else { continue };
            let Ok(raw) = view.text_at(r) else { continue };
            let text = raw.strip_prefix("r#").unwrap_or(raw);
            if !text.is_empty() {
                maps.note_record_field_name(Name(hash), text)?;
            }
        }
    }
    for (i, node) in view.pats.iter().enumerate() {
        if node.tag != PAT_RECORD {
            continue;
        }
        let Ok(idx) = u32::try_from(i) else { break };
        let Ok(blaze_zir::body::Pat::Record { fields, .. }) = view.pat(blaze_zir::body::PatId(idx)) else { continue };
        let Ok(rows) = view.rows(fields) else { continue };
        for &row in rows {
            let Ok(fp) = blaze_zir::body::form::FieldPat::decode(row) else { continue };
            let Ok(hash) = view.name(fp.name) else { continue };
            let Ok(r) = view.name_range(fp.name) else { continue };
            let Ok(raw) = view.text_at(r) else { continue };
            let text = raw.strip_prefix("r#").unwrap_or(raw);
            if !text.is_empty() {
                maps.note_record_field_name(Name(hash), text)?;
            }
        }
    }
    Ok(())
}

/// Whether `text` (a free fn item's source) may carry `#[rustc_legacy_const_generics(..)]` in
/// its outer attribute prefix. Scans only leading whitespace, comments, and `#[...]` outer
/// attributes before the `fn` signature (never scanning the function body), returning `true`
/// conservatively on any malformed or unclosed comment, literal, or attribute so `FnHead`
/// remains the single source of truth.
fn has_legacy_const_attr_in_prefix(text: &str) -> bool {
    let bytes = text.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    while i < len {
        let Some(&b) = bytes.get(i) else { break };
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        // Line comment `//...\n` (including `///` doc comments).
        if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            i += 2;
            while let Some(&c) = bytes.get(i) {
                i += 1;
                if c == b'\n' {
                    break;
                }
            }
            continue;
        }
        // Nested block comment `/* ... */`.
        if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
            i += 2;
            let mut nest = 1u32;
            while i < len && nest > 0 {
                if bytes.get(i) == Some(&b'/') && bytes.get(i + 1) == Some(&b'*') {
                    nest = nest.saturating_add(1);
                    i += 2;
                } else if bytes.get(i) == Some(&b'*') && bytes.get(i + 1) == Some(&b'/') {
                    nest -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            if nest != 0 {
                return true;
            }
            continue;
        }
        // Outer attribute `#[...]`: scan balanced brackets, respecting comments and literals.
        if b == b'#' && bytes.get(i + 1) == Some(&b'[') {
            let attr_start = i;
            i += 2;
            let mut depth = 1u32;
            while i < len && depth > 0 {
                let Some(&c) = bytes.get(i) else { break };
                match c {
                    b'[' => {
                        depth = depth.saturating_add(1);
                        i += 1;
                    }
                    b']' => {
                        depth -= 1;
                        i += 1;
                    }
                    b'/' if bytes.get(i + 1) == Some(&b'/') => {
                        i += 2;
                        while let Some(&ch) = bytes.get(i) {
                            i += 1;
                            if ch == b'\n' {
                                break;
                            }
                        }
                    }
                    b'/' if bytes.get(i + 1) == Some(&b'*') => {
                        i += 2;
                        let mut nest = 1u32;
                        while i < len && nest > 0 {
                            if bytes.get(i) == Some(&b'/') && bytes.get(i + 1) == Some(&b'*') {
                                nest = nest.saturating_add(1);
                                i += 2;
                            } else if bytes.get(i) == Some(&b'*') && bytes.get(i + 1) == Some(&b'/') {
                                nest -= 1;
                                i += 2;
                            } else {
                                i += 1;
                            }
                        }
                        if nest != 0 {
                            return true;
                        }
                    }
                    b'"' => {
                        i += 1;
                        let mut closed = false;
                        while let Some(&ch) = bytes.get(i) {
                            i += 1;
                            if ch == b'\\' {
                                if i < len {
                                    i += 1;
                                }
                            } else if ch == b'"' {
                                closed = true;
                                break;
                            }
                        }
                        if !closed {
                            return true;
                        }
                    }
                    b'r' if is_raw_string_prefix(bytes, i) => {
                        let mut j = i + 1;
                        let mut hashes = 0usize;
                        while bytes.get(j) == Some(&b'#') {
                            hashes += 1;
                            j += 1;
                        }
                        if bytes.get(j) == Some(&b'"') {
                            j += 1;
                            let mut closed = false;
                            while j < len {
                                if bytes.get(j) == Some(&b'"') {
                                    let mut k = j + 1;
                                    let mut matched = 0usize;
                                    while matched < hashes && bytes.get(k) == Some(&b'#') {
                                        matched += 1;
                                        k += 1;
                                    }
                                    if matched == hashes {
                                        j = k;
                                        closed = true;
                                        break;
                                    }
                                }
                                j += 1;
                            }
                            if !closed {
                                return true;
                            }
                            i = j;
                        } else {
                            i += 1;
                        }
                    }
                    b'\'' => {
                        if bytes.get(i + 1) == Some(&b'\\') {
                            // Escaped char literal like `'\''` or `'\u{10ffff}'`.
                            i += 2;
                            if i < len {
                                i += 1;
                            }
                            let mut steps = 0usize;
                            while let Some(&ch) = bytes.get(i) {
                                i += 1;
                                steps += 1;
                                if ch == b'\'' || steps >= 16 {
                                    break;
                                }
                            }
                        } else if bytes.get(i + 2) == Some(&b'\'') {
                            // Single ASCII byte char literal like `']'` or `'"'`.
                            i += 3;
                        } else {
                            i += 1;
                        }
                    }
                    _ => {
                        i += 1;
                    }
                }
            }
            if depth != 0 {
                return true;
            }
            if text.get(attr_start..i).map_or(true, |attr| attr.contains("rustc_legacy_const_generics")) {
                return true;
            }
            continue;
        }
        // First non-whitespace, non-comment, non-outer-attribute token (`pub`, `fn`, `async`, ...).
        return false;
    }
    false
}

/// Whether `bytes[at]` (`b'r'`) may start a Rust raw string (`r"..."`, `br#"..."#`, `cr#"..."#`),
/// as opposed to an identifier ending in `r`.
fn is_raw_string_prefix(bytes: &[u8], at: usize) -> bool {
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b >= 0x80;
    let Some(prev_idx) = at.checked_sub(1) else { return true };
    let Some(&prev) = bytes.get(prev_idx) else { return true };
    if !is_ident(prev) {
        return true;
    }
    if matches!(prev, b'b' | b'c') {
        return prev_idx.checked_sub(1).and_then(|p| bytes.get(p)).map_or(true, |&b| !is_ident(b));
    }
    false
}

#[cfg(test)]
mod legacy_const_read_tests {
    use blaze_scope::body_macros::Prepares;

    use super::{has_legacy_const_attr_in_prefix, lower_fn};
    use crate::front2::heads::Store;
    use crate::front2::keys::{Keys, checker_of};
    use crate::front2::source::NamesSource;
    use crate::front2::tables::head_tests::{a, world_of};
    use crate::front2::tables::recorder::{Recorder, RecorderOpts, TableRead};
    use crate::front2::tables::view::{Tables, TablesOpts};

    #[test]
    fn anonymous_constants_read_macros_at_the_enclosing_declaration() {
        use crate::front2::anon::{Ask, HeadOwner, file_asked};
        use crate::guarded::Covariant;
        use blaze_typeck::{PNode, UintTy};

        let (names, sized, frame) = world_of(
            "#![no_std]\nfn early(_: [u8; n!()]) { let _ = [0; n!()]; }\n\
             macro_rules! n { () => { 3usize } }\n\
             fn late(_: [u8; n!()]) { let _ = [0; n!()]; }",
        );
        let module = crate::must_some(names.root_module(0), "app module");
        let edition = crate::front2::const_words::module_edition(names, module);
        let prepared = Prepares::new_in(frame.alloc(blaze_own::Erased::new(frame)).bump());
        let mut keys = Keys::new_in(a());
        let mut store = Store::new(sized, frame, a());
        for name in ["late", "early"] {
            let mut found = None;
            names.each_item(0, &mut |key, _| {
                if names.name_of(key) == Some(name) {
                    found = Some(key);
                }
            });
            let item = crate::must_some(found, "fixture function");
            let text = crate::must_some(names.text_of(item), "function text").text;
            let offset = crate::must_ok(u32::try_from(crate::must_some(text.find("n!()"), "length")), "short text");
            let owner = HeadOwner { item, offset, len: 4, expansion: None };
            let ty = PNode::Uint(UintTy::Usize);
            let head = crate::must_some(Ask::of(module, ty, edition, "n!()"), "length")
                .in_head_item(owner, None, None, Covariant::new(super::CapVec::new(), a()), a());
            let body = crate::must_some(Ask::in_body(module, ty, edition, "n!()", crate::must_ok(keys.item(item), "fn"), 0, None), "length");
            for ask in [head, body] {
                let key = checker_of(ask.need);
                store.maps.anon_asked.borrow_mut().push_in(ask);
                crate::must_ok(file_asked(&mut store, &mut keys), "file constant");
                let result = super::lower_member(names, &prepared, &mut keys, &mut store, key);
                if name == "late" {
                    crate::must_ok(result, "macro in scope");
                } else {
                    assert!(matches!(result, Err(super::BodyError::Lowered { findings, .. })
                        if findings.iter().any(|f| matches!(f, super::BodyFinding::Macro { path, cause, .. }
                            if path.as_ref() == "n" && cause.starts_with("NoMacro(Names(NotFound")))));
                }
            }
        }
    }

    #[test]
    fn anonymous_constants_read_the_block_macro_then_the_enclosing_cut() {
        use crate::front2::anon::file_asked;

        // The last definition would hide the first if lookup lost the function's cut.
        let (names, sized, frame) = world_of(
            "#![no_std]\n\
             fn take<const N: usize>() {}\n\
             macro_rules! n { () => { 3usize } }\n\
             fn f() {\n\
                 { struct Marker; macro_rules! n { () => { 7usize } } take::<{ n!() }>(); }\n\
                 take::<{ n!() }>();\n\
             }\n\
             macro_rules! n { () => { 9usize } }",
        );
        let mut found = None;
        names.each_item(0, &mut |key, _| {
            if names.name_of(key) == Some("f") {
                found = Some(key);
            }
        });
        let item = crate::must_some(found, "fixture function");
        let prepared = Prepares::new_in(frame.alloc(blaze_own::Erased::new(frame)).bump());
        let mut keys = Keys::new_in(a());
        let mut store = Store::new(sized, frame, a());
        let mut seen = [false; 2];
        for _ in 0..2 {
            let Err(error) = lower_fn(names, &prepared, &mut keys, &mut store, item) else {
                panic!("expected a pending const argument");
            };
            let need = error.need_const().unwrap_or_else(|| panic!("expected a const argument: {error}"));
            let (owner, scope) = crate::must_some(store.maps.anon_asked.borrow().iter()
                .find(|ask| ask.need == need).and_then(|ask| ask.body), "body constant");
            let locals = crate::must_some(store.locals.body(owner), "function scopes");
            let inner = locals.rows.iter().any(|row| row.scope == scope && row.name == "Marker");
            seen[usize::from(inner)] = true;
            crate::must_ok(file_asked(&mut store, &mut keys), "file constant");
            let body = crate::must_ok(super::lower_member(names, &prepared, &mut keys, &mut store, checker_of(need)), "expand n");
            let expanded = crate::must_ok(body.lowered.view().expanded_text(), "expansion text");
            assert!(expanded.contains(if inner { "7usize" } else { "3usize" }), "{expanded}");
            // Resume lowering to reach the sibling argument.
            store.maps.file_bits(need, if inner { 7 } else { 3 });
        }
        assert_eq!(seen, [true, true]);
    }

    #[test]
    fn prefix_scan_skips_body_and_finds_outer_attributes() {
        assert!(!has_legacy_const_attr_in_prefix("pub fn plain(x: u32) -> u32 { /* rustc_legacy_const_generics */ x }"));
        assert!(!has_legacy_const_attr_in_prefix("/// mentions rustc_legacy_const_generics\n#[inline]\npub fn plain(x: u32) -> u32 { let _ = \"rustc_legacy_const_generics\"; x }"));
        assert!(!has_legacy_const_attr_in_prefix("/* /* nested rustc_legacy_const_generics */ */\n#[warn(clippy::all)]\nfn f() {}"));
        assert!(!has_legacy_const_attr_in_prefix("#[foo(r#type)]\nfn f() { \"rustc_legacy_const_generics\"; }"));

        assert!(has_legacy_const_attr_in_prefix("#[rustc_legacy_const_generics(1)]\npub fn f<const N: u32>(v: u32) -> u32 { v }"));
        assert!(has_legacy_const_attr_in_prefix("/// doc\n#[inline]\n#[cfg_attr(all(), rustc_legacy_const_generics(1))]\npub unsafe fn f<const N: u32>(v: u32) -> u32 { v }"));
        assert!(has_legacy_const_attr_in_prefix("#[doc = \"]\"]\n#[doc = r#\"]\"#]\n#[doc = \"a\\\"b]\"]\n#[foo(']')]\n#[rustc_legacy_const_generics(0)]\nfn f() {}"));
    }

    #[test]
    fn legacy_const_probe_records_head_not_coarse_text() {
        let src = "\
#![no_std]
#![feature(rustc_attrs)]
pub fn plain_callee(x: u32) -> u32 { x + 1 }
#[rustc_legacy_const_generics(1)]
pub fn legacy_callee<const N: u32>(v: u32) -> u32 { v >> N }
pub fn caller_plain(a: u32) -> u32 { plain_callee(a + 1) }
pub fn caller_legacy(a: u32) -> u32 { legacy_callee(a, { 8 }) }
";
        let (records, sized, frame) = world_of(src);
        let find_fn = |want: &str| {
            let mut found = None;
            NamesSource::each_item(records, 0, &mut |key, _| {
                if NamesSource::name_of(records, key) == Some(want) {
                    found = Some(key);
                }
            });
            found.unwrap_or_else(|| panic!("missing fixture fn `{want}`"))
        };
        let plain_callee = find_fn("plain_callee");
        let legacy_callee = find_fn("legacy_callee");
        let caller_plain = find_fn("caller_plain");
        let caller_legacy = find_fn("caller_legacy");
        let bump = frame.alloc(blaze_own::Erased::new(frame)).bump();
        let prepared = Prepares::new_in(bump);

        // Normal call with expression argument: must record `Head`, never coarse `Text`, on callee.
        {
            let rec = Recorder::new(RecorderOpts { alloc: a() });
            let tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[1], reads: &rec });
            let mut keys = Keys::new_in(a());
            let mut store = Store::new(sized, frame, a());
            let body = crate::must_ok(lower_fn(tables, &prepared, &mut keys, &mut store, caller_plain), "lower caller_plain");
            assert!(body.typeck.legacy_args.is_empty());
            let reads = crate::must_ok(rec.keys(), "recorded reads");
            assert!(
                !reads.contains(&TableRead::Text { key: plain_callee }),
                "normal call must not record coarse TableRead::Text on callee: {:?}",
                &*reads
            );
            assert!(
                reads.contains(&TableRead::Head { item: checker_of(plain_callee).0.to_be_bytes(), part: 0 }),
                "legacy const probe must record TableRead::Head on callee: {:?}",
                &*reads
            );
        }

        // Legacy const generic call: lowers the legacy arg and still records no `TableRead::Text` on callee.
        {
            let rec = Recorder::new(RecorderOpts { alloc: a() });
            let tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[1], reads: &rec });
            let mut keys = Keys::new_in(a());
            let mut store = Store::new(sized, frame, a());
            let body = crate::must_ok(lower_fn(tables, &prepared, &mut keys, &mut store, caller_legacy), "lower caller_legacy");
            assert_eq!(body.typeck.legacy_args.len(), 1, "expected 1 lowered legacy const arg");
            let reads = crate::must_ok(rec.keys(), "recorded reads");
            assert!(
                !reads.contains(&TableRead::Text { key: legacy_callee }),
                "legacy const call must not record coarse TableRead::Text on callee: {:?}",
                &*reads
            );
            assert!(
                reads.contains(&TableRead::Head { item: checker_of(legacy_callee).0.to_be_bytes(), part: 0 }),
                "legacy const call must record TableRead::Head on callee: {:?}",
                &*reads
            );
        }
    }
}

#[cfg(test)]
mod closure_param_regions_tests {
    use blaze_id::{ContentId, CrateItemKey};
    use blaze_scope::body_macros::Prepares;
    use blaze_mem::Frame;
    use blaze_scope::graph::Sysroot;
    use blaze_scope::resolve::{CrateInput, SourceTexts, resolve_crates};
    use blaze_scope::task::Serial;
    use blaze_surface::Edition;
    use blaze_typeck::{ClosureParamRegion, WrittenRegion};
    use blaze_unit_graph::{Implicit, Prelude, StdIs};

    use super::{CapVec, Store, TypeckBody, lower_fn, lower_member};
    use crate::front2::Front2;
    use crate::guarded::Covariant;
    use crate::refusal::SourceFile;

    #[test]
    fn shared_regions_merge_only_root_late_spellings() {
        use blaze_typeck::regions::Region;
        use crate::front2::types::{Slot, SlotKind};

        let heap = blaze_own::testing::heap();
        let late = Slot::written(SlotKind::Late { binder: 0, var: 7 });
        let given = Slot::quiet(SlotKind::Given(Region::Late { binder: 0, var: 7 }));
        let inner = Slot::written(SlotKind::Late { binder: 1, var: 7 });
        let single = Slot::written(SlotKind::Elided(7));
        let repeated = Slot::written(SlotKind::Elided(u32::MAX));
        let slots = [late, given, inner, single, repeated, repeated, repeated];
        let alloc = heap.alloc();
        let param = super::written_region_kinds(&slots, false, alloc);
        assert_eq!(param(late), Some(WrittenRegion::Late(7)));
        assert_eq!(param(given), Some(WrittenRegion::Late(7)));
        assert_eq!(param(inner), None);
        assert_eq!(param(single), None);
        assert_eq!(param(repeated), Some(WrittenRegion::Elided(u32::MAX)));
        let whole = super::written_region_kinds(&slots, true, alloc);
        assert_eq!(whole(single), Some(WrittenRegion::Elided(7)));
        assert_eq!(whole(inner), None);
    }

    struct OneFile<'a>(&'a str);
    impl<'a> SourceTexts<'a> for OneFile<'a> {
        fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
            (krate == 0 && path == "/fnptr/src/lib.rs").then_some(self.0)
        }
    }

    type RegionRow = (u32, u64, u32, WrittenRegion);

    #[test]
    fn body_needs_preserve_first_request_order_across_promotion_and_reset() {
        let mut needs = super::BodyNeeds::new(blaze_own::testing::heap().alloc());
        let key = |n: u8| {
            let mut bytes = [0; 32];
            bytes[31] = n;
            super::LibKey(ContentId(bytes))
        };
        for count in [33_u8, 3, 16, 17] {
            needs.clear();
            for n in (0..count).rev() {
                assert!(needs.insert(key(n)));
                assert!(!needs.insert(key(count - 1)));
            }
            for n in 0..count {
                assert!(!needs.insert(key(n)));
            }
            assert!(needs.order.iter().copied().eq((0..count).rev().map(key)));
        }
    }

    fn region_rows<'a>(body: &TypeckBody) -> Covariant<'a, CapVec<RegionRow>> using alloc: blaze_own::Alloc<'a> {
        let mut out = Covariant::new(CapVec::with_capacity(body.closure_param_regions.len()), alloc);
        for r in body.closure_param_regions.iter() {
            out.push((r.param, r.path, r.own, r.kind));
        }
        out
    }

    fn lower_regions<'a>(source: &str, fn_name: &str, alloc: blaze_own::Alloc<'a>) -> Covariant<'a, CapVec<RegionRow>> {
        let frame = crate::must_ok(Frame::new(blaze_mem::tag::Tag::Infer), "frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let heap = blaze_own::testing::heap();
        let store_alloc = heap.alloc();
        let input = CrateInput {
            name: "fnptr_test",
            key: CrateItemKey(ContentId::of("closure_param_regions_fnptr_test", b"fnptr_test")),
            root: "/fnptr/src/lib.rs",
            shown_from: "/fnptr/",
            edition: Edition::E2024,
            implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2024), proc_macro: false, entry: false },
            features: &[],
            deps: &[],
            cfg: &[],
            script: None,
        };
        let names = crate::must_ok(resolve_crates(&[input], Sysroot::default(), &OneFile(source), &Serial, bump), "resolve");
        let front_frame = crate::must_ok(Frame::new(blaze_mem::tag::Tag::Infer), "front frame");
        let files = [SourceFile { path: "src/lib.rs", text: source }];
        let mut front = crate::must_ok(Front2::new(&names, &front_frame, &files, store_alloc), "front2");
        let prepared = Prepares::new_in(bump);
        let mut store = Store::new(front.index.lang("sized"), front.frame, store_alloc);
        let (item, _, _) = crate::must_some(names
            .items(0)
            .find(|(k, _, _)| names.item_text(*k).and_then(|t| t.name) == Some(fn_name)), "target fn");
        let body = crate::must_ok(lower_fn(&names, &prepared, &mut front.keys, &mut store, item), "lower_fn");
        with alloc = alloc { region_rows(&body.typeck) }
    }

    fn lower_member_regions<'a>(source: &str, method_name: &str, alloc: blaze_own::Alloc<'a>) -> Covariant<'a, CapVec<RegionRow>> {
        let frame = crate::must_ok(Frame::new(blaze_mem::tag::Tag::Infer), "frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let heap = blaze_own::testing::heap();
        let store_alloc = heap.alloc();
        let input = CrateInput {
            name: "fnptr_test",
            key: CrateItemKey(ContentId::of("closure_param_regions_member_test", b"member_test")),
            root: "/fnptr/src/lib.rs",
            shown_from: "/fnptr/",
            edition: Edition::E2024,
            implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2024), proc_macro: false, entry: false },
            features: &[],
            deps: &[],
            cfg: &[],
            script: None,
        };
        let names = crate::must_ok(resolve_crates(&[input], Sysroot::default(), &OneFile(source), &Serial, bump), "resolve");
        let front_frame = crate::must_ok(Frame::new(blaze_mem::tag::Tag::Infer), "front frame");
        let files = [SourceFile { path: "src/lib.rs", text: source }];
        let mut front = crate::must_ok(Front2::new(&names, &front_frame, &files, store_alloc), "front2");
        let prepared = Prepares::new_in(bump);
        let mut store = Store::new(front.index.lang("sized"), front.frame, store_alloc);
        let mut target = None;
        let needle = std::format!("fn {method_name}(");
        for (item, _, _) in names.items(0) {
            if names.item_text(item).is_some_and(|t| t.text.trim_start().starts_with("impl") && t.text.contains(&needle)) {
                crate::must_ok(store.ensure(&names, &mut front.keys, super::Want::Impl(item)), "impl head");
                let container_ck = super::super::keys::checker_of(item);
                target = Some(crate::must_ok(front.keys.member(container_ck, super::super::keys::MemberKind::Fn, method_name), "member key"));
                break;
            }
        }
        let key = crate::must_some(target, "target member fn");
        let body = crate::must_ok(lower_member(&names, &prepared, &mut front.keys, &mut store, key), "lower_member");
        with alloc = alloc { region_rows(&body.typeck) }
    }

    #[test]
    fn front2_closure_param_regions_descend_into_fn_ptr_for_and_aliases() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let src = r#"#![no_core]
pub struct Tx;
pub type Edit<'x> = for<'b> fn(&'b mut Tx, &'x u8) -> &'static u8;

pub fn elided_fn_ptr() {
    let _ = |edit: fn(&mut Tx)| { let _ = edit; };
}

pub fn elided_ret_from_static_and_named<'a>() {
    let _ = |f: fn(&'static u8) -> &u8, g: fn(&'a u8) -> &u8| { let _ = (f, g); };
}

pub fn hrtb_alias_and_tuple<'a>() {
    let _ = |f: for<'b> fn(&'b u8, &'a u8) -> &'b u8, e: Edit<'a>, pair: (for<'b> fn(&'b u8), &'a u8)| {
        let _ = (f, e, pair);
    };
}
"#;
        let step = |p: u64, c: u32| crate::must_some(ClosureParamRegion::push_step(p, c), "step");
        let root = ClosureParamRegion::ROOT;

        // Elided `fn(&mut Tx)` (Tempo `retired_root_error_order_and_access_gas` shape):
        // its parameter lifetime is late-bound by the fn pointer, so 0 free entries.
        assert_eq!(&lower_regions(src, "elided_fn_ptr", alloc)[..], &[]);

        // Return-type lifetime elision on bare fn pointers inherits the single input lifetime
        // (`'static` or outer named `'a`) via `RegionSink::fn_ptr`.
        assert_eq!(
            &lower_regions(src, "elided_ret_from_static_and_named", alloc)[..],
            &[
                (0, step(root, 0), 0, WrittenRegion::Static),
                (0, step(root, 1), 0, WrittenRegion::Static),
                (1, step(root, 0), 0, WrittenRegion::Named),
                (1, step(root, 1), 0, WrittenRegion::Named),
            ]
        );

        // Higher-ranked `for<'b> fn(...)`, type alias expanding to `for<'b> fn(...)`, and tuple
        // containing a `for<'b> fn(...)` followed by an outer `&'a u8`.
        assert_eq!(
            &lower_regions(src, "hrtb_alias_and_tuple", alloc)[..],
            &[
                (0, step(root, 0), 0, WrittenRegion::Late(0)),
                (0, step(root, 1), 0, WrittenRegion::Named),
                (0, step(root, 2), 0, WrittenRegion::Late(0)),
                (1, step(root, 1), 0, WrittenRegion::Named),
                (1, step(root, 2), 0, WrittenRegion::Static),
                (2, step(root, 1), 0, WrittenRegion::Named),
            ]
        );
    }

    #[test]
    fn front2_closure_param_regions_self_alias_and_dyn() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let src = r#"#![no_core]
pub trait Tr {}
pub trait Pool<'a> {
    type Cx;
}
pub struct Writer<'a> {
    pub r: &'a u8,
    pub tag: u8,
}
impl<'a> Writer<'a> {
    pub fn use_self(&self) {
        let _ = |me: &Self, out: &'a u8| { let _ = (me, out); };
    }
}
impl Writer<'_> {
    pub fn use_elided_self(&self) {
        let _ = |me: &Self| { let _ = me; };
    }
}
pub fn use_proj<'a, P: Pool<'a>>() {
    let _ = |cx: &P::Cx, x: &'a u8| { let _ = (cx, x); };
}
pub fn use_dyn<'a>() {
    let _ = |a: &(dyn Tr + 'a), b: &(dyn Tr + 'static), c: &dyn Tr| { let _ = (a, b, c); };
}
"#;
        let step = |p: u64, c: u32| crate::must_some(ClosureParamRegion::push_step(p, c), "step");
        let root = ClosureParamRegion::ROOT;

        // `|me: &Self, out: &'a u8|` in `impl<'a> Writer<'a>`:
        // outer `&` on `me` is elided (per-call late), while `Self`'s `'a` is `Named`.
        assert_eq!(
            &lower_member_regions(src, "use_self", alloc)[..],
            &[
                (0, step(root, 0), 0, WrittenRegion::Named),
                (1, root, 0, WrittenRegion::Named),
            ]
        );

        // `|me: &Self|` in `impl Writer<'_>`: elided impl lifetime is an owner lifetime of `Self`.
        assert_eq!(
            &lower_member_regions(src, "use_elided_self", alloc)[..],
            &[(0, step(root, 0), 0, WrittenRegion::Named)]
        );

        // `|cx: &P::Cx, x: &'a u8|` in `fn use_proj<'a, P: Pool<'a>>()`:
        // outer `&` on `cx` is elided (late), while `P::Cx`'s trait lifetime `'a` is `Named`.
        assert_eq!(
            &lower_regions(src, "use_proj", alloc)[..],
            &[
                (0, step(root, 0), 0, WrittenRegion::Named),
                (1, root, 0, WrittenRegion::Named),
            ]
        );

        // `|a: &(dyn Tr + 'a), b: &(dyn Tr + 'static), c: &dyn Tr|`:
        // explicit `'a` / `'static` object bounds emit `Named` / `Static`; `&dyn Tr` ties the
        // outer `&` and default trait object lifetime together via shared `Elided(0)`.
        assert_eq!(
            &lower_regions(src, "use_dyn", alloc)[..],
            &[
                (0, step(root, 0), 0, WrittenRegion::Named),
                (1, step(root, 0), 0, WrittenRegion::Static),
                (2, root, 0, WrittenRegion::Elided(0)),
                (2, step(root, 0), 0, WrittenRegion::Elided(0)),
            ]
        );
    }

    #[test]
    fn closure_param_regions_records_fn_ptr_shared_late_and_static() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let src = r#"#![no_core]
pub struct Wrap<'a>(&'a u8);
pub fn use_pick() {
    let _c = |pick: fn(&(u8, u8)) -> &u8, f: for<'a, 'b> fn(&'a u8, &'b u8) -> &'a u8, g: fn(&mut Wrap<'static>, u8) -> u8| {
        let _ = (pick, f, g);
    };
}
"#;
        let step = |p: u64, c: u32| crate::must_some(ClosureParamRegion::push_step(p, c), "step");
        let root = ClosureParamRegion::ROOT;
        assert_eq!(
            &lower_regions(src, "use_pick", alloc)[..],
            &[
                (0, step(root, 0), 0, WrittenRegion::Late(0)),
                (0, step(root, 1), 0, WrittenRegion::Late(0)),
                (1, step(root, 0), 0, WrittenRegion::Late(0)),
                (1, step(root, 2), 0, WrittenRegion::Late(0)),
                (2, step(step(root, 0), 0), 0, WrittenRegion::Static),
            ]
        );
    }

    /// Frozen `Head::Impl` records (seeded `blaze check` via `tables/task.rs`) carry `life: None`
    /// so `Store::file_heads` skips `restore_container`, leaving `store.container_regions` empty
    /// even though `store.regions.made(c)` holds the impl's `impl_header` and clauses. `lower_at`
    /// must still supply `SelfGiven` from `store.regions.made(c)` so `|m: &Self|` in multi-lifetime
    /// impls (`blaze-consteval/src/machine.rs:1996` and `blaze-native/src/layout.rs:1204`) marks
    /// `Self`'s lifetimes `WrittenRegion::Named` while keeping the outer `&` elided (late).
    #[test]
    fn front2_closure_param_regions_frozen_impl_without_container_regions() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let src = r#"#![no_core]
pub trait Pool<'a> {
    type Cx;
}
pub struct Lay<'p, 'a> {
    pub p: &'p u8,
    pub a: &'a u8,
}
impl<'p, 'a> Lay<'p, 'a> {
    pub fn apply(&mut self) {
        let _ = |me: &Self| { let _ = me; };
    }
}
pub struct Machine<'w, 'l, 'g, 't, 'wk, 'a, W: Pool<'a>> {
    pub w: &'w W,
    pub l: &'l u8,
    pub g: &'g u8,
    pub t: &'t u8,
    pub wk: &'wk u8,
    pub a: &'a u8,
}
impl<'w, 'l, 'g, 't, 'wk, 'a, W: Pool<'a>> Machine<'w, 'l, 'g, 't, 'wk, 'a, W> {
    pub fn intrinsic(&mut self) {
        let _ = |m: &Self, cx: &W::Cx| { let _ = (m, cx); };
    }
}
"#;
        let run_frozen = |method_name: &str| {
            let frame = crate::must_ok(Frame::new(blaze_mem::tag::Tag::Infer), "frame");
            let erased = blaze_own::Erased::new(&frame);
            let bump = erased.bump();
            let store_heap = blaze_own::testing::heap();
            let store_alloc = store_heap.alloc();
            let input = CrateInput {
                name: "frozen_self_test",
                key: CrateItemKey(ContentId::of("closure_param_regions_frozen_self_test", b"frozen_self_test")),
                root: "/fnptr/src/lib.rs",
                shown_from: "/fnptr/",
                edition: Edition::E2024,
                implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2024), proc_macro: false, entry: false },
                features: &[],
                deps: &[],
                cfg: &[],
                script: None,
            };
            let names = crate::must_ok(resolve_crates(&[input], Sysroot::default(), &OneFile(src), &Serial, bump), "resolve");
            let front_frame = crate::must_ok(Frame::new(blaze_mem::tag::Tag::Infer), "front frame");
            let files = [SourceFile { path: "src/lib.rs", text: src }];
            let mut front = crate::must_ok(Front2::new(&names, &front_frame, &files, store_alloc), "front2");
            let prepared = Prepares::new_in(bump);
            let mut store = Store::new(front.index.lang("sized"), front.frame, store_alloc);
            let mut target = None;
            for (item, _, _) in names.items(0) {
                if matches!(super::NamesSource::detail_of(&names, item), Some(blaze_surface::ItemDetail::Impl)) {
                    crate::must_ok(store.ensure(&names, &mut front.keys, super::Want::Impl(item)), "impl head");
                    let ck = super::checker_of(item);
                    let found_mk = store.impls.get(&ck).and_then(|head| {
                        head.fns
                            .iter()
                            .find_map(|&(nm, mk)| (nm == blaze_typeck::Name::of(method_name)).then_some(mk))
                    });
                    if let Some(mk) = found_mk {
                        crate::must_ok(store.ensure(&names, &mut front.keys, super::Want::MemberFn(item, mk)), "member head");
                        // Simulate a seeded store where `Head::Impl` was restored with
                        // `life: None`: `store.container_regions` has no row for `ck`,
                        // while `store.regions.made(ck)` still holds `impl_header` + clauses.
                        store.container_regions.remove(&ck);
                        assert!(store.container_regions.get(&ck).is_none());
                        assert!(store.regions.made(ck).is_some());
                        target = Some(mk);
                    }
                }
            }
            let key = crate::must_some(target, "target member");
            let body = crate::must_ok(lower_member(&names, &prepared, &mut front.keys, &mut store, key), "lower_member");
            with alloc = alloc { region_rows(&body.typeck) }
        };

        let step = |p: u64, c: u32| crate::must_some(ClosureParamRegion::push_step(p, c), "step");
        let root = ClosureParamRegion::ROOT;

        // `Lay<'p, 'a>`: outer `&` stays elided (no `(0, root, ...)`), while `'p` and `'a` are `Named`.
        assert_eq!(
            &run_frozen("apply")[..],
            &[
                (0, step(root, 0), 0, WrittenRegion::Named),
                (0, step(root, 0), 1, WrittenRegion::Named),
            ]
        );

        // `Machine<'w, 'l, 'g, 't, 'wk, 'a, W: Pool<'a>>`: all 6 `Self` lifetimes AND `W::Cx`'s
        // container-bound `'a` are `Named`, while both outer `&` stay elided (per-call late).
        assert_eq!(
            &run_frozen("intrinsic")[..],
            &[
                (0, step(root, 0), 0, WrittenRegion::Named),
                (0, step(root, 0), 1, WrittenRegion::Named),
                (0, step(root, 0), 2, WrittenRegion::Named),
                (0, step(root, 0), 3, WrittenRegion::Named),
                (0, step(root, 0), 4, WrittenRegion::Named),
                (0, step(root, 0), 5, WrittenRegion::Named),
                (1, step(root, 0), 0, WrittenRegion::Named),
            ]
        );
    }

    /// Frozen `Head::Adt` records (seeded `blaze check` via `Store::file_heads`) restore
    /// `Records<'r, 'n, S = &'n Names<'n>>` into `store.maps.generics` with its pre-built
    /// default `PTy(&Names)` WITHOUT restoring `Names` into `store.maps.generics`.
    /// When a body (like `front2::program::make_from`) writes `|r: &Records<'_, '_>|` and never
    /// names `Names` directly as a written type in the body, `BodyTypes::ty` succeeds on round 1
    /// using the pre-built default `PTy`, while `BodyTypes::closure_param_regions` calls
    /// `Builder::ty_regions` -> `lay_default_arg` -> `def_builder.ty_regions(&'n Names<'n>)`,
    /// which returns `Err(Why::Need(Names))`. `closure_param_regions` must propagate `Why::Need`
    /// so `lower_at` ensures `Names` and retries, instead of silently falling back to syntactic
    /// `record_closure_param_regions` and dropping the shared `WrittenRegion::Elided(2)` slots.
    #[test]
    fn front2_closure_param_regions_seeded_default_arg_missing_head() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let src = r#"#![no_core]
pub struct Names<'n>(pub &'n u8);
pub struct Records<'r, 'n, S = &'n Names<'n>> {
    pub r: &'r u8,
    pub s: S,
}
pub fn make_from() {
    let _ = |r: &Records<'_, '_>| { let _ = r; };
}
"#;
        let frame = crate::must_ok(Frame::new(blaze_mem::tag::Tag::Infer), "frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let store_heap = blaze_own::testing::heap();
        let store_alloc = store_heap.alloc();
        let input = CrateInput {
            name: "seeded_defarg_test",
            key: CrateItemKey(ContentId::of("closure_param_regions_seeded_defarg_test", b"seeded_defarg_test")),
            root: "/fnptr/src/lib.rs",
            shown_from: "/fnptr/",
            edition: Edition::E2024,
            implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2024), proc_macro: false, entry: false },
            features: &[],
            deps: &[],
            cfg: &[],
            script: None,
        };
        let names = crate::must_ok(resolve_crates(&[input], Sysroot::default(), &OneFile(src), &Serial, bump), "resolve");
        let front_frame = crate::must_ok(Frame::new(blaze_mem::tag::Tag::Infer), "front frame");
        let files = [SourceFile { path: "src/lib.rs", text: src }];
        let mut front = crate::must_ok(Front2::new(&names, &front_frame, &files, store_alloc), "front2");
        let prepared = Prepares::new_in(bump);
        let mut store = Store::new(front.index.lang("sized"), front.frame, store_alloc);

        let mut names_key = None;
        let mut records_key = None;
        let mut fn_key = None;
        for (item, _, _) in names.items(0) {
            match super::NamesSource::name_of(&names, item) {
                Some("Names") => names_key = Some(item),
                Some("Records") => records_key = Some(item),
                Some("make_from") => fn_key = Some(item),
                Some(_) | None => {}
            }
        }
        let names_key = crate::must_some(names_key, "Names");
        let records_key = crate::must_some(records_key, "Records");
        let fn_key = crate::must_some(fn_key, "make_from");

        // Ensure `Records` and `make_from`'s head, then evict `Names` from `store.maps.generics`
        // and `store.adts` to match a seeded store whose frozen `Head::Adt(Records)` restored
        // `Records`'s pre-built default `PTy(&Names)` without loading `Names`'s head.
        crate::must_ok(store.ensure(&names, &mut front.keys, super::Want::Adt(records_key)), "Records head");
        crate::must_ok(store.ensure(&names, &mut front.keys, super::Want::Fn(fn_key)), "make_from head");
        store.maps.generics.remove(&names_key);
        store.adts.remove(&super::checker_of(names_key));
        assert!(!store.maps.generics.contains_key(&names_key));

        let body = crate::must_ok(lower_fn(&names, &prepared, &mut front.keys, &mut store, fn_key), "lower_fn");
        assert!(store.maps.generics.contains_key(&names_key), "lower_at must ensure Names for closure_param_regions");
        let out = with alloc = alloc { region_rows(&body.typeck) };

        let step = |p: u64, c: u32| crate::must_some(ClosureParamRegion::push_step(p, c), "step");
        let root = ClosureParamRegion::ROOT;
        let p_rec = step(root, 0);
        let p_s_ref = step(p_rec, 0);
        let p_names = step(p_s_ref, 0);
        assert_eq!(
            &out[..],
            &[
                (0, p_rec, 1, WrittenRegion::Elided(1)),
                (0, p_s_ref, 0, WrittenRegion::Elided(1)),
                (0, p_names, 0, WrittenRegion::Elided(1)),
            ]
        );
    }

    /// A `let`'s written fn pointer or trait object expecting an untyped closure
    /// (`written_regions` with a peel, keyed `(closure, u32::MAX)`): input `i` at `step(ROOT,
    /// i)`, the output at `step(ROOT, n_inputs)`, every region recorded (a whole record): one
    /// the object's `for<..>` binds (elided in `Fn` sugar, or written) `Late`, the enclosing
    /// fn's `'a` `Named`. blaze-borrow closure.rs `lay_let_sig_part` reads these.
    ///
    /// CONTROLS (the coordinator runs them): make `written_regions`' `PNode::Dynamic(preds)`
    /// root arm `return false`: the three object rows are empty (`fn_ptr` stays); delete its
    /// `ExProj { name, .. } if name == Name::of("Output")` arm: every object row is empty (the
    /// projection then refuses the record). UNSURE (not run): the late variables' numbers.
    #[test]
    fn let_closure_regions_record_object_and_fn_ptr_kinds() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let src = r#"#![no_core]
#[lang = "pointee_sized"]
pub trait PointeeSized {}
#[lang = "meta_sized"]
pub trait MetaSized: PointeeSized {}
#[lang = "sized"]
pub trait Sized: MetaSized {}
#[lang = "tuple_trait"]
pub trait Tuple {}
#[lang = "fn_once"]
#[rustc_paren_sugar]
pub trait FnOnce<Args: Tuple> {
    #[lang = "fn_once_output"]
    type Output;
    extern "rust-call" fn call_once(self, args: Args) -> Self::Output;
}
#[lang = "fn_mut"]
#[rustc_paren_sugar]
pub trait FnMut<Args: Tuple>: FnOnce<Args> {
    extern "rust-call" fn call_mut(&mut self, args: Args) -> Self::Output;
}
#[lang = "fn"]
#[rustc_paren_sugar]
pub trait Fn<Args: Tuple>: FnMut<Args> {
    extern "rust-call" fn call(&self, args: Args) -> Self::Output;
}
pub struct X<'a>(pub &'a u8);
pub struct T<'a> {
    pub x: X<'a>,
}
pub type Named<'m, 'a> = &'m mut dyn FnMut(&T<'a>);

pub fn fn_ptr() {
    let _f: fn(&u8) -> &u8 = |x| x;
}
pub fn shared<'a>() {
    let _f: &dyn Fn(&T<'a>) = &|t| {};
}
pub fn alias<'a>() {
    let _f: Named<'_, 'a> = &mut |t| {};
}
pub fn hrtb_output<'a>() {
    let _f: &dyn for<'x> Fn(&'x T<'a>) -> X<'a> = &|t| X(t.x.0);
}
"#;
        let step = |p: u64, c: u32| crate::must_some(ClosureParamRegion::push_step(p, c), "step");
        let root = ClosureParamRegion::ROOT;
        let lets = |name: &str| -> std::vec::Vec<(u64, u32, WrittenRegion)> {
            lower_regions(src, name, alloc).iter().filter(|r| r.0 == u32::MAX).map(|r| (r.1, r.2, r.3)).collect()
        };
        let (in0, out_at) = (step(root, 0), step(root, 1));

        // `fn(&u8) -> &u8`: the input's elided lifetime, the output's taking it, one late one.
        assert_eq!(lets("fn_ptr"), [(in0, 0, WrittenRegion::Late(0)), (out_at, 0, WrittenRegion::Late(0))]);
        // `dyn Fn(&T<'a>)`, written out: the `&` per call, `T`'s `'a` the owner's; the output `()`.
        assert_eq!(lets("shared"), [(in0, 0, WrittenRegion::Late(0)), (step(in0, 0), 0, WrittenRegion::Named)]);
        // Through the alias, its `&'m mut` a layer: the same record.
        assert_eq!(lets("alias"), [(in0, 0, WrittenRegion::Late(0)), (step(in0, 0), 0, WrittenRegion::Named)]);
        // `for<'x>` written, and `-> X<'a>`: the output's `'a` the owner's.
        assert_eq!(
            lets("hrtb_output"),
            [(in0, 0, WrittenRegion::Late(0)), (step(in0, 0), 0, WrittenRegion::Named), (out_at, 0, WrittenRegion::Named)]
        );
    }

    /// `|k: &str, v: Value<_>|` (`crates/blaze-std/src/pointer.rs:1434` shape): a `_` type hole
    /// inside a written closure parameter annotation records `WrittenRegion::Inferred` at the
    /// hole's structural path so `blaze-borrow` lays its inferred lifetimes as owner regions.
    #[test]
    fn front2_closure_param_regions_records_inferred_hole() {
        let src = r#"
pub struct Alloc<'a>(&'a u8);
pub struct Value<A>(A);
pub fn f<'a>(a: Alloc<'a>) {
    let _g = |k: &str, v: Value<_>| { let _ = (k, v, a); };
}
"#;
        let heap = blaze_own::testing::heap();
        let got = lower_regions(src, "f", heap.alloc());
        let step = |p: u64, c: u32| crate::must_some(ClosureParamRegion::push_step(p, c), "step");
        let root = ClosureParamRegion::ROOT;
        assert_eq!(&got[..], &[(1, step(root, 0), 0, WrittenRegion::Inferred)]);
    }

    /// `AliasPaths::expand` (`crates/blaze-ids/src/bits/tests.rs`, `blaze-lint-defs/src/set.rs`,
    /// `target-features/src/lib.rs` shape): `type BitArray<const W: usize, I = usize> = Bits<[u64; W], I>;`
    /// with both unsuffixed literal (`BitArray::<4>::all_below`) and named const (`BitArray::<WORDS, u16>::EMPTY`)
    /// must stamp `usize` onto `PNode::ConstValue { ty: Infer, bits }` before substituting into
    /// `Bits<[u64; W], I>`, preventing `Malformed(ConstValueType)` in `blaze-typeck`.
    #[test]
    fn front2_alias_path_const_arg_stamps_declared_type() {
        let src = r#"
#![no_core]
pub struct Bits<S, I = usize>(S, I);
impl<const W: usize, I> Bits<[u64; W], I> {
    pub const EMPTY: Self = Bits([0; W], loop {});
    pub fn all_below(_n: usize) -> Self { loop {} }
}
pub type BitArray<const W: usize, I = usize> = Bits<[u64; W], I>;
pub fn use_bit_array() {
    let _a = BitArray::<4>::all_below(3);
    let _b = BitArray::<2, u16>::EMPTY;
}
"#;
        let frame = crate::must_ok(Frame::new(blaze_mem::tag::Tag::Infer), "frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let heap = blaze_own::testing::heap();
        let store_alloc = heap.alloc();
        let input = CrateInput {
            name: "alias_const_arg_test",
            key: CrateItemKey(ContentId::of("alias_path_const_arg_test", b"alias_const_arg")),
            root: "/fnptr/src/lib.rs",
            shown_from: "/fnptr/",
            edition: Edition::E2024,
            implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2024), proc_macro: false, entry: false },
            features: &[],
            deps: &[],
            cfg: &[],
            script: None,
        };
        let names = crate::must_ok(resolve_crates(&[input], Sysroot::default(), &OneFile(src), &Serial, bump), "resolve");
        let front_frame = crate::must_ok(Frame::new(blaze_mem::tag::Tag::Infer), "front frame");
        let files = [SourceFile { path: "src/lib.rs", text: src }];
        let mut front = crate::must_ok(Front2::new(&names, &front_frame, &files, store_alloc), "front2");
        let prepared = Prepares::new_in(bump);
        let mut store = Store::new(front.index.lang("sized"), front.frame, store_alloc);
        let (fn_key, _, _) = crate::must_some(names
            .items(0)
            .find(|(k, _, _)| names.item_text(*k).and_then(|t| t.name) == Some("use_bit_array")), "use_bit_array");
        let body = crate::must_ok(lower_fn(&names, &prepared, &mut front.keys, &mut store, fn_key), "lower_fn");
        let tys = crate::must_ok(body.tys.view(&store.tys), "tys");
        let mut saw_expanded_array = false;
        for &arg in body.typeck.type_lists.iter() {
            if let Ok(blaze_typeck::PNode::Array(_, len)) = tys.node(arg) {
                saw_expanded_array = true;
                match tys.node(len) {
                    Ok(blaze_typeck::PNode::ConstValue { ty, .. }) => {
                        assert_eq!(
                            tys.node(ty),
                            Ok(blaze_typeck::PNode::Uint(blaze_typeck::UintTy::Usize)),
                            "expanded alias array length must carry declared `usize` type, got {:?}",
                            tys.node(ty)
                        );
                    }
                    other => panic!("expected ConstValue array length in expanded BitArray, got {other:?}"),
                }
            }
        }
        assert!(saw_expanded_array, "expected expanded `[u64; W]` in lowered BitArray path args");
    }

    /// End-to-end test for attribute proc-macros on associated items inside generic `impl` blocks
    /// (starlark's `impl<'v> ListRef<'v> { #[ref_cast_custom] pub(crate) fn new<'a>(slice: &'a [Value<'v>]) -> &'a ListRef<'v>; }`):
    /// the `;`-terminated method is replaced by the attribute proc-macro's expansion with a body,
    /// its head has `has_body == true`, and both `S::new` and its caller `from_value` lower and
    /// typecheck cleanly with zero diagnostics.
    #[test]
    fn front2_assoc_attr_proc_macro_expands_body_and_typechecks() {
        use blaze_expand::{HostAsk, HostError, HostWhy, MacroDefinition, ProcCall, ProcKind, Produced, Transparency, lex};
        use blaze_own::Alloc;

        use crate::front2::check::{BuildOrder, CheckFail, Records, check_body};
        use crate::front2::consts::Consts;
        use crate::front2::keys::{MemberKind, checker_of};
        use crate::front2::spell::Spelling;

        const PM: &str = "#![no_core]\n#[proc_macro_attribute]\npub fn my_attr(_attr: TokenStream, item: TokenStream) -> TokenStream { item }\n";
        const USER: &str = r#"#![no_core]
#[lang = "sized"]
pub trait Sized {}

pub struct S<'a>(&'a [u32]);

impl<'a> S<'a> {
    #[macros::my_attr]
    pub(crate) fn new(x: &'a [u32]) -> &'a S<'a>;
}

pub fn from_value<'a>(x: &'a [u32]) -> &'a S<'a> {
    S::new(x)
}
"#;

        const RUNNER: CrateItemKey = CrateItemKey(ContentId([17; 32]));
        struct AssocAttrRunner;
        impl<'a> SourceTexts<'a> for AssocAttrRunner {
            fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
                match (krate, path) {
                    (0, "/user/src/lib.rs") => Some(USER),
                    (1, "/macros/src/lib.rs") => Some(PM),
                    _ => None,
                }
            }
            fn proc_macro_key(&self, krate: usize) -> Option<CrateItemKey> {
                (krate == 1).then_some(RUNNER)
            }
            fn run_proc_macro<'b>(&self, _: usize, def: &MacroDefinition<'_>, call: ProcCall<'_>, alloc: Alloc<'b>) -> Result<Produced<'b>, HostError> {
                let refused = HostError { ask: HostAsk::ProcMacro, why: HostWhy::Refused };
                let (ProcKind::Attr, Some("my_attr")) = (call.kind, def.proc_name()) else {
                    return Err(refused);
                };
                let text = "pub(crate) fn new(x: &'a [u32]) -> &'a S<'a> { unsafe { &*(x as *const [u32] as *const u32 as *const S<'a>) } }";
                let tokens = crate::must_ok(lex(text, Edition::E2024, alloc), "lex the attribute fixture's output");
                Ok(crate::proc_macro_fixture::produced(tokens, alloc, Transparency::Transparent))
            }
        }

        let frame = crate::must_ok(Frame::new(blaze_mem::tag::Tag::Infer), "frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let heap = blaze_own::testing::heap();
        let store_alloc = heap.alloc();
        let inputs = [
            CrateInput {
                name: "user",
                key: CrateItemKey(ContentId::of("front2_assoc_attr_user", b"user")),
                root: "/user/src/lib.rs",
                shown_from: "/user/",
                edition: Edition::E2024,
                implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2024), proc_macro: false, entry: false },
                features: &[],
                deps: &[("macros", 1)],
                cfg: &[],
                script: None,
            },
            CrateInput {
                name: "macros",
                key: CrateItemKey(ContentId::of("front2_assoc_attr_pm", b"macros")),
                root: "/macros/src/lib.rs",
                shown_from: "/macros/",
                edition: Edition::E2024,
                implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2024), proc_macro: true, entry: false },
                features: &[],
                deps: &[],
                cfg: &[],
                script: None,
            },
        ];
        let names = crate::must_ok(resolve_crates(&inputs, Sysroot::default(), &AssocAttrRunner, &Serial, bump), "resolve");
        let front_frame = crate::must_ok(Frame::new(blaze_mem::tag::Tag::Infer), "front frame");
        let files = [SourceFile { path: "src/lib.rs", text: USER }];
        let mut front = crate::must_ok(Front2::new(&names, &front_frame, &files, store_alloc), "front2");
        let prepared = Prepares::new_in(bump);
        let mut store = Store::new(front.index.lang("sized"), front.frame, store_alloc);

        // Locate `impl<'a> S<'a>` and ensure its head + `S::new` member fn head.
        let user = crate::must_some(names.try_krate(0), "user crate");
        let impl_lib = crate::must_some(user.tables.impls.first(), "user impl").key;
        crate::must_ok(store.ensure(&names, &mut front.keys, super::Want::Impl(impl_lib)), "impl head");
        let new_ck = crate::must_some(front.keys.filed_member(checker_of(impl_lib), MemberKind::Fn, "new"), "`S::new` filed on impl");
        let new_body = crate::must_ok(lower_member(&names, &prepared, &mut front.keys, &mut store, new_ck), "lower_member `S::new`");
        let new_head = crate::must_some(store.fns.get(&new_ck), "`S::new` head in store");
        assert!(new_head.has_body, "`S::new` expanded by #[my_attr] must have has_body == true");

        // Locate and lower `from_value`.
        let (from_value_lib, _, _) = crate::must_some(names
            .items(0)
            .find(|(k, _, _)| names.item_text(*k).and_then(|t| t.name) == Some("from_value")), "from_value item");
        let from_body = crate::must_ok(lower_fn(&names, &prepared, &mut front.keys, &mut store, from_value_lib), "lower_fn `from_value`");

        // Typecheck BOTH `S::new` and `from_value` cleanly.
        let (mut buckets, mut consts) = (None, Consts::default());
        for (label, body) in [("S::new", &new_body), ("from_value", &from_body)] {
            let view = body.lowered.view();
            let spell = crate::must_ok(Spelling::of(&view), "spelling");
            let scope = body.scope(&spell);
            let mut records = Records {
                names: &names,
                keys: &mut front.keys,
                index: &front.index,
                store: &mut store,
                buckets: &mut buckets,
                order: BuildOrder::AsAsked,
                consts: Some((&mut consts, &prepared)),
            };
            match check_body(&mut records, body, &scope) {
                Ok(done) => assert!(done.diags.is_empty(), "{label} unexpected diags: {:?}", done.diags),
                Err(CheckFail::Diags { diags, .. }) => panic!("{label} typecheck diags: {diags:?}"),
                Err(err) => panic!("{label} typecheck failed: {err}"),
            }
        }
    }
}
