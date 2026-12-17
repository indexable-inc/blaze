//! A body's macro calls resolved by the names library: [`Scoped`] is the [`MacroNames`] of
//! one module, which a [`blaze_zir::body::by_name::ByName`] made with `with_names` expands through. A
//! call's path becomes a [`Written`] path and goes to blaze-scope's
//! `Names::definition_at`, the one place a macro's source becomes a definition (the names
//! fill builds its own there too, so an item and a body never disagree on what a path names).
//!
//! Where a path is resolved (the Reference, "Macros By Example", Hygiene: "By default, all
//! identifiers referred to in a macro expansion are looked up as if they appeared at the
//! invocation site", with `$crate` the exception, "the crate where the macro was defined";
//! and a `macro` is def-site, its names resolved where it is written):
//! - a path the body writes: in the body's module, after the macros the body defines before
//!   it (textual scope wins over path-based scope);
//! - a path an expansion wrote: `$crate::m` in the crate the expansion's mark names (the
//!   definition's); a path under an opaque mark (a `macro`'s) in the definition's module;
//!   every other path at the call site, the body's module, as a written one.
//!
//! A procedural macro (the names give no source for it) becomes blaze-expand's proc-macro
//! definition, which the host's `ExpandCx::run_proc_macro` runs.
//!
//! A `macro_rules!` or `macro` is lexed and compiled (blaze-expand's `prepare`) once per
//! build, not at each call: [`Prepares`] holds each by the key of the item that defines it,
//! found by the path's lookup before any work (one entry per distinct macro called).

#![forbid(unsafe_code)]

use blaze_expand::{DefAt, DefSite, Export, LocalInner, MacroDefinition, ProcKind};
use blaze_own::{Alloc, LinearGuard, cap::Vec};
use crate::names::{PathError as NameError, Unheld, Why, World, Written};
// The one home of the prepared definitions, shared with the item-position expansions.
pub use crate::prepares::Prepares;
use crate::prepares::Kept;
use crate::resolve::{ExpandNote, MacroDefError, Names};
use crate::task::{MacroBody, MacroSrc};
use crate::{CallShape, Namespace, PathKind};
use blaze_surface::ItemKey;

use blaze_zir::body::by_name::{MacroNames, NoMacro, PathAt, Resolved};
use blaze_zir::body::expand::{MacroLookupError, PathError};

/// Project a names-library refusal into a ZIR body macro lookup error.
pub fn macro_lookup_error(error: MacroDefError<'_>) -> MacroLookupError<'_> {
    match error {
        MacroDefError::Path(error) => {
            let path = PathError { module: error.module, at: error.at, why: error.why.text() };
            match error.why {
                Why::NotFound => MacroLookupError::NotFound(path),
                Why::NotRead { .. } => MacroLookupError::Need(path),
                Why::Refused { .. } => MacroLookupError::RefusedPath(path),
                Why::Private | Why::Ambiguous | Why::NotAModule | Why::SuperPastRoot | Why::Unbounded | Why::Empty => MacroLookupError::Path(path),
            }
        }
        MacroDefError::NoSource { krate, .. } => MacroLookupError::NoSource { krate },
        MacroDefError::Refused(note) => {
            let (category, cause) = match note {
                ExpandNote::UnknownCall => ("UnknownCall", "the lowering does not know this macro call"),
                ExpandNote::ItemAttrs { .. } => ("ItemAttrs", "the item's attributes leave no macro input"),
                ExpandNote::AttrNotFound { .. } => ("AttrNotFound", "the macro is absent from the item's attributes"),
                ExpandNote::NoDefinition { .. } => ("NoDefinition", "the macro's definition is not held"),
                ExpandNote::Lex { .. } => ("Lex", "the macro's definition does not lex"),
                ExpandNote::BuiltinUnknown { .. } => ("BuiltinUnknown", "the builtin macro has no expansion form"),
                ExpandNote::BuiltinOtherCalled { .. } => ("BuiltinOtherCalled", "the builtin macro was called with another shape"),
                ExpandNote::Eager { .. } => ("Eager", "an eager input's macro call could not be expanded"),
                ExpandNote::Expand { error: blaze_expand::ExpandError::MacrosForbiddenInBlazeEdition { .. }, .. } =>
                    ("MacrosForbiddenInBlazeEdition", "the calling crate's edition forbids Rust macros"),
                ExpandNote::Expand { .. } => ("Expand", "the macro definition could not be constructed"),
                ExpandNote::Diagnostic { .. } => ("Diagnostic", "the macro reported a diagnostic"),
                ExpandNote::Failed { .. } => ("Failed", "the macro expansion failed"),
                ExpandNote::NotItems { message, .. } => ("NotItems", message),
                ExpandNote::ForeignDollarCrate { .. } => ("ForeignDollarCrate", "the definition mixes `$crate` tokens from different crates"),
                ExpandNote::RootsLost { .. } => ("RootsLost", "the expansion lost the marks of its crate roots"),
                ExpandNote::NestedInput { .. } => ("NestedInput", "the nested call's input is not a range of its expansion"),
                ExpandNote::ProcModule { why, .. } => {
                    let cause = match why {
                        crate::resolve::ProcUnusable::NoRunner => "no runner holds the procedural macro's crate",
                        crate::resolve::ProcUnusable::Module(why) | crate::resolve::ProcUnusable::Run(why) => why,
                    };
                    ("ProcModule", cause)
                }
            };
            MacroLookupError::Refused { category, cause }
        }
    }
}

/// The macro names of one module: see the module's doc.
pub struct Scoped<'d, 'p: 'd> {
    /// The names, and every definition built from them, live for `'p` (the build's); this
    /// body's resolver is borrowed for `'d`.
    pub names: &'d Names<'p>,
    /// The module the body is in (blaze-scope's `Names::module_of` of its item). The
    /// `macro_rules!` the body itself writes are in textual scope before any of these names:
    /// the driver hands them to each call ([`blaze_zir::body::expand::BodyCall::locals`]).
    pub module: ItemKey,
    /// The definitions prepared so far, shared by every body's `Scoped` over `names`; `None`
    /// prepares a definition at each call (a caller with no place to keep them across bodies).
    pub prepared: Option<&'d Prepares<'p>>,
}

/// A kept definition as this resolver answers it.
fn resolved<'d, 'a>(kept: Kept<'d>) -> Resolved<'d, 'a>
where
    'd: 'a,
{
    match kept {
        Kept::Prepared(prepared) => Resolved::Prepared(prepared),
        Kept::Written(def) => Resolved::Def(def.clone()),
        Kept::Failed { def, error } => Resolved::Failed { def, error },
    }
}

/// A module lookup tied to one body's source position, including calls without a block module.
pub struct BodyScoped<'d, 'p: 'd> {
    scope: Scoped<'d, 'p>,
    cut: u32,
}

impl<'d, 'p: 'd> Scoped<'d, 'p> {
    /// Use the body's own source position. A module alone cannot distinguish two
    /// functions separated by a `macro_rules!` definition.
    pub fn for_body(self, body: ItemKey) -> Result<BodyScoped<'d, 'p>, NameError> {
        let missing = NameError { module: self.module, at: 0, why: Why::NotRead { module: body, layer: Unheld::Step } };
        let cut = self.names.scope(self.module).and_then(|scope| scope.mark(body)).ok_or(missing)?;
        Ok(BodyScoped { scope: self, cut })
    }

    fn resolve_at<'a>(&self, path: &str, at: PathAt, kind: ProcKind, alloc: Alloc<'a>, body: Option<&BodyScoped<'d, 'p>>) -> Result<Resolved<'d, 'a>, NoMacro<'a>>
    where
        'd: 'a,
    {
        let mut segments = LinearGuard::new(Vec::new(), move |v: Vec<&str>| with alloc = alloc { v.free() });
        with alloc = alloc {
            segments.extend_from_iter(path.split(|c: char| c == ':' || c.is_whitespace()).filter(|s| !s.is_empty()));
        }
        let absolute = path.trim_start().starts_with(':');
        let Some(&first) = segments.first() else { return Err(NoMacro::NotAPath) };
        if segments.iter().skip(1).any(|s| matches!(*s, "$crate" | "crate")) {
            return Err(NoMacro::NotAPath);
        }
        // Where the call's name is read, by its first token's mark: the one rule
        // (`blaze_zir::body::mark_site::site_of`). For a single-segment bare function-like macro call
        // emitted by a `#[macro_export(local_inner_macros)]` macro, resolve in the defining
        // crate (`$crate::name!`).
        let site = blaze_zir::body::mark_site::site_of(at.mark, first, absolute, self.module).map_err(NoMacro::Site)?;
        let local_inner_krate = match (kind, site.dollar_crate) {
            (ProcKind::FnLike, None) => blaze_zir::body::mark_site::local_inner_crate(at.mark, first, segments.len(), absolute),
            (ProcKind::Attr | ProcKind::Derive, _) | (ProcKind::FnLike, Some(_)) => None,
        };
        let (written_kind, rest) = match (first, site.dollar_crate, local_inner_krate) {
            _ if absolute => (PathKind::Abs, 0),
            (_, Some(krate), _) => (PathKind::DollarCrate(krate), 1),
            (_, None, Some(krate)) => (PathKind::DollarCrate(krate), 0),
            (first, None, None) => match first {
            "crate" => (PathKind::Crate, 1),
            "self" => (PathKind::SelfMod, 1),
            "super" => {
                let supers = segments.iter().take_while(|s| **s == "super").count();
                (PathKind::Super(u8::try_from(supers).map_err(|_| NoMacro::NotAPath)?), supers)
            }
            _ => (PathKind::Plain, 0),
            },
        };
        for seg in &mut segments[rest..] {
            *seg = crate::task::unraw(seg);
        }
        let written = Written { kind: written_kind, segments: &segments[rest..] };
        let shape = match kind {
            ProcKind::FnLike => CallShape::FnLike,
            ProcKind::Attr => CallShape::Attr,
            ProcKind::Derive => CallShape::Derive,
        };
        let call_site = blaze_zir::body::by_name::call_site_path(path, at.mark);
        let module = if call_site { at.block.unwrap_or(site.module) } else { site.module };
        // Resolve once. The prepared key and its source must agree even under shadowing.
        let found = match body {
            Some(body) if call_site && module == self.module => self.names.macro_at_cut(module, written, Some(body.cut), alloc),
            Some(_) | None => self.names.item_at(module, Namespace::Macros, written, alloc),
        }
        .and_then(|item| item.for_call(module, written.segments.len(), shape))
        .map_err(|error| NoMacro::Names(macro_lookup_error(MacroDefError::Path(error))))?;
        // Marks can redirect lookup to a dependency. Policy still belongs to the
        // body, including when Rust already prepared the same definition.
        let caller = self.names.caller_edition(self.module)
            .map_err(|error| NoMacro::Names(macro_lookup_error(MacroDefError::Path(error))))?;
        let allowed = !blaze_expand::denies_rust_macros(caller);
        let rules_item = match (self.prepared.filter(|_| allowed), found.macro_src) {
            (Some(prepared), Some(src @ MacroSrc { body: MacroBody::Rules(_) | MacroBody::Macro2 { .. }, .. })) => {
                if let Some(kept) = prepared.get(found.def.key) {
                    return Ok(resolved(kept));
                }
                Some((prepared, found.def.key, src))
            }
            (None, _) | (Some(_), None) => None,
            (Some(_), Some(MacroSrc {
                body: MacroBody::BuiltinFn(_) | MacroBody::BuiltinDerive { .. } | MacroBody::BuiltinOther(_) | MacroBody::Proc { .. },
                ..
            })) => None,
        };
        let names: &Names<'p> = self.names;
        let built = match rules_item {
            Some((prepared, item, src)) => {
                let owner = names.krate(found.krate);
                prepared.keep_source(item, src, owner.key, owner.proc_key, owner.edition, shape)
                    .map(resolved).map_err(MacroDefError::Refused)
            }
            None => {
                let names: &Names<'a> = names;
                names.definition_at(found, shape, caller, alloc).map(Resolved::Def)
            }
        };
        match built {
            Ok(resolved) => Ok(resolved),
            Err(MacroDefError::NoSource { krate, .. }) if allowed => {
                // A procedural macro: its crate's runner, by the name it is defined under. The
                // last segment is that name unless a `use .. as` renamed it, which the names do
                // not record for a proc macro yet. The definition names the crate by its
                // RUNNER's key, as blaze-scope's `definition_of` does (the runner knows a crate
                // by no other key); a crate no runner holds has no definition.
                let name = segments.last().copied().unwrap_or(first);
                let owner = names.krate(krate);
                let no_source = || NoMacro::Names(MacroLookupError::NoSource { krate });
                let Some(runner) = owner.proc_key else { return Err(no_source()) };
                let at = DefAt {
                    site: DefSite { krate: runner, module: None },
                    edition: owner.edition,
                    export: Export::Exported,
                    local_inner: LocalInner::No,
                    transparency: None,
                };
                MacroDefinition::proc_macro(runner, kind, name, &[], at, alloc)
                    .map(Resolved::Def)
                    .map_err(|error| NoMacro::Names(MacroLookupError::Refused {
                        category: "ProcMacro",
                        cause: match error {
                            blaze_expand::StreamError::TooLarge { .. } => "the procedural macro name exceeds the text table limit",
                            blaze_expand::StreamError::MalformedAttribute { .. } => "malformed procedural macro attribute",
                            blaze_expand::StreamError::ForcedKeyword => "unrepresentable procedural macro keyword",
                            blaze_expand::StreamError::NoSuchContext { .. } => "missing procedural macro token context",
                        },
                    }))
            }
            Err(e) => Err(NoMacro::Names(macro_lookup_error(e))),
        }
    }
}

impl<'d, 'p: 'd> MacroNames<'d> for BodyScoped<'d, 'p> {
    fn resolve<'a>(&self, path: &str, at: PathAt, kind: ProcKind, alloc: Alloc<'a>) -> Result<Resolved<'d, 'a>, NoMacro<'a>>
    where
        'd: 'a,
    {
        self.scope.resolve_at(path, at, kind, alloc, Some(self))
    }

    fn local_site(&self) -> Option<DefSite> {
        self.scope.local_site()
    }
}

impl<'d, 'p: 'd> MacroNames<'d> for Scoped<'d, 'p> {
    fn resolve<'a>(&self, path: &str, at: PathAt, kind: ProcKind, alloc: Alloc<'a>) -> Result<Resolved<'d, 'a>, NoMacro<'a>>
    where
        'd: 'a,
    {
        self.resolve_at(path, at, kind, alloc, None)
    }

    /// The crate of the body's module.
    fn local_site(&self) -> Option<DefSite> {
        let krate = self.names.crate_of(self.module)?;
        Some(DefSite { krate: self.names.krate(krate).key, module: None })
    }
}
