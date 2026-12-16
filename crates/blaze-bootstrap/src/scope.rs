//! Offline crate name resolution and macro expansion over `blaze-scope` (zero network or CAS).

use core::cell::Cell;
use core::fmt::Write as _;

use blaze_expand::{
    ExpandCx, HostAsk, HostError, HostWhy, IncludeAs, Included, MacroDefinition, Place,
    PlaceOf, ProcCall, Produced, TokenStream,
};
use blaze_id::ItemKey;
use blaze_own::{Alloc, Bump};
use crate::guarded::{Buffer, Text};
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_scope::crate_roots::Copied;
use blaze_scope::resolve::{At, CrateNames, Found, Names, SourceFile, SourceTexts, resolve_crates};
use blaze_scope::task::{Loc, Member, Par};
use blaze_scope::units::{Origin, UnitCrates};
use blaze_surface::{PathKind, ScopeError, Site};
use blaze_unit_graph::UnitId;

use crate::error::{BootstrapError, fmt_msg};
use crate::graph::ExtraCrateEnvs;

/// Scope files block-local impls and functions in synthetic expansion
/// fragments. These copy declarations and are not macro invocations.
struct BlockSource<'a> {
    owner: ItemKey,
    text: &'a str,
    copies: Option<Buffer<'a, Copied>>,
}

// The immutable member slice identifies its owner. Match text by slice
// identity just like ptr::eq, even when two expansions spell the same text.
// These addresses are used only for lookups, never for ordering or emission.
fn member_site(members: &[Member<'_>], text: &str) -> (usize, usize, usize) {
    (members.as_ptr() as usize, text.as_ptr() as usize, text.len())
}

pub(crate) struct BodyLocations<'a> {
    names: &'a Names<'a>,
    blocks: Map<ItemKey, BlockSource<'a>, FixedState, Alloc<'a>>,
    member_indices: Map<(usize, usize, usize), usize, FixedState, Alloc<'a>>,
}

impl<'a> BodyLocations<'a> {
    pub(crate) fn new(names: &'a Names<'a>, linked: &[bool]) -> Self {
        let mut count = 0;
        for (k, c) in names.crates().iter().enumerate() {
            if linked[k] {
                for members in c.tables.members.values() {
                    if members.len() > 1 {
                        count += members.len();
                    }
                }
            }
        }
        Self {
            names,
            member_indices: Map::new(MapOpts {
                hasher: FixedState, alloc: names.alloc(), capacity: Some(count),
            }),
            blocks: Map::new(MapOpts { hasher: FixedState, alloc: names.alloc(), capacity: Some(128) }),
        }
    }

    pub(crate) fn index_member(&mut self, krate: usize, owner: ItemKey, members: &[Member<'a>], i: usize) {
        let member = &members[i];
        if members.len() > 1 {
            self.member_indices.entry(member_site(members, member.text)).or_insert(i);
        }
        self.index(krate, member.key, owner, member.text);
    }

    pub(crate) fn index(&mut self, krate: usize, key: ItemKey, owner: ItemKey, text: &'a str) {
        let c = self.names.krate(krate);
        let fragment = blaze_scope::task::key_of(c.key, key, "blocks", "", 0);
        let Some(expansion) = c.expansions.get(&fragment) else { return };
        // Retain only the offset mapping. Rendering and nested-item scanning
        // use a temporary arena, and a mismatch still fails only on lookup.
        let copies = expansion.made.and_then(|made| {
            let scratch = blaze_own::HeapArena::new();
            let alloc = scratch.alloc();
            let nested = with alloc = alloc { blaze_zir::nested::scan(text) };
            let mut copies = blaze_own::LinearGuard::new(
                blaze_own::cap::Vec::<Copied>::new(),
                move |items| blaze_own::DropWith::drop_with(items, alloc),
            );
            let rendered = blaze_scope::blocks::module_text(
                text, &nested, &mut |copy| with alloc = alloc { copies.push(copy) }, alloc,
            );
            if rendered.as_str() == made.text {
                Some(Buffer::from_slice_in(copies.as_slice(), self.names.alloc()))
            } else {
                None
            }
        });
        self.blocks.insert(fragment, BlockSource { owner, text, copies });
    }

    /// Count an item-relative byte through each copied declaration. Only a
    /// real expansion fixes the site at the outermost invocation.
    pub(crate) fn locate(&self, krate: usize, mut owner: ItemKey, mut text: &'a str) -> Option<(Loc, bool)> {
        let c = self.names.krate(krate);
        let mut offset = 0u32;
        for _ in 0..=self.blocks.len() {
            let mut place = self.names.place(owner)?;
            if place.krate != krate {
                return None;
            }
            if !core::ptr::eq(self.names.item_text(owner)?.text, text) {
                let members = self.names.members(owner)?;
                let member = match members {
                    [only] if core::ptr::eq(only.text, text) => only,
                    _ => members.get(*self.member_indices.get(&member_site(members, text))?)?,
                };
                place.item = member.item;
                if let Some(call) = member.written_by {
                    place.at = At::Expansion(call);
                }
            }
            let At::Expansion(call) = place.at else {
                let At::File(file) = place.at else { return None };
                let item = c.files.get(file as usize)?.outline.items().get(place.item.at())?;
                return Some((Loc { file, offset: item.range.start.checked_add(offset)? }, false));
            };
            let Some(parent) = self.blocks.get(&call) else {
                return Some((c.tables.calls.get(&call)?.loc, true));
            };
            let made = c.expansions.get(&call)?.made?;
            let start = made.outline.items().get(place.item.at())?.range.start;
            let at = start.checked_add(offset)?;
            let copies = parent.copies.as_ref()?;
            let after = copies.partition_point(|copy| copy.to <= at);
            let copy = copies.get(after.checked_sub(1)?)?;
            let delta = at.checked_sub(copy.to)?;
            if delta >= copy.len {
                return None;
            }
            offset = copy.from.checked_add(delta)?;
            owner = parent.owner;
            text = parent.text;
        }
        None
    }
}

/// Body macros read the same unit environment, source tree and cfg as item expansion.
pub(crate) struct BodyHost<'s, 'a> {
    sources: &'s dyn SourceTexts<'a>,
    extra_envs: &'s ExtraCrateEnvs<'a>,
    krate: usize,
    names: &'a CrateNames<'a>,
    module: ItemKey,
    location: Option<(Loc, bool)>,
    shown: core::cell::OnceCell<Option<Text<'a>>>,
    module_path: core::cell::OnceCell<Option<Text<'a>>>,
    alloc: Alloc<'a>,
    // ByName keeps a position placeholder on refusal. The caller must reject that body.
    missing_place: &'s Cell<Option<PlaceOf>>,
}

impl<'s, 'a> BodyHost<'s, 'a> {
    pub(crate) fn new(
        names: &'a Names<'a>,
        sources: &'s dyn SourceTexts<'a>,
        extra_envs: &'s ExtraCrateEnvs<'a>,
        krate: usize,
        module: ItemKey,
        location: Option<(Loc, bool)>,
        alloc: Alloc<'a>,
        missing_place: &'s Cell<Option<PlaceOf>>,
    ) -> Self {
        Self {
            sources,
            extra_envs,
            krate,
            names: names.krate(krate),
            module,
            location,
            shown: core::cell::OnceCell::new(),
            module_path: core::cell::OnceCell::new(),
            alloc,
            missing_place,
        }
    }

    fn file(&self) -> Option<&'a SourceFile<'a>> {
        let (loc, _) = self.location?;
        self.names.files.get(loc.file as usize).copied()
    }

    fn synthetic_block(&self, key: ItemKey, name: &str) -> Option<bool> {
        if !blaze_scope::blocks::is_block_module(name) {
            return Some(false);
        }
        let Some(module) = self.names.made.get(&key) else { return Some(false) };
        let (At::Expansion(call), Some(index)) = (module.at, module.item) else {
            return Some(false);
        };
        let (text, outline) = self.names.outline_at(module.at)?;
        let item = outline.item(index);
        if self.names.tables.calls.contains_key(&call) {
            // A statement expansion tags its wrappers with the writing call's key.
            let Some((_, suffix)) = name.rsplit_once('_') else { return Some(false) };
            let Ok(ordinal) = suffix.parse::<u32>() else { return Some(false) };
            let expected = blaze_scope::expanded_blocks::expansion_block_name(call, ordinal, self.alloc);
            if name != expected.as_str() {
                return Some(false);
            }
        } else if item.parent.is_none() {
            // A body fragment has only synthetic modules at its top level.
            return Some(true);
        }
        // make_modules gives a block its parent's path_dir. A copied inline
        // module adds its own directory unless an explicit path overrides it.
        let parent = module.info.parent?;
        let path_dir = match self.names.made.get(&parent) {
            Some(made) => made.path_dir,
            None => self.names.tree.modules[*self.names.tree.by_key.get(&parent)?].path_dir.as_str(),
        };
        if module.dir != path_dir {
            return Some(false);
        }
        let attrs = blaze_scope::task::item_attrs(&self.names.cfg, outline, item, text, self.alloc);
        Some(attrs.path.is_none() && attrs.path_call.is_none())
    }

    fn written_module_path(&self) -> Option<&str> {
        let path = self.names.path_of(self.module)?;
        if !path.contains(blaze_scope::blocks::BLOCK_MODULE) {
            return Some(path);
        }
        let shown = self.module_path.get_or_init(|| {
            let chain = self.names.chains.get(&self.module)?;
            let mut parts = path.split("::");
            let mut out = Text::from_str_in(parts.next()?, self.alloc);
            for &key in chain.iter().rev().skip(1) {
                let name = parts.next()?;
                if !self.synthetic_block(key, name)? {
                    out.push_str("::");
                    out.push_str(name);
                }
            }
            if parts.next().is_some() {
                return None;
            }
            Some(out)
        });
        Some(shown.as_ref().map(Text::as_str).unwrap_or(path))
    }

    fn resolve_place(&self, what: PlaceOf, call: Option<u32>) -> Result<Place<'_>, HostError> {
        let place = match what {
            PlaceOf::File => {
                let shown = self.shown.get_or_init(|| {
                    let facts = self.sources.crate_env(self.krate)?.facts();
                    let mut path = Text::new_in(self.alloc);
                    facts.seen.write_shown(facts.package?, self.file()?.shown, &mut path)
                        .expect("formatting into Text cannot fail");
                    Some(path)
                });
                shown.as_ref().map(|s| Place::Text(s.as_str()))
            }
            PlaceOf::ModulePath => self.written_module_path().map(Place::Text),
            PlaceOf::Line | PlaceOf::Column => self.location.and_then(|(loc, fixed)| {
                let at = if fixed { loc.offset } else { loc.offset.checked_add(call?)? };
                what.counted(self.file()?.text, at as usize).map(Place::Number)
            }),
        };
        place.ok_or_else(|| {
            if self.missing_place.get().is_none() {
                self.missing_place.set(Some(what));
            }
            refused(HostAsk::Place)
        })
    }
}

fn refused(ask: HostAsk) -> HostError {
    HostError { ask, why: HostWhy::Refused }
}

impl ExpandCx for BodyHost<'_, '_> {
    fn env(&self, name: &str) -> Result<Option<&str>, HostError> {
        let env = self.sources.crate_env(self.krate).ok_or(refused(HostAsk::Env))?;
        let value: Option<&str> = env.get(name).map_err(|_| refused(HostAsk::Env))?
            .or_else(|| self.extra_envs.lookup(self.krate, name));
        // Pinned std asks for this target fact through its build environment.
        if value.is_none() && name == "STD_ENV_ARCH" && self.names.name == "std" {
            return Ok(self.names.cfg.atoms().iter().find_map(|&(k, v)| {
                if k == "target_arch" { v } else { None }
            }));
        }
        Ok(value)
    }

    fn cfg(&self, predicate: &TokenStream<'_>) -> Result<bool, HostError> {
        let mut cfg = crate::front::CrateCfg(&self.names.cfg);
        blaze_zir::body::cfg_outcome(predicate, &mut cfg, self.alloc)
    }

    fn cfg_version_enabled(&self) -> bool {
        self.names.cfg.cfg_version_enabled()
    }

    fn include(&self, written: &str, _how: IncludeAs) -> Result<Included<'_>, HostError> {
        let file = self.file().ok_or(refused(HostAsk::Include))?;
        let env = self.sources.crate_env(self.krate).ok_or(refused(HostAsk::Include))?;
        let Some(path) = blaze_scope::included::included_file(
            env.read_folder(), Some(env.seen()), file.path, written, self.alloc,
        ) else {
            return Ok(Included::Outside);
        };
        match self.sources.source_data(self.krate, file.path, path.as_str()) {
            Found::Known(bytes) => Ok(Included::Bytes(bytes)),
            Found::Absent => Ok(Included::Missing),
            Found::Unknown(_) => Err(HostError { ask: HostAsk::Include, why: HostWhy::Unreadable }),
        }
    }

    fn place(&self, what: PlaceOf) -> Result<Place<'_>, HostError> {
        self.resolve_place(what, None)
    }

    fn place_of_call(&self, what: PlaceOf, call: u32) -> Result<Place<'_>, HostError> {
        self.resolve_place(what, Some(call))
    }

    fn run_proc_macro<'b>(
        &self,
        def: &MacroDefinition<'_>,
        call: ProcCall<'_>,
        alloc: Alloc<'b>,
    ) -> Result<Produced<'b>, HostError> {
        self.sources.run_proc_macro(self.krate, def, call, alloc)
    }
}

/// Summary counts from a verified offline workspace name-resolution pass.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScopeSummary {
    pub crates: usize,
    pub toolchain_crates: usize,
    pub workspace_crates: usize,
    pub modules: usize,
    pub items: usize,
}

/// Runs deterministic offline name resolution with caller-supplied file scheduling.
pub fn resolve_workspace<'a, S: SourceTexts<'a>, P: Par>(
    crates: &'a UnitCrates<'a>,
    sources: &S,
    par: &P,
    bump: Bump<'a>,
) -> Result<Names<'a>, BootstrapError<'a>> {
    let alloc = bump.alloc();
    let inputs = crates.checked_inputs().map_err(|refused| {
        BootstrapError::Units(fmt_msg(format_args!("{}", refused.why), alloc))
    })?;
    resolve_crates(&inputs, crates.sysroot, sources, par, bump).map_err(|err| {
        BootstrapError::Scope(fmt_msg(format_args!("{err}"), alloc))
    })
}

/// Finds the crate index in `crates` corresponding to the selected workspace binary `UnitId`.
pub fn crate_index_of_unit<'a>(
    crates: &UnitCrates<'_>,
    unit: UnitId,
    alloc: Alloc<'a>,
) -> Result<usize, BootstrapError<'a>> {
    crates
        .crates
        .iter()
        .position(|c| c.origin == Origin::Unit(unit))
        .ok_or_else(|| {
            BootstrapError::Units(fmt_msg(
                format_args!("selected binary unit u{} was not included in UnitCrates", unit.0),
                alloc,
            ))
        })
}

/// Verifies every non-proc-macro workspace crate resolved cleanly without scope errors.
///
/// Refuses immediately on any unresolved import, macro, extern crate, duplicate definition, or
/// refused expansion (no silent fallbacks).
pub fn verify_workspace_scopes<'a>(
    names: &Names<'_>,
    crates: &UnitCrates<'_>,
    alloc: Alloc<'a>,
) -> Result<ScopeSummary, BootstrapError<'a>> {
    if names.crates().len() != crates.crates.len() {
        return Err(BootstrapError::Scope(fmt_msg(
            format_args!("resolved {} crates for {} inputs", names.crates().len(), crates.crates.len()),
            alloc,
        )));
    }
    let mut toolchain_crates = 0usize;
    let mut modules = 0usize;
    let mut items = 0usize;
    let mut err_count = 0usize;
    let mut report = Text::new_in(alloc);

    const MAX_REPORTED: usize = 32;

    for (k, c) in names.crates().iter().enumerate() {
        modules += names.modules(k).count();
        items += names.items(k).count();

        // The leading toolchain count excludes the proc-macro target's own sysroot.
        if matches!(crates.crates[k].origin, Origin::Toolchain { .. }) {
            toolchain_crates += 1;
            continue;
        }
        if c.implicit.proc_macro {
            continue;
        }
        for done in c.done.values() {
            let scope = done.scope.as_ref();
            for error in scope.errors.iter() {
                err_count += 1;
                if err_count <= MAX_REPORTED {
                    format_scope_error(&mut report, c, scope.module, error);
                }
            }
        }
    }

    if err_count > 0 {
        if err_count > MAX_REPORTED {
            writeln!(report, "  ... and {} more scope error(s)", err_count - MAX_REPORTED)
                .expect("formatting into Text cannot fail");
        }
        return Err(BootstrapError::ScopeErrors(report));
    }

    Ok(ScopeSummary {
        crates: names.crates().len(),
        toolchain_crates,
        workspace_crates: names.crates().len() - toolchain_crates,
        modules,
        items,
    })
}

fn format_scope_error(
    out: &mut Text<'_>,
    c: &CrateNames<'_>,
    module: ItemKey,
    error: &ScopeError<&str, blaze_surface::Path<'_, &str>>,
) {
    let site = match error {
        ScopeError::Import { site, .. } | ScopeError::WiderReexport { site, .. } => Some(Site::Import(*site)),
        ScopeError::Ambiguous { site, .. } | ScopeError::Inconsistent { site, .. } => Some(*site),
        ScopeError::Macro { call, .. } | ScopeError::RecursionLimit { call }
        | ScopeError::Refused { call, .. } => Some(Site::Call(*call)),
        ScopeError::ExternCrate { .. } | ScopeError::RestrictedNotAncestor { .. }
        | ScopeError::Duplicate { .. } => None,
    };
    let loc = match site {
        Some(Site::Import(site)) => c.tables.use_locs.get(&site.expansion.unwrap_or(module))
            .and_then(|locs| locs.get(site.index as usize).copied()),
        Some(Site::Call(call)) => c.tables.calls.get(&call).map(|src| src.loc),
        None => None,
    };
    write!(out, "  {}: ", c.name).expect("formatting into Text cannot fail");
    match loc.and_then(|l| c.line_of(l)) {
        Some((file, line)) => write!(out, "{}:{line}", file.shown).expect("formatting into Text cannot fail"),
        None => out.push_str(c.path_of(module).unwrap_or("<root>")),
    }
    match error {
        ScopeError::Import { path, segment, why, .. } => {
            out.push_str(": unresolved import `");
            write_path(out, path.kind, &path.segments);
            writeln!(out, "` at segment {segment} ({why:?})")
        }
        ScopeError::Macro { path, segment, why, .. } => {
            out.push_str(": unresolved macro `");
            write_path(out, path.kind, &path.segments);
            writeln!(out, "!` at segment {segment} ({why:?})")
        }
        ScopeError::ExternCrate { name } => writeln!(out, ": extern crate `{name}` not found"),
        ScopeError::RestrictedNotAncestor { path } => {
            out.push_str(": visibility path `");
            write_path(out, path.kind, &path.segments);
            writeln!(out, "` is not an ancestor module")
        }
        ScopeError::Duplicate { ns, name, .. } => writeln!(out, ": duplicate {ns:?} definition `{name}`"),
        ScopeError::WiderReexport { ns, name, .. } => writeln!(out, ": re-export of private {ns:?} item `{name}`"),
        ScopeError::Ambiguous { ns, name, kind, .. } => writeln!(out, ": ambiguous {ns:?} `{name}` ({kind:?})"),
        ScopeError::Inconsistent { ns, name, .. } => writeln!(out, ": inconsistent {ns:?} resolution for `{name}`"),
        ScopeError::RecursionLimit { .. } => writeln!(out, ": macro recursion limit exceeded"),
        ScopeError::Refused { call, name, why } => {
            use blaze_scope::resolve::{ExpandNote, NamesNote};
            let failure = c.notes.iter().find_map(|note: &NamesNote<'_>| match note {
                NamesNote::Expand { call: key, note, .. } => match note {
                    ExpandNote::Failed { failed, .. } => (key == call).then_some(failed),
                    ExpandNote::UnknownCall | ExpandNote::ItemAttrs { .. }
                    | ExpandNote::AttrNotFound { .. } | ExpandNote::NoDefinition { .. }
                    | ExpandNote::Lex { .. } | ExpandNote::BuiltinUnknown { .. }
                    | ExpandNote::BuiltinOtherCalled { .. } | ExpandNote::Eager { .. }
                    | ExpandNote::Expand { .. } | ExpandNote::Diagnostic { .. }
                    | ExpandNote::NotItems { .. } | ExpandNote::ForeignDollarCrate { .. }
                    | ExpandNote::RootsLost { .. } | ExpandNote::NestedInput { .. }
                    | ExpandNote::ProcModule { .. } => None,
                },
                NamesNote::Lower(..) | NamesNote::Root(..)
                | NamesNote::PreludeImportOutsideRoot { .. } | NamesNote::DeclsRecord { .. }
                | NamesNote::Made { .. } | NamesNote::ExternDropped { .. } => None,
            });
            match failure {
                Some(failed) => writeln!(out, ": macro `{name}` refused ({failed})"),
                None => writeln!(out, ": macro `{name}` refused ({why:?})"),
            }
        }
    }
    .expect("formatting into Text cannot fail");
}

fn write_path(out: &mut Text<'_>, kind: PathKind, segments: &[&str]) {
    match kind {
        PathKind::Plain => {}
        PathKind::Crate => out.push_str("crate::"),
        PathKind::SelfMod => out.push_str("self::"),
        PathKind::Super(n) => {
            for _ in 0..n {
                out.push_str("super::");
            }
        }
        PathKind::Abs => out.push_str("::"),
        PathKind::DollarCrate(_) => out.push_str("$crate::"),
    }
    for (i, seg) in segments.iter().enumerate() {
        if i > 0 {
            out.push_str("::");
        }
        out.push_str(seg);
    }
}
