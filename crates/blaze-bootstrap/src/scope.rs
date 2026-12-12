//! Offline crate name resolution and macro expansion over `blaze-scope` (`Serial`, zero network,
//! zero CAS store).

use core::cell::Cell;
use core::fmt::Write as _;

use blaze_expand::{
    ExpandCx, HostAsk, HostError, HostWhy, IncludeAs, Included, MacroDefinition, Place,
    PlaceOf, ProcCall, Produced, TokenStream,
};
use blaze_id::ItemKey;
use blaze_own::{AString, AVec, Alloc, Bump};
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_scope::crate_roots::Copied;
use blaze_scope::resolve::{At, CrateNames, Found, Names, SourceFile, SourceTexts, resolve_crates};
use blaze_scope::task::{Loc, Serial};
use blaze_scope::units::{Origin, UnitCrates};
use blaze_surface::{PathKind, ScopeError};
use blaze_unit_graph::UnitId;

use crate::error::{BootstrapError, fmt_msg};

/// Scope files block-local impls and functions in synthetic expansion
/// fragments. These copy declarations and are not macro invocations.
struct BlockSource<'a> {
    owner: ItemKey,
    text: &'a str,
    copies: core::cell::OnceCell<Option<AVec<'a, Copied>>>,
}

pub(crate) struct BodyLocations<'a> {
    names: &'a Names<'a>,
    blocks: Map<ItemKey, BlockSource<'a>, FixedState, Alloc<'a>>,
}

impl<'a> BodyLocations<'a> {
    pub(crate) fn new(names: &'a Names<'a>) -> Self {
        Self {
            names,
            blocks: Map::new(MapOpts { hasher: FixedState, alloc: names.alloc(), capacity: Some(128) }),
        }
    }

    pub(crate) fn index(&mut self, krate: usize, key: ItemKey, owner: ItemKey, text: &'a str) {
        let c = self.names.krate(krate);
        let fragment = blaze_scope::task::key_of(c.key, key, "blocks", "", 0);
        if c.expansions.get(&fragment).is_some() {
            self.blocks.insert(fragment, BlockSource { owner, text, copies: core::cell::OnceCell::new() });
        }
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
                let member = self.names.members(owner)?.iter().find(|m| core::ptr::eq(m.text, text))?;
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
            let copies = parent.copies.get_or_init(|| {
                let alloc = self.names.alloc();
                let nested = blaze_zir::nested::scan(parent.text, alloc);
                let mut copies: AVec<'_, Copied> = AVec::new_in(alloc);
                let rendered = blaze_scope::blocks::module_text(
                    parent.text, &nested, &mut |copy| copies.push(copy), alloc,
                );
                (rendered.as_str() == made.text).then_some(copies)
            }).as_ref()?;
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
    krate: usize,
    names: &'a CrateNames<'a>,
    module: ItemKey,
    location: Option<(Loc, bool)>,
    shown: core::cell::OnceCell<Option<AString<'a>>>,
    alloc: Alloc<'a>,
    // ByName keeps a position placeholder on refusal. The caller must reject that body.
    missing_place: &'s Cell<Option<PlaceOf>>,
}

impl<'s, 'a> BodyHost<'s, 'a> {
    pub(crate) fn new(
        names: &'a Names<'a>,
        sources: &'s dyn SourceTexts<'a>,
        krate: usize,
        module: ItemKey,
        location: Option<(Loc, bool)>,
        alloc: Alloc<'a>,
        missing_place: &'s Cell<Option<PlaceOf>>,
    ) -> Self {
        Self {
            sources,
            krate,
            names: names.krate(krate),
            module,
            location,
            shown: core::cell::OnceCell::new(),
            alloc,
            missing_place,
        }
    }

    fn file(&self) -> Option<&'a SourceFile<'a>> {
        let (loc, _) = self.location?;
        self.names.files.get(loc.file as usize).copied()
    }

    fn resolve_place(&self, what: PlaceOf, call: Option<u32>) -> Result<Place<'_>, HostError> {
        let place = match what {
            PlaceOf::File => {
                let shown = self.shown.get_or_init(|| {
                    let env = self.sources.crate_env(self.krate)?;
                    env.shown_file(self.file()?.shown, self.alloc)
                });
                shown.as_ref().map(|s| Place::Text(s.as_str()))
            }
            PlaceOf::ModulePath => self.names.path_of(self.module).map(Place::Text),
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
        let value = env.get(name).map_err(|_| refused(HostAsk::Env))?;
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

/// Runs deterministic single-threaded offline name resolution over `crates` and `sources`.
pub fn resolve_workspace<'a, S: SourceTexts<'a>>(
    crates: &'a UnitCrates<'a>,
    sources: &S,
    bump: Bump<'a>,
) -> Result<Names<'a>, BootstrapError<'a>> {
    let alloc = bump.alloc();
    let inputs = crates.checked_inputs().map_err(|refused| {
        BootstrapError::Units(fmt_msg(format_args!("{}", refused.why), alloc))
    })?;
    resolve_crates(&inputs, crates.sysroot, sources, &Serial, bump).map_err(|err| {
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
    let mut modules = 0usize;
    let mut items = 0usize;
    let mut err_count = 0usize;
    let mut report = AString::new_in(alloc);

    const MAX_REPORTED: usize = 32;

    for (k, c) in names.crates().iter().enumerate() {
        modules += names.modules(k).count();
        items += names.items(k).count();

        if k < crates.toolchain || c.implicit.proc_macro {
            continue;
        }
        for done in c.done.values() {
            let mpath = c.path_of(done.scope.module).unwrap_or("<root>");
            for error in done.scope.errors.iter() {
                err_count += 1;
                if err_count <= MAX_REPORTED {
                    format_scope_error(&mut report, c, done.scope.module, mpath, error);
                }
            }
        }
    }

    if err_count > 0 {
        if err_count > MAX_REPORTED {
            writeln!(report, "  ... and {} more scope error(s)", err_count - MAX_REPORTED)
                .expect("formatting into AString cannot fail");
        }
        return Err(BootstrapError::ScopeErrors(report));
    }

    Ok(ScopeSummary {
        crates: names.crates().len(),
        toolchain_crates: crates.toolchain,
        workspace_crates: names.crates().len().saturating_sub(crates.toolchain),
        modules,
        items,
    })
}

fn format_scope_error(
    out: &mut AString<'_>,
    c: &CrateNames<'_>,
    module: blaze_id::ItemKey,
    mpath: &str,
    error: &ScopeError<&str, blaze_surface::Path<'_, &str>>,
) {
    match error {
        ScopeError::Import { site, path, segment, why } => {
            let fragment = site.expansion.unwrap_or(module);
            let loc = c
                .tables
                .use_locs
                .get(&fragment)
                .and_then(|locs| locs.get(site.index as usize).copied());
            write!(out, "  {}: ", c.name).expect("formatting into AString cannot fail");
            write_loc(out, c, mpath, loc);
            out.push_str(": unresolved import `");
            write_path(out, path.kind, &path.segments);
            writeln!(out, "` at segment {segment} ({why:?})")
                .expect("formatting into AString cannot fail");
        }
        ScopeError::Macro { call, path, segment, why } => {
            let loc = c.tables.calls.get(call).map(|src| src.loc);
            write!(out, "  {}: ", c.name).expect("formatting into AString cannot fail");
            write_loc(out, c, mpath, loc);
            out.push_str(": unresolved macro `");
            write_path(out, path.kind, &path.segments);
            writeln!(out, "!` at segment {segment} ({why:?})")
                .expect("formatting into AString cannot fail");
        }
        ScopeError::ExternCrate { name } => {
            writeln!(out, "  {}: {mpath}: extern crate `{name}` not found", c.name)
                .expect("formatting into AString cannot fail");
        }
        ScopeError::RestrictedNotAncestor { path } => {
            write!(out, "  {}: {mpath}: visibility path `", c.name)
                .expect("formatting into AString cannot fail");
            write_path(out, path.kind, &path.segments);
            out.push_str("` is not an ancestor module\n");
        }
        ScopeError::Duplicate { ns, name, .. } => {
            writeln!(out, "  {}: {mpath}: duplicate {ns:?} definition `{name}`", c.name)
                .expect("formatting into AString cannot fail");
        }
        ScopeError::WiderReexport { ns, name, .. } => {
            writeln!(out, "  {}: {mpath}: re-export of private {ns:?} item `{name}`", c.name)
                .expect("formatting into AString cannot fail");
        }
        ScopeError::Ambiguous { ns, name, kind, .. } => {
            writeln!(out, "  {}: {mpath}: ambiguous {ns:?} `{name}` ({kind:?})", c.name)
                .expect("formatting into AString cannot fail");
        }
        ScopeError::Inconsistent { ns, name, .. } => {
            writeln!(out, "  {}: {mpath}: inconsistent {ns:?} resolution for `{name}`", c.name)
                .expect("formatting into AString cannot fail");
        }
        ScopeError::RecursionLimit { call } => {
            let loc = c.tables.calls.get(call).map(|src| src.loc);
            write!(out, "  {}: ", c.name).expect("formatting into AString cannot fail");
            write_loc(out, c, mpath, loc);
            out.push_str(": macro recursion limit exceeded\n");
        }
        ScopeError::Refused { call, name, why } => {
            use blaze_scope::resolve::{ExpandNote, NamesNote};
            let loc = c.tables.calls.get(call).map(|src| src.loc);
            write!(out, "  {}: ", c.name).expect("formatting into AString cannot fail");
            write_loc(out, c, mpath, loc);
            let failure = c.notes.iter().find_map(|note| match note {
                NamesNote::Expand { call: key, note: ExpandNote::Failed { failed, .. }, .. }
                    if key == call => Some(failed),
                _ => None,
            });
            match failure {
                Some(failed) => writeln!(out, ": macro `{name}` refused ({failed})"),
                None => writeln!(out, ": macro `{name}` refused ({why:?})"),
            }
            .expect("formatting into AString cannot fail");
        }
    }
}

fn write_loc(out: &mut AString<'_>, c: &CrateNames<'_>, mpath: &str, loc: Option<Loc>) {
    match loc.and_then(|l| c.line_of(l)) {
        Some((file, line)) => {
            write!(out, "{}:{line}", file.shown).expect("formatting into AString cannot fail");
        }
        None => out.push_str(mpath),
    }
}

fn write_path(out: &mut AString<'_>, kind: PathKind, segments: &[&str]) {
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
