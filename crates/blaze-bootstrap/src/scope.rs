//! Offline crate name resolution and macro expansion over `blaze-scope` (zero network or CAS).

use core::cell::Cell;
use core::fmt::Write as _;

use blaze_expand::{
    ExpandCx, HostAsk, HostError, HostWhy, IncludeAs, Included, MacroDefinition, Place,
    PlaceOf, ProcCall, Produced, TokenStream,
};
use blaze_id::{CrateItemKey, ItemKey};
use blaze_own::{Alloc, Bump};
use crate::guarded::{Buffer, Text};
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_scope::crate_roots::Copied;
use blaze_scope::body_macros::{BodyScoped, Scoped};
use blaze_scope::resolve::{At, CrateNames, Found, Names, SourceFile, SourceTexts, resolve_crates};
use blaze_scope::task::{Loc, Par, Scratch, Serial};
use blaze_scope::units::{Origin, UnitCrates};
use blaze_surface::{PathKind, ScopeError, Site};
use blaze_unit_graph::UnitId;
use blaze_zir::body::by_name::{MacroNames, NoMacro, PathAt, Resolved};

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
    (members.as_ptr().addr(), text.as_ptr().addr(), text.len())
}

pub(crate) struct BodyLocations<'a> {
    names: &'a Names<'a>,
    included: Map<ItemKey, Option<u32>, FixedState, Alloc<'a>>,
    blocks: Map<ItemKey, BlockSource<'a>, FixedState, Alloc<'a>>,
    member_indices: Map<(usize, usize, usize), usize, FixedState, Alloc<'a>>,
}

impl<'a> BodyLocations<'a> {
    pub(crate) fn new(names: &'a Names<'a>) -> Self {
        Self {
            names,
            included: Map::new(MapOpts { hasher: FixedState, alloc: names.alloc(), capacity: None }),
            member_indices: Map::new(MapOpts {
                hasher: FixedState, alloc: names.alloc(), capacity: None,
            }),
            blocks: Map::new(MapOpts { hasher: FixedState, alloc: names.alloc(), capacity: Some(128) }),
        }
    }

    // Scope keeps the original file slice for item-position include! and
    // allocates ordinary renderings separately. Never infer a file from equal
    // contents. A shared slice with multiple paths has no unique anchor.
    pub(crate) fn index_files(&mut self, c: &CrateNames<'_>) -> Result<(), BootstrapError<'a>> {
        let arena = blaze_own::HeapArena::new();
        let mut files: Map<(usize, usize), Option<u32>, FixedState, Alloc<'_>> =
            Map::new(MapOpts { hasher: FixedState, alloc: arena.alloc(), capacity: None });
        for (i, file) in c.files.iter().enumerate() {
            let id = u32::try_from(i).map_err(|_| BootstrapError::Front(fmt_msg(
                format_args!("too many source files in {}", c.name), self.names.alloc(),
            )))?;
            let key = (file.text.as_ptr().addr(), file.text.len());
            if files.insert(key, Some(id)).is_some() {
                files.insert(key, None);
            }
        }
        for (&call, expansion) in c.expansions.iter() {
            if let Some(made) = expansion.made {
                if let Some(&id) = files.get(&(made.text.as_ptr().addr(), made.text.len())) {
                    self.included.insert(call, id);
                }
            }
        }
        Ok(())
    }

    pub(crate) fn source_at(&self, at: At) -> Option<At> {
        match at {
            At::File(_) => Some(at),
            At::Expansion(call) => match self.included.get(&call) {
                Some(&file) => Some(At::File(file?)),
                None => Some(at),
            },
        }
    }

    pub(crate) fn index_member(&mut self, krate: usize, owner: ItemKey, members: &[Member<'a>], i: usize, member: &Member<'a>) {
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
        let c = *self.names.crates().get(krate)?;
        let mut offset = 0u32;
        for _ in 0..=self.blocks.len() {
            let mut place = self.names.place(owner)?;
            if place.krate != krate {
                return None;
            }
            let mut key = owner;
            if !core::ptr::eq(self.names.item_text(owner)?.text, text) {
                let members = self.names.members(owner)?;
                let member = match members {
                    [only] if core::ptr::eq(only.text, text) => only,
                    [..] => members.get(*self.member_indices.get(&member_site(members, text))?)?,
                };
                key = member.key;
                place.item = member.item;
                if let Some(call) = member.written_by {
                    place.at = At::Expansion(call);
                }
            }
            let call = match self.source_at(place.at)? {
                At::File(file) => {
                    if crate::index(offset) >= text.len() { return None; }
                    let source = c.files.get(crate::index(file))?;
                    let item = source.outline.items().get(place.item.at())?;
                    let start = item.range.start.checked_add(offset)?;
                    if start >= item.range.end { return None; }
                    return Some((Loc { file, offset: start }, false));
                }
                At::Expansion(call) => call,
            };
            let Some(parent) = self.blocks.get(&call) else {
                // Statement includes can be rewritten into a synthetic shell.
                // A held body's verified physical range survives that rewrite.
                if let Ok(i) = c.bodies.binary_search_by_key(&key, |body| body.src.key) {
                    let held = c.bodies.get(i)?;
                    if held.writer.map_or(false, |writer| writer.call == call) && held.src.included_dir.is_some() {
                        let loc = held.src.loc;
                        let source = c.files.get(crate::index(loc.file))?;
                        let start = crate::index(loc.offset);
                        let end = start.checked_add(text.len())?;
                        if source.path == held.src.written && source.text.get(start..end) == Some(text) {
                            if crate::index(offset) >= text.len() { return None; }
                            return Some((Loc { file: loc.file, offset: loc.offset.checked_add(offset)? }, false));
                        }
                    }
                }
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

/// Two representations of the same textual cut. Scope's cells/write.rs
/// records a mark for each outer block using the same textual_cuts query
/// that supplies HeldBody::cut in a separate body solve.
pub(crate) enum OwnerScope<'d, 'p: 'd> {
    Held(BodyScoped<'d, 'p>),
    Head(Scoped<'d, 'p>),
}

impl<'d, 'p: 'd> MacroNames<'d> for OwnerScope<'d, 'p> {
    fn resolve<'a>(
        &self, path: &str, at: PathAt, kind: blaze_expand::ProcKind, alloc: Alloc<'a>,
    ) -> Result<Resolved<'d, 'a>, NoMacro<'a>> where 'd: 'a {
        match self {
            Self::Held(body) => body.resolve(path, at, kind, alloc),
            Self::Head(head) => head.resolve(path, at, kind, alloc),
        }
    }

    fn local_site(&self) -> Option<blaze_expand::DefSite> {
        match self {
            Self::Held(body) => body.local_site(),
            Self::Head(head) => head.local_site(),
        }
    }
}

pub(crate) fn held_scope<'d, 'p: 'd>(
    scope: &Scoped<'d, 'p>,
    owner: Option<ItemKey>,
) -> Result<Option<OwnerScope<'d, 'p>>, blaze_scope::names::PathError> {
    use blaze_scope::names::{PathError, Unheld, Why};
    let Some(key) = owner else { return Ok(None) };
    let missing = PathError {
        module: scope.module, at: 0, why: Why::NotRead { module: key, layer: Unheld::Step },
    };
    let krate = scope.names.crate_of(key).ok_or(missing)?;
    let c = scope.names.krate(krate);
    let scoped = Scoped { names: scope.names, module: scope.module, prepared: scope.prepared };
    if let Ok(i) = c.bodies.binary_search_by_key(&key, |body| body.src.key) {
        let body = c.bodies.get(i).ok_or(missing)?;
        if body.src.module != scope.module {
            // An inner block has its own bindings. Never lose a missing cut
            // by switching to an unrelated or unmarked module.
            if body.cut.is_none() || !c.chains.get(&scope.module)
                .map_or(false, |chain| chain.contains(&body.src.module))
            {
                return Err(missing);
            }
            return Ok(None);
        }
        return scoped.for_body(key).map(|held| Some(OwnerScope::Held(held)));
    }
    // Bootstrap keeps block modules for local items and impls. Braced calls
    // already enter their block via BodyScopes. Unbraced calls (including
    // signature macros) must likewise enter the owner's synthetic head.
    // The lexical walk refuses an anonymous child without its parent mark.
    let module = blaze_scope::blocks::head_call_module(c.key, key);
    let Some(head) = c.made.get(&module) else {
        // Module mode records owner marks even without HeldBody rows.
        // Preserve the synthetic head's own bindings when one exists.
        use blaze_scope::names::World;
        if scope.names.scope(scope.module).and_then(|s| s.mark(key)).is_some() {
            return scoped.for_body(key).map(|held| Some(OwnerScope::Held(held)));
        }
        return Ok(None);
    };
    if !head.origin.is_block() {
        return Err(missing);
    }
    if head.info.parent != Some(scope.module) {
        return Ok(None);
    }
    Ok(Some(OwnerScope::Head(Scoped { names: scope.names, module, prepared: scope.prepared })))
}

/// Pair each path segment with its actual module, including named modules
/// whose spellings happen to coincide with the block renderer's.
pub(crate) fn named_module_parts(
    names: &CrateNames<'_>,
    module: ItemKey,
    mut emit: impl FnMut(&str),
) -> Option<()> {
    let mut parts = names.path_of(module)?.split("::");
    for key in names.chains.get(&module)?.iter().rev() {
        let part = parts.next()?;
        if !names.made.get(key).map_or(false, |made| made.origin.is_block()) {
            emit(part);
        }
    }
    if parts.next().is_some() { return None; }
    Some(())
}

/// Body macros share item expansion's source tree and cfg, and apply captured
/// OUT_DIR and rustc-env overrides on top of the base item environment.
pub(crate) struct BodyHost<'s, 'a> {
    sources: &'s dyn SourceTexts<'a>,
    extra_envs: &'s ExtraCrateEnvs<'a>,
    krate: usize,
    world: &'a Names<'a>,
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
            world: names,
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
        self.names.files.get(crate::index(loc.file)).copied()
    }

    fn written_module_path(&self) -> Option<&str> {
        if self.names.tree.by_key.get(&self.module).is_some() {
            return self.names.path_of(self.module);
        }
        let shown = self.module_path.get_or_init(|| {
            let mut out = Text::new_in(self.alloc);
            named_module_parts(self.names, self.module, |part| {
                if !out.as_str().is_empty() { out.push_str("::"); }
                out.push_str(part);
            })?;
            Some(out)
        });
        shown.as_ref().map(Text::as_str)
    }

    fn resolve_place(&self, what: PlaceOf, call: Option<u32>) -> Result<Place<'_>, HostError> {
        let place = match what {
            PlaceOf::File => {
                let shown = self.shown.get_or_init(|| {
                    let facts = self.sources.crate_env(self.krate)?.facts();
                    let mut path = Text::new_in(self.alloc);
                    if facts.seen.write_shown(facts.package?, self.file()?.shown, &mut path).is_err() {
                        return None;
                    }
                    Some(path)
                });
                shown.as_ref().map(|s| Place::Text(s.as_str()))
            }
            PlaceOf::ModulePath => self.written_module_path().map(Place::Text),
            PlaceOf::Line | PlaceOf::Column => self.location.and_then(|(loc, fixed)| {
                let at = if fixed { loc.offset } else { loc.offset.checked_add(call?)? };
                what.counted(self.file()?.text, crate::index(at)).map(Place::Number)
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
    fn blaze_edition(&self) -> Option<blaze_expand::BlazeEdition> {
        self.names.implicit.std.blaze_edition()
    }

    fn allows_library_macros(&self, krate: CrateItemKey) -> bool {
        self.world.allows_library_macros(krate)
    }

    fn env(&self, name: &str) -> Result<Option<&str>, HostError> {
        let env = self.sources.crate_env(self.krate).ok_or(refused(HostAsk::Env))?;
        if let Some(value) = self.extra_envs.lookup(self.krate, name) {
            return Ok(Some(value));
        }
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

// The build arena lives through linking. Keep the resolver's temporary macro
// and solver allocations out of it, including calls nested inside a solve.
struct ScratchSerial;

impl Par for ScratchSerial {
    fn map<T, F: Fn(usize) -> T>(&self, n: usize, f: F, out: &mut AVec<'_, T>) {
        Serial.map(n, f, out);
    }

    fn call_scratch(&self, work: &mut dyn FnMut(Arena<'_>)) -> Scratch {
        let scratch = HeapArena::new();
        work(scratch.arena());
        Scratch::Reset
    }

    fn solve_scratch(&self, work: &mut dyn FnMut(Alloc<'_>)) -> Scratch {
        let scratch = HeapArena::new();
        work(scratch.alloc());
        Scratch::Reset
    }
}

/// Runs deterministic single-threaded offline name resolution over `crates` and `sources`.
pub fn resolve_workspace<'a, S: SourceTexts<'a>>(
    crates: &'a UnitCrates<'a>,
    sources: &S,
    par: &P,
    bump: Bump<'a>,
) -> Result<Names<'a>, BootstrapError<'a>> {
    let alloc = bump.alloc();
    let inputs = crates.checked_inputs().map_err(|refused| {
        BootstrapError::Units(fmt_msg(format_args!("{}", refused.why), alloc))
    })?;
    resolve_crates(&inputs, crates.sysroot, sources, &ScratchSerial, bump).map_err(|err| {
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

    let overflow = || BootstrapError::Scope(fmt_msg(format_args!("scope summary count overflow"), alloc));
    for (k, (c, input)) in names.crates().iter().zip(crates.crates.iter()).enumerate() {
        modules = modules.checked_add(names.modules(k).count()).ok_or_else(overflow)?;
        items = items.checked_add(names.items(k).count()).ok_or_else(overflow)?;

        // The leading toolchain count excludes the proc-macro target's own sysroot.
        if matches!(input.origin, Origin::Toolchain { .. }) {
            toolchain_crates += 1;
            continue;
        }
        if c.implicit.proc_macro {
            continue;
        }
        // Apply the reporting limit in module order, independent of hash layout.
        let mut failing = Buffer::new_in(alloc);
        for (&key, done) in c.done.iter() {
            let scope = done.scope.as_ref();
            if !scope.errors.is_empty() {
                failing.push((key, scope));
            }
        }
        failing.as_mut_slice().sort_unstable_by_key(|entry| entry.0);
        for &(_, scope) in failing.iter() {
            for error in scope.errors.iter() {
                err_count = err_count.checked_add(1).ok_or_else(overflow)?;
                if err_count <= MAX_REPORTED {
                    format_scope_error(&mut report, c, scope.module, error).map_err(|_| {
                        BootstrapError::Scope(fmt_msg(format_args!("cannot format scope error in {}", c.name), alloc))
                    })?;
                }
            }
        }
    }

    if err_count > 0 {
        if err_count > MAX_REPORTED {
            writeln!(report, "  ... and {} more scope error(s)", err_count - MAX_REPORTED)
                .map_err(|_| BootstrapError::Scope(fmt_msg(format_args!("cannot format scope error count"), alloc)))?;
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
    error: &ScopeError<&str, blaze_surface::Path<&str>>,
) -> core::fmt::Result {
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
            .and_then(|locs| locs.get(crate::index(site.index)).copied()),
        Some(Site::Call(call)) => c.tables.calls.get(&call).map(|src| src.loc),
        None => None,
    };
    write!(out, "  {}: ", c.name)?;
    match loc.and_then(|l| c.line_of(l)) {
        Some((file, line)) => write!(out, "{}:{line}", file.shown)?,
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
            use blaze_surface::RefusedWhy;
            match why {
                RefusedWhy::BuildScriptOutputs => {
                    return writeln!(out, ": item macro expansion cannot read OUT_DIR in bootstrap. Captured build-script variables are available only during body expansion.");
                }
                RefusedWhy::UnknownEnv | RefusedWhy::Expansion => {}
            }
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
