//! The per-crate entry of name resolution: one crate resolved against its dependencies'
//! `CrateScope` records, and its own record written (bottom.md section 6, "Per-crate entry").
//!
//! A dependent reads of a dependency exactly what [`crate::resolve`]'s `Built` serves: its key,
//! root module, edition and proc-macro key; each module's finished scope and chain; each enum's
//! variants; each macro's source. The exports record also carries public trait and impl
//! declarations, plus `reaches`: every other crate whose items its scopes name, near or far,
//! so a dependent asks for all it may walk into in one `Need`.
//!
//! The record's bytes are crate::scope_record's: a fixed header of section offsets, sorted
//! fixed-width rows, one strings section and the blob of each module's blaze-surface
//! `ModuleScope` record. A dependent checks each record once ([`Verified::check`]) and reads it
//! in place ([`DepRecord`]): nothing is decoded, copied or allocated per dependency, so a
//! `core` handed to six hundred crates costs its pages once. [`read_record`], the decode into
//! hash maps this entry read before, is kept as the control form the in-place reads are tested
//! equal against ([`Form::Heap`], rule 78).

use core::time::Duration;

use crate::sync_shim::{Lock, LockGuard, Signal};
use blaze_format::FormatError;
use blaze_hash::{HashMap, HashSet};
use blaze_hash::cap::Map;
use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_ids::producer::{Expander, ProducerId};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, Bump, Heap4};
use blaze_surface::{BindingState, BuildError, Def, DefKind, Edition, GlobEdge, Namespace, RecordBytes, ScopeBuilder, Unresolved, Visibility};

use crate::asked::{Asked, Question, ReadListError, Stale};
use crate::graph::{CrateGraph, CrateId, GraphCrate, GraphDep, Sysroot};
use crate::guarded::{Guarded, GuardedVec, guard};
use crate::prepares::Prepares;
use crate::resolve::{Built, CrateInput, CrateNames, NamesError, ResolveOpts, SourceTexts, resolve_one_with};
use crate::scope_record::{DepRecord, Encoded, Module, Parts, Reaches, ScopeOf, VariantsOf, Verified};
use crate::task::{MacroBody, MacroSrc, Par, Variant};

/// A dependency as the resolution reads it: finished in this process, read from its record in
/// place (the default) or decoded (the control form), or solved on demand, group by group (E13,
/// cells/lazy_deps.rs): a read of a module it has not solved yet is noted there and voids the
/// reader's solve, which is asked again once it is.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Dep<'a> {
    Whole(&'a CrateNames<'a>),
    /// A record decoded into hash maps ([`read_record`]): the control form ([`Form::Heap`]).
    Record(&'a DepScope<'a>),
    /// A record read in place ([`DepRecord`]): the form every entry reads ([`Form::InPlace`]).
    InPlace(&'a DepRecord<'a>),
    Lazy(&'a crate::cells::LazyDep<'a>),
}

impl<'a> Dep<'a> {
    pub(crate) fn key(self) -> CrateItemKey {
        match self {
            Dep::Whole(c) => c.key,
            Dep::Record(d) => d.key,
            Dep::InPlace(r) => r.key(),
            Dep::Lazy(l) => l.key,
        }
    }

    pub(crate) fn root(self) -> ItemKey {
        match self {
            Dep::Whole(c) => c.root,
            Dep::Record(d) => d.root,
            Dep::InPlace(r) => r.root(),
            Dep::Lazy(l) => l.root,
        }
    }

    pub(crate) fn name(self) -> &'a str {
        match self {
            Dep::Whole(c) => c.name,
            Dep::Record(d) => d.name,
            Dep::InPlace(r) => r.name(),
            Dep::Lazy(l) => l.name,
        }
    }

    pub(crate) fn edition(self) -> Edition {
        match self {
            Dep::Whole(c) => c.edition,
            Dep::Record(d) => d.edition,
            Dep::InPlace(r) => r.edition(),
            Dep::Lazy(l) => l.edition,
        }
    }

    pub(crate) fn proc_key(self) -> Option<CrateItemKey> {
        match self {
            Dep::Whole(c) => c.proc_key,
            Dep::Record(d) => d.proc_key,
            Dep::InPlace(r) => r.proc_key(),
            Dep::Lazy(l) => l.proc_key,
        }
    }

    pub(crate) fn scope(self, module: ItemKey) -> Option<ScopeOf<'a, &'a str>> {
        match self {
            Dep::Whole(c) => c.done.get(&module).map(|r| ScopeOf::Built(&r.scope.0)),
            Dep::Record(d) => d.scopes.get(&module).map(|s| ScopeOf::Built(&s.0)),
            Dep::InPlace(r) => r.scope(module).map(ScopeOf::Exports),
            Dep::Lazy(l) => l.scope(module).map(ScopeOf::Built),
        }
    }

    pub(crate) fn chain(self, module: ItemKey) -> Option<&'a [ItemKey]> {
        match self {
            Dep::Whole(c) => c.chains.get(&module).map(|c| c.as_slice()),
            Dep::Record(d) => d.chains.get(&module).map(|c| c.as_slice()),
            Dep::InPlace(r) => r.chain(module),
            Dep::Lazy(l) => l.chain(module),
        }
    }

    pub(crate) fn enum_of(self, key: ItemKey) -> Option<VariantsOf<'a>> {
        match self {
            Dep::Whole(c) => c.tables.enums.get(&key).map(|v| VariantsOf::Slice(v.as_slice())),
            Dep::Record(d) => d.enums.get(&key).map(|v| VariantsOf::Slice(v.as_slice())),
            Dep::InPlace(r) => r.variants(key).map(VariantsOf::Rows),
            Dep::Lazy(l) => l.enum_of(key).map(VariantsOf::Slice),
        }
    }

    pub(crate) fn macro_of(self, key: ItemKey) -> Option<MacroSrc<'a>> {
        match self {
            Dep::Whole(c) => c.tables.macros.get(&key).copied(),
            Dep::Record(d) => d.macros.get(&key).copied(),
            Dep::InPlace(r) => r.macro_of(key),
            Dep::Lazy(l) => l.macro_of(key),
        }
    }

    pub(crate) fn macro_effect(self, key: ItemKey) -> Option<blaze_zir::nested::MacroEffect> {
        match self {
            Dep::InPlace(r) => r.macro_effect(key),
            Dep::Record(d) => d.macro_effects.get(&key).copied(),
            Dep::Whole(_) | Dep::Lazy(_) => None,
        }
    }

    pub(crate) fn reaches(self) -> Reaches<'a> {
        match self {
            Dep::Whole(_) | Dep::Lazy(_) => Reaches::Keys(&[]),
            Dep::Record(d) => Reaches::Keys(&d.reaches),
            Dep::InPlace(r) => r.reaches(),
        }
    }
}

/// How a handed exports record is read: one seam, both forms tested equal (rule 78,
/// tests/scope_record.rs).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Form {
    /// Checked once ([`Verified::check`]) and read in place: no allocation and no copy per
    /// table, module or name. Every entry's form.
    InPlace,
    /// Decoded into hash maps of working forms ([`read_record`]): the form before 2026-11-21,
    /// kept as the control.
    Heap,
}

/// The record `bytes` (16-aligned, living as long as `alloc`'s values) as a dependency read in
/// `form`.
pub(crate) fn hand<'a>(form: Form, bytes: &'a [u8], alloc: Bump<'a>) -> Result<Dep<'a>, RecordRead> {
    Ok(match form {
        Form::InPlace => Dep::InPlace(alloc.alloc_val(DepRecord::open(Verified::check(bytes)?))),
        Form::Heap => Dep::Record(alloc.alloc_val(read_record(bytes, alloc.alloc())?)),
    })
}

/// Each of `deps` as [`hand`] reads it, in order.
fn handed<'a>(form: Form, deps: &[&'a [u8]], alloc: Bump<'a>) -> Result<GuardedVec<'a, Dep<'a>>, CrateScopeError<'a>> {
    let mut out = GuardedVec::with_capacity_in(deps.len(), alloc.alloc());
    for (at, bytes) in deps.iter().enumerate() {
        out.push(hand(form, bytes, alloc).map_err(|error| CrateScopeError::Record { at, error })?);
    }
    Ok(out)
}

/// A `CrateScope` record's working form, its names borrowed from the record's bytes: the
/// control form ([`Form::Heap`]).
#[derive(Debug)]
pub struct DepScope<'a> {
    pub name: &'a str,
    pub key: CrateItemKey,
    pub root: ItemKey,
    pub edition: Edition,
    pub proc_key: Option<CrateItemKey>,
    /// Every other crate its scopes name an item of, near or far, sorted.
    pub reaches: GuardedVec<'a, CrateItemKey>,
    pub scopes: HashMap<ItemKey, Guarded<'a, ScopeBuilder<&'a str>>, Alloc<'a>>,
    pub chains: HashMap<ItemKey, GuardedVec<'a, ItemKey>, Alloc<'a>>,
    pub enums: HashMap<ItemKey, GuardedVec<'a, Variant<&'a str>>, Alloc<'a>>,
    pub macros: HashMap<ItemKey, MacroSrc<'a>, Alloc<'a>>,
    pub macro_effects: HashMap<ItemKey, blaze_zir::nested::MacroEffect, Alloc<'a>>,
    /// An error crate's record ([`error_record`]): the crate failed (its build script, its own
    /// names), and every name read in it is unknown.
    pub errored: bool,
}

/// Why a `CrateScope` record was not read ([`Verified::check`]). Each names the table and the
/// byte offset that broke it (rule 19).
#[derive(Debug)]
pub enum RecordRead {
    /// Its bytes do not start on a 16-byte boundary: map or copy them to one.
    Unaligned,
    /// Not `BZCS` and this version (an old home's record: its crate is solved again).
    NotThisRecord,
    /// A byte that is no edition, flag, call shape, proc-macro kind or body tag, or a pad or an
    /// unused field that is not zero.
    BadByte { at: usize, what: &'static str },
    /// A section, a row or a range named at `at` runs past the end of what holds it.
    Past { table: &'static str, at: usize },
    /// The rows of `table` (by its count at `at`) do not end where `next` begins: the count or
    /// the next section's offset is not the writer's.
    Layout { table: &'static str, next: &'static str, at: usize },
    /// A row's run in `table` (named at `at`) does not start where the run before it ends.
    Misplaced { table: &'static str, at: usize },
    /// A row of `table` at `at` is not keyed above the row before it, which its search relies on.
    OutOfOrder { table: &'static str, at: usize },
    /// A text range of `table` named at `at` is not UTF-8.
    Utf8 { table: &'static str, at: usize },
    /// A module's `ModuleScope` record.
    Scope { module: ItemKey, error: FormatError },
    /// A module row's scope is the scope of another module.
    NotItsScope { module: ItemKey, found: ItemKey },
    /// An exports record's scope holds a textual scope or a mark, which only an inner record
    /// may (a dependent reads a module's names, never its `macro_rules!` order).
    NotExports { module: ItemKey },
}

/// Why [`resolve_crate`] gave no record.
#[derive(Debug)]
pub enum CrateScopeError<'a> {
    /// The records of these crates are needed (sorted): a dependency's scopes name their items.
    /// Supply them in `deps` too and call again from the top.
    Need(GuardedVec<'a, CrateItemKey>),
    /// `deps[at]` is not a readable record.
    Record { at: usize, error: RecordRead },
    /// The crate's input names a dependency index past `deps`.
    NoSuchDep { krate: &'a str, name: &'a str, index: usize },
    Names(NamesError<'a>),
    /// [`resolve_by_records`]: a `Need` of `krate` named `need`, which it does not wait on
    /// (no dependency of it, nor a sysroot crate before it) and which is not done: the record
    /// it reaches is outside its dependencies' closure.
    NeedNotWaitedOn { krate: &'a str, need: &'a str },
    /// [`resolve_by_records`]: a free worker waited `waited` and no crate became ready;
    /// `krate` is the first not done in the graph's order.
    Stalled { krate: &'a str, waited: Duration },
    /// Writing its record.
    Write { krate: &'a str, error: BuildError },
    /// [`resolve_by_records`]: the exports record `krate` just wrote did not read back.
    OwnRecord { krate: &'a str, error: RecordRead },
    /// [`resolve_kept`]: the read list kept with `krate`'s solve did not read.
    ReadList { krate: &'a str, error: ReadListError },
}

/// One crate's names: what the resolution made (findings, unresolved imports and macro paths
/// in its scopes' errors) and its two `CrateScope` records ([`Records`]).
#[derive(Debug)]
pub struct CrateScope<'a> {
    pub names: &'a CrateNames<'a>,
    /// The exports record: what a dependent reads, and the only bytes its key covers.
    pub record: RecordBytes<'a>,
    /// The inner record: the rest, the crate's own.
    pub inner: RecordBytes<'a>,
    /// Each question the solve asked of another crate's records ([`crate::asked`]).
    pub(crate) asked: GuardedVec<'a, Question<'a>>,
}

impl CrateScope<'_> {
    /// Summarizes every question this solve asked of dependency records into per-`(crate_prefix,
    /// module)` [`crate::asked::DepModuleRead`] entries with 128-bit Bloom masks.
    pub fn dep_module_reads<'b>(&self, alloc: Alloc<'b>) -> GuardedVec<'b, crate::asked::DepModuleRead> {
        crate::asked::summarize_dep_reads(&self.asked, alloc)
    }

    /// Summarizes every question this solve asked of dependency records into exact per-symbol,
    /// per-module, per-macro, and crate-facts [`crate::asked::DepExportRead`] entries.
    pub fn dep_export_reads<'b>(&self, alloc: Alloc<'b>) -> GuardedVec<'b, crate::asked::DepExportRead> {
        crate::asked::summarize_export_reads(&self.asked, alloc)
    }

    /// Returns the sorted, deduplicated list of foreign crate prefixes (`[u8; 8]`) semantically
    /// referenced during this crate's name resolution and macro expansion (union of resolved
    /// `extern crate` / `use` / glob / `#[macro_use]` / macro calls in [`CrateNames`] and every
    /// dependency question asked in `self.asked`, excluding this crate's own prefix).
    pub fn used_dep_prefixes<'b>(&self, alloc: Alloc<'b>) -> GuardedVec<'b, [u8; 8]> {
        let own = self.names.key.prefix();
        let mut out: GuardedVec<'b, [u8; 8]> = GuardedVec::with_capacity_in(self.names.used_dep_prefixes.len() + 8, alloc);
        for &p in self.names.used_dep_prefixes.iter() {
            if p != own && p != [0u8; 8] {
                out.push(p);
            }
        }
        crate::asked::collect_semantic_dep_prefixes(&self.asked, own, &mut out);
        out.sort_unstable();
        out.dedup();
        out
    }
}

/// The crates `deps`' records reach that none of `deps` is, sorted and without repeats: what
/// [`resolve_crate`] would answer [`CrateScopeError::Need`] for, read from the records' heads
/// in place before any record is checked, so a caller asks for them all before its first call
/// (reach lists are closed, near or far, so one round asks for every one).
pub fn unmet_reaches<'a>(deps: &[&[u8]], alloc: Alloc<'a>) -> Result<GuardedVec<'a, CrateItemKey>, CrateScopeError<'a>> {
    let mut heads = GuardedVec::with_capacity_in(deps.len(), alloc);
    let mut held = GuardedVec::with_capacity_in(deps.len(), alloc);
    for (at, bytes) in deps.iter().enumerate() {
        let (krate, keys) = crate::scope_record::peek_reaches(bytes).map_err(|error| CrateScopeError::Record { at, error })?;
        heads.push(keys);
        held.push(krate);
    }
    let slots = crate::resolve::crate_slots(held.len(), |i| held[i], alloc).map_err(CrateScopeError::Names)?;
    let mut need = GuardedVec::new_in(alloc);
    for keys in heads.iter() {
        for key in keys.iter() {
            let key = CrateItemKey(ContentId(*key));
            if !has_crate(&slots, key, |i| held[i])? {
                need.push(key);
            }
        }
    }
    need.sort_unstable();
    need.dedup();
    Ok(need)
}

/// A reach names a full crate key. A slot routed by prefix must agree with it.
fn has_crate<'a>(
    slots: &HashMap<[u8; 8], usize, Alloc<'a>>,
    second: CrateItemKey,
    key: impl Fn(usize) -> CrateItemKey,
) -> Result<bool, CrateScopeError<'a>> {
    let Some(&at) = slots.get(&second.prefix()) else { return Ok(false) };
    let first = key(at);
    if first != second {
        return Err(CrateScopeError::Names(NamesError::CratePrefix { first, second }));
    }
    Ok(true)
}

/// A `CrateScope` exports record (its bytes 16-aligned and living as long as `alloc`'s values)
/// checked and DECODED into hash maps of working forms in `alloc`: the control form
/// ([`Form::Heap`]) the in-place reads are tested equal against. Every entry reads in place.
pub fn read_record<'a>(bytes: &'a [u8], alloc: Alloc<'a>) -> Result<DepScope<'a>, RecordRead> {
    let record = DepRecord::open(Verified::check(bytes)?);
    let mut reaches = GuardedVec::with_capacity_in(record.reaches().len(), alloc);
    reaches.extend(record.reaches().iter());
    let mut scopes = HashMap::new_in(alloc);
    let mut chains = HashMap::new_in(alloc);
    for module in record.modules() {
        if let Some(scope) = record.scope(module) {
            let builder = with alloc = alloc { guard(ScopeBuilder::from(&scope.view()), alloc) };
            scopes.insert(module, builder);
        }
        if let Some(chain) = record.chain(module) {
            chains.insert(module, GuardedVec::from_slice_in(chain, alloc));
        }
    }
    let mut enums = HashMap::new_in(alloc);
    for owner in record.enums() {
        if let Some(variants) = record.variants(owner) {
            enums.insert(owner, GuardedVec::from_iter_in(variants.iter(), alloc));
        }
    }
    let mut macros = HashMap::new_in(alloc);
    let mut macro_effects = HashMap::new_in(alloc);
    for def in record.macros() {
        if let Some(m) = record.macro_of(def) {
            macros.insert(def, m);
        }
        if let Some(effect) = record.macro_effect(def) {
            macro_effects.insert(def, effect);
        }
    }
    Ok(DepScope {
        name: record.name(),
        key: record.key(),
        root: record.root(),
        edition: record.edition(),
        proc_key: record.proc_key(),
        reaches,
        scopes,
        chains,
        enums,
        macros,
        macro_effects,
        errored: record.errored(),
    })
}

/// The exports record of a crate that failed this command, so no record of its names exists
/// (its build script failed, or its own names could not be resolved): its key, its root (an
/// empty scope), no reaches, enums or macros, and the errored flag. A dependent is solved
/// against it as against any record: a path into the crate finds nothing there, and its
/// reporter, seeing the flag ([`is_error_record`]), counts it without a finding, so only the
/// failure itself is reported, once, at its cause (rule 19). Plan row A8: an error stops only
/// what reads it. The bytes are a function of `key`, `name` and `edition` alone (rule 25).
pub fn error_record<'b>(key: CrateItemKey, name: &str, edition: Edition, alloc: Alloc<'b>) -> Result<RecordBytes<'b>, BuildError> {
    let root = crate::task::root_key(key);
    let scope = guard(ScopeBuilder::<&str>::new(root), alloc).0.write(alloc)?;
    let modules = [Module { key: root, scope: &scope, chain: None }];
    crate::scope_record::write(
        &Parts { key, root, edition, proc_key: None, errored: true, name, reaches: &[], modules: &modules, enums: &[], macros: &[], macro_effects: None },
        alloc,
    )
}

/// Whether `bytes`, a `CrateScope` record of this version, is an [`error_record`]: one byte of
/// its head read in place, nothing checked. A record of another magic or version is none.
pub fn is_error_record(bytes: &[u8]) -> bool {
    crate::scope_record::is_errored(bytes)
}

/// The crate an [`error_record`] is of, its key and its own name, read in place: what a
/// dependent's reporter names a path behind it by ([`crate::waits_on`]). `None` for a record
/// that is no error record, or one too short to hold its head.
pub fn error_record_crate(bytes: &[u8]) -> Option<(CrateItemKey, &str)> {
    if !is_error_record(bytes) {
        return None;
    }
    crate::scope_record::peek_name(bytes)
}

/// A reporter's reading of a failed import, asked only once a lookup failed, never on the
/// success path. A dependent reads only a crate's exports record, which leaves out each name
/// it cannot see, so a path to another crate's private item fails there as `NotFound`. The
/// Reference, "Visibility and privacy": "If an item is private, it may be accessed by the
/// current module and its descendants"; from anywhere else it is a privacy error. So when
/// `module`, in the crate whose INNER record is `inner`, binds `name` (in any namespace: a
/// `use` imports all three), the failure is `Private`; otherwise `why` stands.
pub fn why_reported<'a>(why: Unresolved, inner: &[u8], module: ItemKey, name: &str, alloc: Alloc<'a>) -> Result<Unresolved, RecordRead> {
    if why != Unresolved::NotFound {
        return Ok(why);
    }
    // Only on a failure's report: the inner record checked whole, one module row found, its
    // bindings scanned in place (no decode).
    let aligned = crate::resolve::AlignedBuf::copy_from(inner, alloc);
    let bound = crate::scope_record::inner_binds(aligned.as_slice(), module, name)?;
    Ok(if bound { Unresolved::Private } else { why })
}

/// What another crate can read of a crate's names: the part every dependent's key covers.
/// The rule (Reference, "Visibility and privacy"; "Macros By Example", "Hygiene"):
/// - a `pub` name, always;
/// - a `pub(crate)` or `pub(in path)` name (a private one is `pub(in self)`) only where a 2.0
///   `macro` of the crate is defined in a module that sees it: such a macro's body resolves its
///   paths at its definition site, with that module's privacy, when a dependent expands it. A
///   `macro_rules!` body (even `#[macro_export]`, through `$crate`) resolves paths with the
///   CALLER's privacy (mixed-site hygiene), so it reaches only `pub` names;
/// - a name no other crate sees that may shadow a name a visible glob of its module brings: a
///   module's own binding shadows its globs whatever its visibility, so without it a dependent
///   would read the glob's name where it must meet a private one;
/// - only the modules a dependent can walk into: the root, every 2.0 macro's definition site
///   and its ancestors, and each module a kept binding or glob of a walked module names.
///
/// The rest (private names, errors, textual `macro_rules!` scopes, unreachable modules) is the
/// crate's own: its inner record, which no dependent reads or keys on.
struct Outside<'b> {
    /// Visible definition sites and their ancestors. Only these lift privacy.
    def_site: HashSet<ItemKey, Alloc<'b>>,
    /// Modules with restricted rows, indexed by the site that can unlock them.
    waiting: HashMap<ItemKey, GuardedVec<'b, ItemKey>, Alloc<'b>>,
}

impl<'b> Outside<'b> {
    fn sees(&mut self, module: ItemKey, root: ItemKey, vis: Visibility) -> bool {
        let site = match vis {
            Visibility::Public => return true,
            Visibility::Crate(_) => root,
            Visibility::Restricted(m) => m,
        };
        if self.def_site.contains(&site) {
            return true;
        }
        let alloc = *self.waiting.allocator();
        let pending = self.waiting.entry(site).or_insert_with(|| GuardedVec::new_in(alloc));
        if pending.last() != Some(&module) {
            pending.push(module);
        }
        false
    }
}

/// Only local enums are cached. A dependency lookup can itself record a lazy read.
type VariantNames<'a, 'b> = HashMap<(ItemKey, Namespace), HashSet<&'a str, Alloc<'b>>, Alloc<'b>>;

/// Keep a blocker only where a visible glob can supply that name. An ambiguous
/// or incomplete walk must still be blocked by the module's own binding.
fn may_shadow<'a>(
    names: &CrateNames<'a>,
    built: &Built<'_, 'a>,
    globs: &[GlobEdge],
    variants: &mut VariantNames<'a, '_>,
    scratch: &mut blaze_surface::ThroughScratch<'_>,
    ns: Namespace,
    name: &'a str,
) -> bool {
    let own = names.key.prefix();
    globs.iter().any(|g| {
        let key = g.source.key;
        if key.0.0[..8] == own {
            if let Some(r) = names.done.get(&key) {
                if let Some(binding) = r.scope.0.get(ns, name) {
                    return binding.vis == Visibility::Public || g.vis != Visibility::Public;
                }
                if r.scope.0.globs.is_empty() {
                    return false;
                }
                return match crate::attr_values::glob_binding(names, built, g.source, ns, name, *variants.allocator(), scratch) {
                    Ok(binding) => binding.map_or(false, |b| b.vis == Visibility::Public || g.vis != Visibility::Public),
                    Err(_) => true,
                };
            }
            let Some(rows) = names.tables.enums.get(&key) else { return true };
            // A record variant has no constructor in the value namespace.
            if ns == Namespace::Macros {
                return false;
            }
            if rows.len() < 16 {
                return rows.iter().any(|v| v.name == name && (ns == Namespace::Types || !v.record));
            }
            let alloc = *variants.allocator();
            let index = variants.entry((key, ns)).or_insert_with(|| {
                let mut index = HashSet::with_capacity_in(rows.len(), alloc);
                for row in rows.iter() {
                    if ns == Namespace::Types || !row.record {
                        index.insert(row.name);
                    }
                }
                index
            });
            return index.contains(&name);
        }
        // A direct hit can become a glob miss while the conservative shadow
        // answer stays true. Track the precise answer, including negative walks.
        if built.of(key).is_none() {
            built.ask(|| Question::shadow(key, ns, name, true));
            return true;
        }
        let lookup = built.lookup_tracked_in(key, ns, name, scratch);
        built.ask(|| lookup.question(key, ns, name));
        match lookup.binding() {
            Ok(found) => found.map_or(false, |b| b.vis == Visibility::Public),
            Err(_) => true,
        }
    })
}

/// [`may_shadow`] of one glob source in another crate: it binds the name, or has globs of its
/// own; a source of no crate held may.
pub(crate) fn dep_may_shadow(built: &Built<'_, '_>, key: ItemKey, ns: Namespace, name: &str) -> bool {
    let Some(dep) = built.of(key) else { return true };
    if let Some(s) = dep.scope(key) {
        return !s.globs().is_empty() || s.get(ns, name).is_some();
    }
    dep.enum_of(key).map_or(true, |v| v.find(name).map_or(false, |hit| ns == Namespace::Types || (ns == Namespace::Values && !hit.record)))
}

/// A glob source must be readable for lookup, but its own public bindings can
/// be shadowed or ambiguous at every public path into it. Walk named modules
/// separately, resolving each candidate at the actual point of re-export.
fn public_targets<'a, 'b>(
    names: &CrateNames<'a>,
    built: &Built<'_, 'a>,
    scratch: &mut blaze_surface::ThroughScratch<'_>,
) -> (HashSet<ItemKey, Alloc<'b>>, GuardedVec<'b, ItemKey>) using alloc: Alloc<'b> {
    let mut public = HashSet::new_in(alloc);
    let mut traits = GuardedVec::new_in(alloc);
    let mut modules = guard(Vec::new(), alloc);
    let mut sources = guard(Vec::new(), alloc);
    // A module enters the outer worklist once. Stamp each source with that
    // module instead of clearing the largest glob walk's entire table per leaf.
    let mut seen = HashMap::new_in(alloc);
    public.insert(names.root);
    modules.0.push(names.root);
    while let Some(module) = modules.0.pop() {
        sources.0.push(module);
        while let Some(source) = sources.0.pop() {
            if seen.insert(source, module) == Some(module) {
                continue;
            }
            let Some(done) = names.done.get(&source) else { continue };
            for edge in done.scope.0.globs.iter() {
                if edge.vis == Visibility::Public && edge.source.kind == DefKind::Module {
                    sources.0.push(edge.source.key);
                }
            }
            for t in done.scope.0.traits.iter() {
                if t.vis == Visibility::Public && t.def.kind == DefKind::Trait
                    && t.def.key.crate_prefix() == names.key.prefix() && public.insert(t.def.key)
                {
                    traits.push(t.def.key);
                }
            }
            for entry in done.scope.0.bindings.iter() {
                let binding = entry.binding;
                let def = binding.def;
                if binding.vis != Visibility::Public
                    || binding.state != BindingState::Determined || def.key.crate_prefix() != names.key.prefix()
                    || public.contains(&def.key)
                {
                    continue;
                }
                if source != module {
                    let found = crate::attr_values::glob_binding(names, built, Def::module(module), entry.ns, entry.name, alloc, scratch);
                    if !matches!(found, Ok(Some(b)) if b.vis == Visibility::Public && b.def == def) {
                        continue;
                    }
                }
                public.insert(def.key);
                match def.kind {
                    DefKind::Module => modules.0.push(def.key),
                    DefKind::Trait => traits.push(def.key),
                    DefKind::Macro(_) | DefKind::Enum | DefKind::Other => {}
                }
            }
        }
    }
    (public, traits)
}

/// A crate's two `CrateScope` records: `exports`, what its dependents read and key on (the rule
/// of [`Outside`]), and `inner`, the rest, read only by the crate itself. Both have one format;
/// a module whose scope is split has a scope in each, to be read as their union.
#[derive(Debug)]
pub struct Records<'b> {
    pub exports: RecordBytes<'b>,
    pub inner: RecordBytes<'b>,
}

/// The two records of `names`, the crates of `built` answering for the items of other crates
/// its scopes name. `leak_private` is the planted bug of the privacy test: every binding is
/// written `pub`. When `write_inner` is `false`, `inner` is returned empty without serializing
/// unwalked modules or private module halves (used by the driver, which discards `inner` and
/// persists Section 2 `names_record` directly); `exports` is byte-identical either way.
fn write_records_opt<'a: 'b, 'b, P: Par>(
    names: &CrateNames<'a>,
    built: &Built<'_, 'a>,
    leak_private: bool,
    par: &P,
    opts: &ResolveOpts<'a>,
    alloc: Alloc<'b>,
) -> Result<Records<'b>, BuildError> {
    with alloc = alloc {
        write_records_in(names, built, leak_private, par, opts)
    }
}

fn write_records_in<'a: 'b, 'b, P: Par>(
    names: &CrateNames<'a>,
    built: &Built<'_, 'a>,
    leak_private: bool,
    par: &P,
    opts: &ResolveOpts<'a>,
) -> Result<Records<'b>, BuildError> using alloc: Alloc<'b> {
    let write_inner = opts.write_inner;
    let own = names.key.prefix();
    let mut outside = Outside { def_site: HashSet::new_in(alloc), waiting: HashMap::new_in(alloc) };
    let mut sites = guard(Vec::new(), alloc);
    let mut variants = HashMap::new_in(alloc);
    let mut scratch = blaze_surface::ThroughScratch::new_in(alloc);
    let mut split = guard(Map::new(), alloc);
    let mut named = HashSet::new_in(alloc);
    let (public, traits) = public_targets(names, built, &mut scratch);
    let mut targets = guard(Vec::new(), alloc);
    let mut work = guard(Vec::new(), alloc);
    work.0.push(names.root);
    loop {
        let Some(m) = work.0.pop() else {
            if sites.0.is_empty() {
                break;
            }
            // Only a reachable Macro 2.0 definition can extend privacy. Close over
            // its ancestors, including any further macros visible at that site.
            for &site in sites.0.iter() {
                if outside.def_site.insert(site) {
                    work.0.push(site);
                    if let Some(pending) = outside.waiting.remove(&site) {
                        for &module in pending.iter() {
                            if split.0.remove(&module).is_some() {
                                work.0.push(module);
                            }
                        }
                    }
                }
            }
            sites.0.clear();
            continue;
        };
        if split.0.contains_key(&m) {
            continue;
        }
        let Some(done) = names.done.get(&m) else { continue };
        let src = &done.scope.0;
        let mut public_scope = guard(ScopeBuilder::new(m), alloc);
        let exports = &mut public_scope.0;
        let mut inner = write_inner.then(|| guard(ScopeBuilder::new(m), alloc));
        targets.0.clear();
        // Filter once, in source order. Shadow checks must ask exactly the same prefix of
        // visible dependencies for each private binding, including every negative answer.
        for &g in src.globs.iter() {
            if outside.sees(m, names.root, g.vis) {
                targets.0.push(g.source);
                exports.globs.push(g);
            } else if let Some(inner) = inner.as_mut() {
                inner.0.globs.push(g);
            }
        }
        for &entry in src.bindings.iter() {
            let mut entry = entry;
            if leak_private {
                entry.binding.vis = Visibility::Public;
            }
            if outside.sees(m, names.root, entry.binding.vis) {
                targets.0.push(entry.binding.def);
                exports.bindings.push(entry);
            } else if may_shadow(names, built, &exports.globs, &mut variants, &mut scratch, entry.ns, entry.name) {
                exports.bindings.push(entry);
            } else if let Some(inner) = inner.as_mut() {
                inner.0.bindings.push(entry);
            }
        }
        for &t in src.traits.iter() {
            if outside.sees(m, names.root, t.vis) {
                targets.0.push(t.def);
                exports.traits.push(t);
            } else if let Some(inner) = inner.as_mut() {
                inner.0.traits.push(t);
            }
        }
        // A private import inserted earlier in this file must not renumber
        // anonymous trait exports. Dependents consume their definitions only.
        exports.traits.sort_unstable_by_key(|t| (t.def, t.vis));
        for (index, t) in exports.traits.iter_mut().enumerate() {
            t.site.expansion = None;
            t.site.index = u32::try_from(index).map_err(|_| BuildError::TooLarge { table: "exported traits" })?;
        }
        exports.macro_exports.extend_from_slice(&src.macro_exports);
        if let Some(inner) = inner.as_mut() {
            let inner = &mut inner.0;
            inner.textual.extend_from_slice(&src.textual);
            inner.marks.extend_from_slice(&src.marks);
            inner.errors.reserve(src.errors.len());
            for err in src.errors.iter() {
                inner.errors.push(clone_scope_error_in(err));
            }
        }
        // A private shadow stops lookup. It does not make its target module,
        // enum variants, macro body or impls reachable.
        for def in targets.0.iter() {
            let key = def.key;
            if key.crate_prefix() != own {
                continue;
            }
            if matches!(def.kind, DefKind::Macro(_)) && !public.contains(&key) && outside.def_site.is_empty() {
                continue;
            }
            if named.insert(key) && matches!(def.kind, DefKind::Macro(_)) {
                if let Some(mac) = names.tables.macros.get(&key) {
                    if matches!(mac.body, MacroBody::Macro2 { .. }) && !outside.def_site.contains(&mac.module) {
                        sites.0.push(mac.module);
                        if let Some(chain) = names.chains.get(&mac.module) {
                            sites.0.extend_from_slice(chain);
                        }
                    }
                }
            }
            if def.kind == DefKind::Module && !split.0.contains_key(&key) {
                work.0.push(key);
            }
        }
        split.0.insert(m, (public_scope, inner));
    }
    let mut exported = PartTables::new(alloc);
    let mut private = PartTables::new(alloc);
    let declarations = crate::public_api::project(names, built, &public, &traits, |key| exported.reach.add(key, own, built))?;
    let mut modules = if write_inner {
        GuardedVec::from_iter_in(names.done.keys().copied(), alloc)
    } else {
        GuardedVec::from_iter_in(split.0.keys().copied(), alloc)
    };
    modules.sort_unstable();
    let mut inputs = guard(Vec::with_capacity(modules.len()), alloc);
    for &m in modules.iter() {
        if let Some((exports, inner)) = split.0.get(&m) {
            exported.reach.add_scope(&exports.0, own, built);
            if let Some(scope) = inner {
                private.reach.add_scope(&scope.0, own, built);
            }
            inputs.0.push((m, Some(&exports.0), inner.as_ref().map(|scope| &scope.0)));
        } else {
            // Only the full walk includes unvisited modules, wholly in the inner record.
            let scope = &names.done.get(&m).ok_or(BuildError::Unknown { table: "inner modules", key: m.0 })?.scope.0;
            private.reach.add_scope(scope, own, built);
            inputs.0.push((m, None, Some(scope)));
        }
    }
    for (&key, &mac) in names.tables.macros.iter() {
        let part = if named.contains(&key) || mac.export {
            &mut exported
        } else if write_inner {
            &mut private
        } else {
            continue;
        };
        part.macros.push((key, mac));
        if let Some(dc) = mac.dollar_crate {
            part.reach.add(ItemKey(dc.0), own, built);
        }
    }
    for (&key, rows) in names.tables.enums.iter() {
        if named.contains(&key) {
            exported.enums.push((key, rows.as_slice()));
        } else if write_inner {
            private.enums.push((key, rows.as_slice()));
        }
    }
    let encoded = crate::scope_record::encode_modules(&inputs.0, par, opts, alloc)?;
    let write = |tables: &PartTables<'_, '_>, rows: Option<&[u8]>| {
        // A deep private call chain can cache a conservative effect at the
        // recursion limit. Never let that cache influence the exports record.
        let mut keys = GuardedVec::from_iter_in(tables.macros.iter().map(|&(key, _)| key), alloc);
        let effects = crate::macro_effect::effects_for(names, Some(built), &mut keys, alloc);
        let scopes = encoded.iter().map(|(outer, inner)| if rows.is_some() { outer.as_ref() } else { inner.as_ref() });
        write_part(names, &modules, scopes, tables, &effects, rows)
    };
    let exports = write(&exported, Some(&declarations))?;
    let inner = if write_inner { write(&private, None)? } else { RecordBytes::new_in(alloc) };
    Ok(Records { exports, inner })
}

/// Direct dependencies expanded once per half. A transitive key alone must not prevent
/// expansion if that crate is also named directly. The writer sorts and deduplicates the union.
struct ReachList<'b> {
    expanded: HashSet<CrateItemKey, Alloc<'b>>,
    keys: GuardedVec<'b, CrateItemKey>,
}

impl<'b> ReachList<'b> {
    fn new(alloc: Alloc<'b>) -> Self {
        Self { expanded: HashSet::new_in(alloc), keys: GuardedVec::new_in(alloc) }
    }

    fn add(&mut self, key: ItemKey, own: [u8; 8], built: &Built<'_, '_>) {
        if key.0.0[..8] == own {
            return;
        }
        let Some(dep) = built.of(key) else { return };
        if self.expanded.insert(dep.key()) {
            self.keys.push(dep.key());
            self.keys.extend(dep.reaches().iter());
        }
    }

    fn add_scope(&mut self, scope: &ScopeBuilder<&str>, own: [u8; 8], built: &Built<'_, '_>) {
        for entry in scope.bindings.iter() {
            self.add(entry.binding.def.key, own, built);
        }
        for glob in scope.globs.iter() {
            self.add(glob.source.key, own, built);
        }
        for t in scope.traits.iter() {
            self.add(t.def.key, own, built);
        }
    }
}

fn clone_path_in<N: Copy>(p: &blaze_surface::Path<N>) -> blaze_surface::Path<N> using alloc: Alloc<'_> {
    blaze_surface::Path { kind: p.kind, segments: Vec::from_slice(&p.segments) }
}

fn clone_scope_error_in<N: Copy>(
    err: &blaze_surface::ScopeError<N, blaze_surface::Path<N>>,
) -> blaze_surface::ScopeError<N, blaze_surface::Path<N>> using alloc: Alloc<'_> {
    use blaze_surface::ScopeError;
    match *err {
        ScopeError::Import { site, ref path, segment, why } => ScopeError::Import { site, path: clone_path_in(path), segment, why },
        ScopeError::Macro { call, ref path, segment, why } => ScopeError::Macro { call, path: clone_path_in(path), segment, why },
        ScopeError::ExternCrate { name } => ScopeError::ExternCrate { name },
        ScopeError::RestrictedNotAncestor { ref path } => ScopeError::RestrictedNotAncestor { path: clone_path_in(path) },
        ScopeError::Duplicate { ns, name, first, second } => ScopeError::Duplicate { ns, name, first, second },
        ScopeError::WiderReexport { site, ns, name, def } => ScopeError::WiderReexport { site, ns, name, def },
        ScopeError::Ambiguous { site, ns, name, kind, first, second } => ScopeError::Ambiguous { site, ns, name, kind, first, second },
        ScopeError::Inconsistent { site, ns, name, early, last } => ScopeError::Inconsistent { site, ns, name, early, last },
        ScopeError::RecursionLimit { call } => ScopeError::RecursionLimit { call },
        ScopeError::Refused { call, name, why } => ScopeError::Refused { call, name, why },
    }
}

/// Side tables partitioned once for the two records.
struct PartTables<'a, 'b> {
    reach: ReachList<'b>,
    enums: GuardedVec<'b, (ItemKey, &'a [Variant<&'a str>])>,
    macros: GuardedVec<'b, (ItemKey, MacroSrc<'a>)>,
}

impl<'a, 'b> PartTables<'a, 'b> {
    fn new(alloc: Alloc<'b>) -> Self {
        Self { reach: ReachList::new(alloc), enums: GuardedVec::new_in(alloc), macros: GuardedVec::new_in(alloc) }
    }
}

fn write_part<'b, 's, 'e: 's>(
    names: &CrateNames<'_>,
    modules: &[ItemKey],
    scopes: impl Iterator<Item = Option<&'s Encoded<'e>>>,
    tables: &PartTables<'_, '_>,
    macro_effects: &[(ItemKey, blaze_zir::nested::MacroEffect)],
    declarations: Option<&[u8]>,
) -> Result<RecordBytes<'b>, BuildError> using alloc: Alloc<'b> {
    let mut rows = guard(Vec::with_capacity(modules.len()), alloc);
    let mut blooms = guard(Vec::with_capacity(modules.len()), alloc);
    for (m, scope) in modules.iter().zip(scopes) {
        let Some(encoded) = scope else { continue };
        blooms.0.push(encoded.bloom);
        rows.0.push(Module { key: *m, scope: &encoded.bytes, chain: names.chains.get(m).map(|c| c.as_slice()) });
    }
    let parts = Parts {
        key: names.key,
        root: names.root,
        edition: names.edition,
        proc_key: names.proc_key,
        errored: false,
        name: names.name,
        reaches: &tables.reach.keys,
        modules: &rows.0,
        enums: &tables.enums,
        macros: &tables.macros,
        macro_effects: Some(macro_effects),
    };
    crate::scope_record::write_with_blooms(&parts, &blooms.0, declarations, alloc)
}

/// One crate's names against its dependencies' `CrateScope` records, and its own record.
///
/// `input.deps` index `deps`; `sysroot` names crates of `deps` too, `CrateId(deps.len())`
/// being this crate itself (it is `core`). `deps` may hold more than the direct dependencies:
/// every record a dependency `reaches` must be in it, or the answer is [`CrateScopeError::Need`].
/// Each of `deps` is 16-aligned and lives as long as `alloc`'s values. `source` is the crate's
/// index for `sources`. A crate in a dependency cycle cannot be given: the driver breaks it
/// (a dev-dependency's test unit is its own crate, keyed apart from the library it uses).
/// `prepares` is the build's one set of prepared macro definitions (by defining item), shared
/// by every crate it resolves at once ([`Prepares`] is safe for concurrent callers).
pub fn resolve_crate<'a, S: SourceTexts<'a>, P: Par>(
    input: &CrateInput<'a>,
    deps: &[&'a [u8]],
    sysroot: Sysroot,
    sources: &S,
    source: usize,
    par: &P,
    prepares: &'a Prepares<'a>,
    alloc: Bump<'a>,
) -> Result<CrateScope<'a>, CrateScopeError<'a>> {
    resolve_crate_with(input, deps, sysroot, sources, source, par, false, prepares, alloc)
}

/// How [`resolve_by_records`] schedules: `workers` workers of its `par` each take the next
/// ready crate (one whose dependencies' `exports` records exist), the lowest `rank` first (ties
/// and `None` by the graph's order). The schedule changes when a crate is resolved, never what
/// its records hold: each crate is given the same records in the same order whatever ran
/// before it (tests/per_crate.rs, `records_equal_across_workers_and_orders`).
pub struct Ready<'r> {
    pub workers: usize,
    /// By crate index: which ready crate a free worker takes first. Missing ranks use zero.
    pub rank: Option<&'r [u32]>,
    /// The longest a free worker waits for a crate to become ready (rule 18): past it the
    /// call stops with [`CrateScopeError::Stalled`].
    pub wait: Duration,
    pub hooks: &'r (dyn ReadyHooks + Sync),
}

/// What the caller is told as crates run (a timing, a progress line): never what they hold.
pub trait ReadyHooks {
    /// `krate` was taken by `worker`.
    fn began(&self, krate: usize, worker: usize) {
        let _ = (krate, worker);
    }

    /// `krate`'s records were written (or it failed).
    fn ended(&self, krate: usize, worker: usize) {
        let _ = (krate, worker);
    }

    /// `krate`'s own resolution is done and its exports record is about to be checked (read in
    /// place: [`Verified::check`]; decoded only in the control form): what is allocated from
    /// here to [`ReadyHooks::decoded`] is the handed record (one small box in place).
    fn decoding(&self, krate: usize) {
        let _ = krate;
    }

    /// `krate`'s exports record (`bytes` long) was checked and is handed as it is: once a call.
    fn decoded(&self, krate: usize, bytes: usize) {
        let _ = (krate, bytes);
    }

    /// `krate`'s record was given to a crate being resolved (one of its dependencies, a
    /// sysroot crate before it, or one a `Need` named), once for each try.
    fn handed(&self, krate: usize) {
        let _ = krate;
    }
}

/// The domain of an exports record's digest: what a dependent's read list holds of each
/// dependency it was handed ([`Kept`]).
pub const EXPORTS_DOMAIN: &str = "blaze-scope exports record v1";

/// Earlier solves kept between calls (the driver's records; blaze-world's `names --records`):
/// asked before a crate is solved, told once it was. A crate is found, not solved, when its
/// files are read the same now (the store's own check: [`SourceTexts`] is where it sees them
/// read) and its read list holds ([`crate::asked::check`]): each crate it was handed has the
/// same exports digest, or else each question it asked of a moved one is answered the same.
pub trait Kept: Sync {
    /// `krate`'s exports record, inner record and read list (the bytes `made` was given) if its
    /// files are unchanged; the read list is checked by the caller.
    fn find(&self, krate: usize) -> Option<(&[u8], &[u8], &[u8])>;

    /// `krate`'s kept solve was not found after all: its read list did not hold, for `why`.
    fn stale(&self, krate: usize, why: &Stale<'_>) {
        let _ = (krate, why);
    }

    /// `krate` was solved: its two records and its read list record ([`crate::asked::encode`]).
    fn made(&self, krate: usize, record: &[u8], inner: &[u8], read: &[u8]);

    /// Whether `names` wants each solved crate's full-names record ([`crate::names_record`]):
    /// encoding one costs a pass over the crate's scopes, so nothing is written unasked.
    fn keeps_names(&self) -> bool {
        false
    }

    /// `krate` was solved: its full-names record ([`crate::names_record::encode`]), kept with
    /// the bytes `made` was given and found with them.
    fn names(&self, _krate: usize, _names: &[u8]) {}

    /// Whether `items` wants each solved crate's items record ([`crate::items_record`]): the
    /// second half of a crate's full names, what the type-checking front end reads in place of
    /// the crate's tables. Encoding one costs a pass over the crate's items, so nothing is
    /// written unasked.
    #[cfg(feature = "records")]
    fn keeps_items(&self) -> bool {
        false
    }

    /// `krate` was solved: its items record ([`crate::items_record::encode`]), kept with the
    /// bytes `made` was given and found with them.
    #[cfg(feature = "records")]
    fn items(&self, _krate: usize, _items: &[u8]) {}

    /// Whether each solved crate's expansions are kept ([`crate::expansions`]), and by which
    /// expander's code (decision D105: the id the program's entry hands down, never a typed-in
    /// name): when `None`, no call's key is made and nothing is collected.
    fn keeps_expansions(&self) -> Option<ProducerId<Expander>> {
        None
    }

    /// `krate`'s expansions from its last solve ([`Kept::expansions_made`]'s bytes), WHETHER OR
    /// NOT its files changed since: a crate solved again after an edit finds its unchanged
    /// calls here, each by its text's key. The bytes start at a multiple of
    /// [`blaze_expand::kept::ALIGN`]. Asked only when [`Kept::keeps_expansions`].
    fn expansions(&self, _krate: usize) -> Option<&[u8]> {
        None
    }

    /// `krate` was solved: its expansions set ([`crate::expansions::KeptExpansions::record`]),
    /// kept by the crate, replacing the last. Told only when [`Kept::keeps_expansions`].
    fn expansions_made(&self, _krate: usize, _set: &[u8]) {}

    /// The planted bug a test's store asks for ([`crate::expansions::Planted`]): none, always,
    /// outside the test that must catch it.
    fn expansions_planted(&self) -> crate::expansions::Planted {
        crate::expansions::Planted::None
    }
}

/// One crate's answer from [`resolve_kept`].
#[derive(Debug)]
pub enum Solved<'a> {
    /// Solved in this call.
    Solved(CrateScope<'a>),
    /// Found from an earlier solve ([`Kept::find`]): its two records, nothing solved.
    Found { record: &'a [u8], inner: &'a [u8] },
}

/// No hooks.
pub struct NoHooks;

impl ReadyHooks for NoHooks {}

impl Ready<'static> {
    /// One worker, the graph's order, no hooks.
    pub fn serial(wait: Duration) -> Ready<'static> {
        Ready { workers: 1, rank: None, wait, hooks: &NoHooks }
    }
}

/// Every crate of `crates` through [`resolve_crate`] on a ready queue ([`Ready`]), each given
/// only records: its direct dependencies' and the sysroot crates before it in the graph's order
/// (it waits for those), then what each `Need` names. One [`Prepares`] for the whole call: a
/// macro defined in one crate and called in fifty is prepared once. A measurement and the
/// proof's other side, not the driver: the driver keys, stores and schedules (drive.md). The answer is by crate index; `needs` counts the re-entries a `Need` made.
/// `alloc` is taken from every worker at once: it must be a heap any thread may use (as
/// `par`'s threads already require).
pub fn resolve_by_records<'a, S: SourceTexts<'a>, P: Par>(
    crates: &[CrateInput<'a>],
    sysroot: Sysroot,
    sources: &S,
    par: &P,
    ready: &Ready<'_>,
    alloc: Bump<'a>,
) -> Result<(GuardedVec<'a, CrateScope<'a>>, usize), (usize, CrateScopeError<'a>)> {
    resolve_by_records_with(crates, sysroot, sources, par, ready, false, alloc)
}

/// [`resolve_by_records`] with earlier solves: each crate is first looked up in `kept` and
/// solved only when not found; each solve is told to `kept` with its read list. A found crate's
/// records are exactly those it was solved to (the key is its read list, checked against this
/// call's records), so what dependents are handed is the same either way.
pub fn resolve_kept<'a, S: SourceTexts<'a>, P: Par>(
    crates: &[CrateInput<'a>],
    sysroot: Sysroot,
    sources: &S,
    par: &P,
    ready: &Ready<'_>,
    kept: &dyn Kept,
    alloc: Bump<'a>,
) -> Result<(GuardedVec<'a, Solved<'a>>, usize), (usize, CrateScopeError<'a>)> {
    resolve_queue(crates, sysroot, sources, par, ready, false, Some(kept), Form::InPlace, alloc)
}

/// The ready queue's state, under one lock: held to take a crate, to read records, and to
/// publish one; never across a resolution.
struct Queue<'a> {
    /// By crate index: its exports record once written, checked (or, for the control form,
    /// decoded) once for the whole call and handed to every reader as it is.
    records: GuardedVec<'a, Option<Dep<'a>>>,
    /// By crate index: its exports record's digest ([`EXPORTS_DOMAIN`]) once written.
    digests: GuardedVec<'a, Option<ContentId>>,
    out: GuardedVec<'a, Option<Solved<'a>>>,
    /// By crate index: how many of the crates it waits on are not done.
    blocked: GuardedVec<'a, u32>,
    /// (requested rank, graph position). Positions are unique, including ties.
    ready: Heap4<(u32, usize), Alloc<'a>>,
    in_flight: usize,
    left: usize,
    needs: usize,
    /// The failure earliest in the graph's order: (its position, crate, error).
    failed: Option<(usize, usize, CrateScopeError<'a>)>,
}

impl<'a> Queue<'a> {
    fn fail(&mut self, pos: usize, at: usize, error: CrateScopeError<'a>) {
        if self.failed.as_ref().map_or(true, |(p, _, _)| pos < *p) {
            self.failed = Some((pos, at, error));
        }
    }
}

fn locked<'q, 'a>(queue: &'q Lock<Queue<'a>>) -> LockGuard<'q, Queue<'a>> {
    queue.lock()
}

pub(crate) fn resolve_by_records_with<'a, S: SourceTexts<'a>, P: Par>(
    crates: &[CrateInput<'a>],
    sysroot: Sysroot,
    sources: &S,
    par: &P,
    ready: &Ready<'_>,
    leak_private: bool,
    alloc: Bump<'a>,
) -> Result<(GuardedVec<'a, CrateScope<'a>>, usize), (usize, CrateScopeError<'a>)> {
    resolve_by_records_in(crates, sysroot, sources, par, ready, leak_private, Form::InPlace, alloc)
}

/// [`resolve_by_records_with`] with each handed record read in `form`: the seam the two forms
/// are tested equal at (tests/scope_record.rs).
pub(crate) fn resolve_by_records_in<'a, S: SourceTexts<'a>, P: Par>(
    crates: &[CrateInput<'a>],
    sysroot: Sysroot,
    sources: &S,
    par: &P,
    ready: &Ready<'_>,
    leak_private: bool,
    form: Form,
    alloc: Bump<'a>,
) -> Result<(GuardedVec<'a, CrateScope<'a>>, usize), (usize, CrateScopeError<'a>)> {
    let (solved, needs) = resolve_queue(crates, sysroot, sources, par, ready, leak_private, None, form, alloc)?;
    let mut all = GuardedVec::with_capacity_in(solved.len(), alloc.alloc());
    for (at, s) in solved.into_iter().enumerate() {
        match s {
            Solved::Solved(scope) => all.push(scope),
            // No `Kept` was given, so nothing is found.
            Solved::Found { .. } => return Err((at, CrateScopeError::Names(NamesError::NotResolved { krate: crates[at].name }))),
        }
    }
    Ok((all, needs))
}

fn resolve_queue<'a, S: SourceTexts<'a>, P: Par>(
    crates: &[CrateInput<'a>],
    sysroot: Sysroot,
    sources: &S,
    par: &P,
    ready: &Ready<'_>,
    leak_private: bool,
    kept: Option<&dyn Kept>,
    form: Form,
    bump: Bump<'a>,
) -> Result<(GuardedVec<'a, Solved<'a>>, usize), (usize, CrateScopeError<'a>)> {
    let alloc = bump.alloc();
    let graph = crate::resolve::graph_of(crates, sysroot, alloc).map_err(|e| (0, CrateScopeError::Names(e)))?;
    let n = crates.len();
    let mut pos: GuardedVec<'a, usize> = GuardedVec::from_iter_in(crates.iter().map(|_| usize::MAX), alloc);
    for (p, id) in graph.order().iter().enumerate() {
        pos[id.index()] = p;
    }
    let by_key: HashMap<CrateItemKey, usize, Alloc<'a>> = {
        let mut m = HashMap::new_in(alloc);
        m.extend(crates.iter().enumerate().map(|(i, c)| (c.key, i)));
        m
    };
    // What each crate waits on: its direct dependencies and the sysroot crates before it in
    // the graph's order (the serial walk's "finished before it"); every edge runs forward in
    // that order, so the queue cannot stall on a cycle.
    let waits_on = |at: usize, out: &mut GuardedVec<'a, usize>| {
        out.clear();
        out.extend(crates[at].deps.iter().map(|&(_, d)| d));
        out.extend(sysroot.all().into_iter().flatten().map(CrateId::index).filter(|&s| s != at && pos[s] < pos[at]));
        out.sort_unstable();
        out.dedup();
    };
    let mut dependents: GuardedVec<'a, GuardedVec<'a, usize>> = GuardedVec::from_iter_in(crates.iter().map(|_| GuardedVec::new_in(alloc)), alloc);
    let mut blocked: GuardedVec<'a, u32> = GuardedVec::from_iter_in(crates.iter().map(|_| 0), alloc);
    let mut on = GuardedVec::new_in(alloc);
    for (at, count) in blocked.iter_mut().enumerate() {
        waits_on(at, &mut on);
        // Distinct graph nodes, bounded by MAX_GRAPH_CRATES (also for local IDs below).
        *count = u32::try_from(on.len()).map_err(|_| (at, CrateScopeError::Names(
            NamesError::Graph(crate::graph::GraphError::TooMany { crates: on.len() }),
        )))?;
        for &d in on.iter() {
            dependents[d].push(at);
        }
    }
    let rank_of = |at: usize| (ready.rank.and_then(|r| r.get(at)).copied().unwrap_or(0), pos[at]);
    let mut ready_now = Heap4::with_capacity_in(n, alloc);
    for (at, &count) in blocked.iter().enumerate() {
        if count == 0 {
            ready_now.push(rank_of(at));
        }
    }
    let queue = Lock::new("names.ready_queue", Queue {
        records: GuardedVec::from_iter_in(crates.iter().map(|_| None), alloc),
        digests: GuardedVec::from_iter_in(crates.iter().map(|_| None), alloc),
        out: GuardedVec::from_iter_in(crates.iter().map(|_| None), alloc),
        blocked,
        ready: ready_now,
        in_flight: 0,
        left: n,
        needs: 0,
        failed: None,
    });
    let woken = Signal::new("names.ready_queue.woken");
    let prepares = Prepares::new_in(bump);
    let worker = |w: usize| {
        loop {
            // Take the best ready crate, or wait for one.
            let at = {
                let mut q = locked(&queue);
                let idle = |q: &mut Queue<'a>| q.failed.is_none() && q.left > 0 && q.ready.is_empty() && q.in_flight > 0;
                let wait = if cfg!(feature = "parallel") { ready.wait } else { Duration::ZERO };
                let timed_out = woken.wait_while_for(&mut q, idle, wait);
                if q.failed.is_some() || q.left == 0 {
                    return;
                }
                if timed_out && q.ready.is_empty() {
                    let at = graph.order().iter().map(|id| id.index()).find(|&at| q.out[at].is_none()).unwrap_or(0);
                    Queue::fail(&mut q, 0, at, CrateScopeError::Stalled { krate: crates[at].name, waited: wait });
                    woken.notify_all();
                    return;
                }
                let Some((_, position)) = q.ready.pop() else {
                    // Nothing ready and nothing running: every crate left waits on one that
                    // failed (which ends the call) or the waits are wrong.
                    let at = graph.order().iter().map(|id| id.index()).find(|&at| q.out[at].is_none()).unwrap_or(0);
                    Queue::fail(&mut q, pos[at], at, CrateScopeError::Names(NamesError::NotResolved { krate: crates[at].name }));
                    woken.notify_all();
                    return;
                };
                q.in_flight += 1;
                graph.order()[position].index()
            };
            ready.hooks.began(at, w);
            let input = &crates[at];
            // Optional record writers have different error types. Keep each worker's
            // diagnostic in the solve frame so it survives the queue handoff.
            let write_error = |table: &str, error: &dyn core::fmt::Debug| {
                let why = blaze_own::text::format(bump, format_args!("writing {table}: {error:?}")).into_bump_str();
                CrateScopeError::Names(NamesError::OutlineWorker { krate: input.name, path: input.root, why })
            };
            // Local order: the direct dependencies, then the sysroot crates before it, then
            // each crate a `Need` names.
            let mut local: GuardedVec<'a, usize> = GuardedVec::new_in(alloc);
            let mut positions = HashMap::new_in(alloc);
            let mut place = |global: usize, local: &mut GuardedVec<'a, usize>| {
                *positions.entry(global).or_insert_with(|| {
                    local.push(global);
                    local.len() - 1
                })
            };
            let own_deps: &'a [(&'a str, usize)] = blaze_own::Arena::of(bump).put_iter(
                input.deps.iter().map(|&(name, index)| (name, place(index, &mut local))),
            );
            let mut mapped = [None; 5];
            for (slot, s) in mapped.iter_mut().zip(sysroot.all()) {
                *slot = s.filter(|s| s.index() != at && pos[s.index()] < pos[at]).map(|s| place(s.index(), &mut local));
            }
            // An earlier solve whose read list holds today: its records, copied out of the store.
            let now = |key: CrateItemKey| {
                let &g = by_key.get(&key)?;
                let q = locked(&queue);
                Some(q.digests[g].zip(q.records[g]).map(|(d, r)| (g, d, r)))
            };
            let found = match kept.and_then(|k| k.find(at).map(|f| (k, f))) {
                None => Ok(None),
                Some((k, (record, inner, read))) => {
                    let read = crate::resolve::aligned(read, bump);
                    match crate::asked::check(read, &now, alloc) {
                        Err(error) => Err(CrateScopeError::ReadList { krate: input.name, error }),
                        Ok(Some(why)) => {
                            k.stale(at, &why);
                            Ok(None)
                        }
                        Ok(None) => {
                            let (r, i) = (crate::resolve::aligned(record, bump), crate::resolve::aligned(inner, bump));
                            Ok(Some(Solved::Found { record: r, inner: i }))
                        }
                    }
                }
            };
            let mut tries = 0;
            let result = match found { Err(e) => Err(e), Ok(Some(found)) => Ok(found), Ok(None) => 'attempt: loop {
                tries += 1;
                par.stage(crate::task::Stage::Try);
                let me = local.len();
                let mut ids = [None; 5];
                let too_many = || CrateScopeError::Names(NamesError::Graph(crate::graph::GraphError::TooMany { crates: me }));
                let Ok(me_id) = u32::try_from(me) else { break Err(too_many()) };
                for (id, index) in ids.iter_mut().zip(mapped) {
                    if let Some(index) = index {
                        let Ok(local_id) = u32::try_from(index) else { break 'attempt Err(too_many()) };
                        *id = Some(CrateId(local_id));
                    }
                }
                let own = |s: Option<CrateId>| s.filter(|s| s.index() == at).map(|_| CrateId(me_id));
                let all = sysroot.all();
                let local_sysroot = Sysroot {
                    core: ids[0].or(own(all[0])),
                    alloc: ids[1].or(own(all[1])),
                    std: ids[2].or(own(all[2])),
                    proc_macro: ids[3].or(own(all[3])),
                    bstd: ids[4].or(own(all[4])),
                };
                let deps = {
                    let q = locked(&queue);
                    let mut deps = GuardedVec::with_capacity_in(local.len(), alloc);
                    let mut missing = None;
                    for g in local.iter() {
                        match q.records[*g] {
                            Some(r) => {
                                ready.hooks.handed(*g);
                                deps.push(r);
                            }
                            None => {
                                missing = Some(*g);
                                break;
                            }
                        }
                    }
                    match missing {
                        // A `Need` named a crate this one does not wait on, not done yet.
                        Some(g) => Err(CrateScopeError::NeedNotWaitedOn { krate: input.name, need: crates[g].name }),
                        None => Ok(deps),
                    }
                };
                let deps = match deps {
                    Ok(deps) => deps,
                    Err(e) => break Err(e),
                };
                let local_input = CrateInput { deps: own_deps, ..*input };
                // The crate's expansions kept between solves ([`crate::expansions`]): asked for
                // whether or not its files changed, collected anew by each try, told once the
                // solve finished.
                let keeper = kept.and_then(|k| k.keeps_expansions().map(|expander| (k, expander)));
                let kept_expansions = match keeper {
                    Some((k, expander)) => match crate::expansions::KeptExpansions::open_planted(expander, k.expansions(at), k.expansions_planted(), alloc) {
                        Ok(set) => set,
                        Err(error) => break Err(CrateScopeError::Names(NamesError::SourceUnread {
                            krate: input.name,
                            error: crate::resolve::Unread { path: "kept expansions", why: blaze_own::Arena::of(bump).put(error) },
                        })),
                    },
                    None => crate::expansions::KeptExpansions::none(alloc),
                };
                match resolve_crate_decoded(&local_input, &deps, local_sysroot, sources, at, par, leak_private, prepares, &kept_expansions, ResolveOpts::default(), bump) {
                    Ok(done) => {
                        let expansions = if keeper.is_some() {
                            par.stage(crate::task::Stage::ExpansionsRecord);
                            match kept_expansions.record(alloc) {
                                Ok(set) => Some(set),
                                Err(error) => break Err(write_error("kept expansions", &error)),
                            }
                        } else {
                            None
                        };
                        break Ok((done, expansions));
                    }
                    Err(CrateScopeError::Need(keys)) if tries <= n => {
                        locked(&queue).needs += 1;
                        let mut unknown = false;
                        for k in keys.iter() {
                            match by_key.get(k) {
                                Some(&g) => {
                                    place(g, &mut local);
                                }
                                None => unknown = true,
                            }
                        }
                        if unknown {
                            break Err(CrateScopeError::Need(keys));
                        }
                    }
                    Err(e) => break Err(e),
                }
            }
            .and_then(|(done, expansions)| {
                // Its read list: each crate whose exports record it was handed (all written),
                // and each question it asked of them.
                if let Some(k) = kept {
                    let mut handed = GuardedVec::with_capacity_in(local.len(), alloc);
                    {
                        let q = locked(&queue);
                        handed.extend(local.iter().filter_map(|&g| q.digests[g].map(|d| (crates[g].key, d))));
                    }
                    par.stage(crate::task::Stage::ReadList);
                    let read = crate::asked::encode(input.key, &handed, &done.asked, alloc);
                    if read.is_empty() {
                        return Err(CrateScopeError::Write { krate: input.name, error: BuildError::TooLarge { table: "read list" } });
                    }
                    let names = if k.keeps_names() {
                        par.stage(crate::task::Stage::NamesRecord);
                        Some(done.names.frozen().encode_names(blaze_own::Arena::of(bump))
                            .map_err(|error| write_error("names record", &error))?)
                    } else {
                        None
                    };
                    #[cfg(feature = "records")]
                    let items = if k.keeps_items() {
                        par.stage(crate::task::Stage::ItemsRecord);
                        Some(done.names.frozen().encode_items(true, &crate::items_record::SerialItemsPar, alloc)
                            .map_err(|error| write_error("items record", &error))?)
                    } else {
                        None
                    };
                    // Publish only after all requested records have encoded successfully.
                    if let Some(set) = expansions {
                        k.expansions_made(at, &set);
                    }
                    k.made(at, &done.record, &done.inner, &read);
                    if let Some(names) = names {
                        k.names(at, &names);
                    }
                    #[cfg(feature = "records")]
                    if let Some(items) = items {
                        k.items(at, &items);
                    }
                }
                Ok(Solved::Solved(done))
            }) };
            // The crate's exports record, checked once here (rule 74), outside the lock, and
            // handed to every crate that reads it in this call as it is: never once per reader.
            let result = result.and_then(|done| {
                let own: &[u8] = match &done {
                    Solved::Solved(scope) => &scope.record,
                    Solved::Found { record, .. } => record,
                };
                let digest = ContentId::of(EXPORTS_DOMAIN, own);
                par.stage(crate::task::Stage::Decode);
                ready.hooks.decoding(at);
                let bytes = crate::resolve::aligned(own, bump);
                let record = hand(form, bytes, bump).map_err(|error| CrateScopeError::OwnRecord { krate: input.name, error })?;
                ready.hooks.decoded(at, bytes.len());
                Ok((done, record, digest))
            });
            {
                let mut q = locked(&queue);
                q.in_flight -= 1;
                match result {
                    Ok((done, record, digest)) => {
                        q.records[at] = Some(record);
                        q.digests[at] = Some(digest);
                        q.out[at] = Some(done);
                        q.left -= 1;
                        for &d in dependents[at].iter() {
                            q.blocked[d] -= 1;
                            if q.blocked[d] == 0 {
                                q.ready.push(rank_of(d));
                            }
                        }
                    }
                    Err(e) => Queue::fail(&mut q, pos[at], at, e),
                }
                woken.notify_all();
            }
            par.stage(crate::task::Stage::Done);
            ready.hooks.ended(at, w);
        }
    };
    #[cfg(feature = "parallel")]
    {
        let mut ran = GuardedVec::new_in(alloc);
        par.map(ready.workers.max(1), worker, &mut ran);
    }
    #[cfg(not(feature = "parallel"))]
    worker(0);
    let mut q = queue.into_inner();
    if let Some((_, at, e)) = q.failed {
        return Err((at, e));
    }
    let mut all = GuardedVec::with_capacity_in(n, alloc);
    for (at, c) in q.out.iter_mut().enumerate() {
        all.push(c.take().ok_or((at, CrateScopeError::Names(NamesError::NotResolved { krate: crates[at].name })))?);
    }
    Ok((all, q.needs))
}

pub(crate) fn resolve_crate_with<'a, S: SourceTexts<'a>, P: Par>(
    input: &CrateInput<'a>,
    deps: &[&'a [u8]],
    sysroot: Sysroot,
    sources: &S,
    source: usize,
    par: &P,
    leak_private: bool,
    prepares: &'a Prepares<'a>,
    alloc: Bump<'a>,
) -> Result<CrateScope<'a>, CrateScopeError<'a>> {
    let read = handed(Form::InPlace, deps, alloc)?;
    resolve_crate_decoded(input, &read, sysroot, sources, source, par, leak_private, prepares, &crate::expansions::KeptExpansions::none(alloc.alloc()), ResolveOpts::default(), alloc)
}

/// [`resolve_crate`] given its dependencies' exports records already checked, each proof made
/// once where its bytes entered the process (a wave's mapped record: blaze-cli engine_names)
/// and handed to every dependent of the request: opening one is O(1) and allocates one small
/// box, nothing per table, module or name.
pub fn resolve_crate_verified<'a, S: SourceTexts<'a>, P: Par>(
    input: &CrateInput<'a>,
    deps: &[Verified<'a>],
    sysroot: Sysroot,
    sources: &S,
    source: usize,
    par: &P,
    prepares: &'a Prepares<'a>,
    alloc: Bump<'a>,
) -> Result<CrateScope<'a>, CrateScopeError<'a>> {
    resolve_crate_verified_with(input, deps, sysroot, sources, source, par, prepares, ResolveOpts::default(), alloc)
}

/// [`resolve_crate_verified`] with explicit [`ResolveOpts`] (skipping dead `inner`
/// serialization on the engine path, and enabling intra-crate parallel lowering, scope
/// writing, and wave-batched macro expansion) and a stage-shared [`Prepares`] whose arena
/// lifetime `'p` outlives this crate's frame `'a`.
pub fn resolve_crate_verified_with<'a, 'r, 'p: 'a, S: SourceTexts<'a>, P: Par>(
    input: &CrateInput<'a>,
    deps: &[Verified<'a>],
    sysroot: Sysroot,
    sources: &S,
    source: usize,
    par: &P,
    prepares: &'r Prepares<'p>,
    opts: ResolveOpts<'a>,
    alloc: Bump<'a>,
) -> Result<CrateScope<'a>, CrateScopeError<'a>> {
    let a = alloc.alloc();
    let mut handed = GuardedVec::with_capacity_in(deps.len(), a);
    for proof in deps {
        handed.push(Dep::InPlace(alloc.alloc_val(DepRecord::open(*proof))));
    }
    resolve_crate_decoded(input, &handed, sysroot, sources, source, par, false, prepares, &crate::expansions::KeptExpansions::none(a), opts, alloc)
}

/// [`resolve_crate_with`] given its dependencies' records already handed: the ready queue
/// checks each record once for the whole call and gives every reader the same one.
fn resolve_crate_decoded<'a, 'r, 'p: 'a, S: SourceTexts<'a>, P: Par>(
    input: &CrateInput<'a>,
    deps: &[Dep<'a>],
    sysroot: Sysroot,
    sources: &S,
    source: usize,
    par: &P,
    leak_private: bool,
    prepares: &'r Prepares<'p>,
    kept: &crate::expansions::KeptExpansions<'_, 'a>,
    opts: ResolveOpts<'a>,
    bump: Bump<'a>,
) -> Result<CrateScope<'a>, CrateScopeError<'a>> {
    let alloc = bump.alloc();
    let write_inner = opts.write_inner;
    let write = |names: CrateNames<'a>, built: &Built<'_, 'a>| -> Result<_, CrateScopeError<'a>> {
        par.stage(crate::task::Stage::Write);
        // Run `write_records_opt`'s ScopeBuilder splits and per-module scratch inside a resettable
        // frame, copying ONLY the final record bytes into the crate frame
        // (~110 MB saved on `core`, rule 11). When `!write_inner`, `inner` is skipped completely.
        let mut written = None;
        let mut encode = |scratch: Alloc<'_>| {
            written = Some(write_records_opt(&names, built, leak_private, par, &opts, scratch).map(|Records { exports, inner }| {
                let mut out_exports = RecordBytes::with_capacity_in(exports.len(), alloc);
                out_exports.extend_from_slice(&exports);
                let out_inner = if write_inner {
                    let mut out = RecordBytes::with_capacity_in(inner.len(), alloc);
                    out.extend_from_slice(&inner);
                    out
                } else {
                    RecordBytes::new_in(alloc)
                };
                Records { exports: out_exports, inner: out_inner }
            }));
        };
        // Workers may use call_scratch even on the dispatching thread. Keep the outer
        // frame separate because Par need not support nested calls on the same frame.
        let mode = if crate::scope_record::parallel_encoding(&opts, names.done.len()).is_some() {
            par.solve_scratch(&mut encode)
        } else {
            par.call_scratch(&mut |scratch| encode(scratch.alloc()))
        };
        let Records { exports, inner } = match (mode, written) {
            (crate::task::Scratch::Reset, Some(res)) => res,
            (crate::task::Scratch::Kept, _) | (crate::task::Scratch::Reset, None) => write_records_opt(&names, built, leak_private, par, &opts, alloc),
        }
        .map_err(|error| CrateScopeError::Write { krate: input.name, error })?;
        Ok((names, exports, inner))
    };
    let ((names, record, inner), asked) = with_names(input, deps, sysroot, sources, source, par, prepares, kept, opts, bump, write)?;
    let names: &'a CrateNames<'a> = bump.alloc_val(names);
    Ok(CrateScope { names, record, inner, asked })
}

/// E4's one-group solve of one crate (cells/edit.rs `OneGroup`): the modules `members` solved
/// from their text against the dependencies' records `deps` (as [`resolve_crate_with`] takes
/// them), every other module of the crate answered from its group's record; the answer is the
/// members' groups alone, with the module tree record the solve ended with (the one handed in,
/// or the one it made walking again: the caller hands that one to its next solve). No crate
/// record is written or decoded: the groups' records are the answer (the crate's exports are
/// its groups' business, read by cell).
pub fn resolve_members<'a, S: SourceTexts<'a>, P: Par>(
    input: &CrateInput<'a>,
    deps: &[&'a [u8]],
    sysroot: Sysroot,
    sources: &S,
    source: usize,
    par: &P,
    members: crate::cells::Members<'_>,
    bump: Bump<'a>,
) -> Result<crate::cells::Solved<'a>, CrateScopeError<'a>> {
    let alloc = bump.alloc();
    let decoded = handed(Form::InPlace, deps, bump)?;
    let prepares = Prepares::new_in(bump);
    let par = OfMembers { par, members };
    let kept = crate::expansions::KeptExpansions::none(alloc);
    let members_of = |mut names: CrateNames<'a>, _: &Built<'_, 'a>| {
        let groups = core::mem::replace(&mut names.groups, GuardedVec::new_in(alloc));
        // In `alloc`: it outlives `names`.
        let tree: &'a [u8] = names.tree_record;
        // The rest lives in `alloc`, which frees it whole (as a crate solve's names are leaked
        // there): walking every module's tables to drop them is the cost of the crate, not of
        // the members (2.7 ms of a 2,000-module crate's one-group solve, 2026-11-17).
        core::mem::forget(names);
        Ok(crate::cells::Solved { groups, tree })
    };
    let (solved, _) = with_names(input, &decoded, sysroot, sources, source, &par, prepares, &kept, ResolveOpts::default(), bump, members_of)?;
    Ok(solved)
}

/// `par` asked to solve `members` alone, their groups written ([`Par::names_members`]).
struct OfMembers<'p, P> {
    par: &'p P,
    members: crate::cells::Members<'p>,
}

impl<P: Par> Par for OfMembers<'_, P> {
    fn map<T, F: Fn(usize) -> T>(&self, n: usize, f: F, out: &mut GuardedVec<'_, T>) {
        self.par.map(n, f, out);
    }

    fn outline_files<'a>(&self, krate: &'a str, files: &[(&'a str, &'a str)], edition: blaze_surface::Edition, defaults: blaze_zir::Extensions, alloc: Alloc<'a>, out: &mut GuardedVec<'a, blaze_zir::file_items::Outline<'a>>) -> Result<(), NamesError<'a>> {
        self.par.outline_files(krate, files, edition, defaults, alloc, out)
    }

    fn stage(&self, stage: crate::task::Stage) {
        self.par.stage(stage);
    }

    fn call_scratch(&self, work: &mut dyn FnMut(blaze_own::Arena<'_>)) -> crate::task::Scratch {
        self.par.call_scratch(work)
    }

    fn solve_scratch(&self, work: &mut dyn FnMut(blaze_own::Alloc<'_>)) -> crate::task::Scratch {
        self.par.solve_scratch(work)
    }

    fn expand_part(&self, part: crate::task::ExpandPart, macro_name: &str, size: usize) {
        self.par.expand_part(part, macro_name, size);
    }

    fn expand_call(&self, def: ItemKey, input: &str) {
        self.par.expand_call(def, input);
    }

    fn names_groups(&self) -> bool {
        true
    }

    fn names_members(&self) -> Option<crate::cells::Members<'_>> {
        Some(self.members)
    }

    fn names_part(&self, part: crate::task::NamesPart) {
        self.par.names_part(part);
    }

    fn block_scopes(&self) -> crate::surface::BlockScopes {
        self.par.block_scopes()
    }

    fn track_by_place(&self) -> bool {
        self.par.track_by_place()
    }
}

/// `par` with D189's seam set to `scopes` ([`Par::block_scopes`]), for a whole-crate solve:
/// no groups, no D116 check (the differential's two solves are the crate's own, once each).
#[cfg(feature = "records")]
struct Strategy<'p, P> {
    par: &'p P,
    scopes: crate::surface::BlockScopes,
}

#[cfg(feature = "records")]
impl<P: Par> Par for Strategy<'_, P> {
    fn map<T, F: Fn(usize) -> T>(&self, n: usize, f: F, out: &mut GuardedVec<'_, T>) {
        self.par.map(n, f, out);
    }

    fn outline_files<'a>(&self, krate: &'a str, files: &[(&'a str, &'a str)], edition: blaze_surface::Edition, defaults: blaze_zir::Extensions, alloc: Alloc<'a>, out: &mut GuardedVec<'a, blaze_zir::file_items::Outline<'a>>) -> Result<(), NamesError<'a>> {
        self.par.outline_files(krate, files, edition, defaults, alloc, out)
    }

    fn stage(&self, stage: crate::task::Stage) {
        self.par.stage(stage);
    }

    fn call_scratch(&self, work: &mut dyn FnMut(blaze_own::Arena<'_>)) -> crate::task::Scratch {
        self.par.call_scratch(work)
    }

    fn solve_scratch(&self, work: &mut dyn FnMut(blaze_own::Alloc<'_>)) -> crate::task::Scratch {
        self.par.solve_scratch(work)
    }

    fn expand_part(&self, part: crate::task::ExpandPart, macro_name: &str, size: usize) {
        self.par.expand_part(part, macro_name, size);
    }

    fn expand_call(&self, def: ItemKey, input: &str) {
        self.par.expand_call(def, input);
    }

    fn names_part(&self, part: crate::task::NamesPart) {
        self.par.names_part(part);
    }

    fn tree_record_read(&self, bytes: usize) {
        self.par.tree_record_read(bytes);
    }

    fn track_by_place(&self) -> bool {
        self.par.track_by_place()
    }

    fn block_scopes(&self) -> crate::surface::BlockScopes {
        self.scopes
    }
}

/// D189 step 4's whole-crate differential (proof 3) on one crate as the command resolves it,
/// against its dependencies' records `deps` (the arguments are [`resolve_crate`]'s): the crate
/// solved twice, under `BlockScopes::Modules` and under `Bodies`, every body the `Bodies` solve
/// held then solved by [`crate::body_scope::body_scope`], and the two impl tables compared row by
/// row ([`crate::body_scope::impl_diff`]). A body `body_scope` refuses is a verdict row, never
/// skipped silently. The crate's record is not written; nothing is kept.
///
/// Both halves in the one `alloc`: [`block_scopes_modules_side`] then
/// [`block_scopes_bodies_side`]. The command runs the halves each in a frame of its own, in
/// sequence (blaze-cli names/scope.rs), so its peak is one solve, never two.
#[cfg(feature = "records")]
pub fn block_scopes_differential<'a, S: SourceTexts<'a>, P: Par>(
    input: &CrateInput<'a>,
    deps: &[&'a [u8]],
    sysroot: Sysroot,
    sources: &S,
    source: usize,
    par: &P,
    prepares: &'a Prepares<'a>,
    alloc: Bump<'a>,
) -> Result<crate::body_scope::BlockScopesVerdict<'a>, crate::body_scope::DifferentialError<'a>> {
    let modules = block_scopes_modules_side(input, deps, sysroot, sources, source, par, prepares, alloc, alloc)?;
    block_scopes_bodies_side(&modules, input, deps, sysroot, sources, source, par, prepares, alloc)
}

/// The `Modules` half of [`block_scopes_differential`]: the crate solved under
/// `BlockScopes::Modules` in `alloc`, and what the comparison reads of it (its impl rows, their
/// modules' chains, its headers) copied into `out` ([`crate::body_scope::ModulesSide`]). The
/// caller may then drop `alloc`'s frame: nothing of the result is in it. An error is in `alloc`.
#[cfg(feature = "records")]
pub fn block_scopes_modules_side<'a, 'o, S: SourceTexts<'a>, P: Par>(
    input: &CrateInput<'a>,
    deps: &[&'a [u8]],
    sysroot: Sysroot,
    sources: &S,
    source: usize,
    par: &P,
    prepares: &'a Prepares<'a>,
    bump: Bump<'a>,
    out: Bump<'o>,
) -> Result<crate::body_scope::ModulesSide<'o>, crate::body_scope::DifferentialError<'a>> {
    use crate::body_scope::{DifferentialError, ModulesSide};
    use crate::surface::BlockScopes;

    let alloc = bump.alloc();
    let decoded = handed(Form::InPlace, deps, bump).map_err(DifferentialError::Names)?;
    let kept = crate::expansions::KeptExpansions::none(alloc);
    let modules_par = Strategy { par, scopes: BlockScopes::Modules };
    let (side, _) = with_names(input, &decoded, sysroot, sources, source, &modules_par, prepares, &kept, ResolveOpts::default(), bump, |names, _| Ok(ModulesSide::of(&names, alloc, out))).map_err(DifferentialError::Names)?;
    side.map_err(|error| DifferentialError::Rows { krate: input.name, error })
}

/// The `Bodies` half of [`block_scopes_differential`]: the crate solved under
/// `BlockScopes::Bodies` in `alloc`, every held body solved as its own, and the impl table
/// compared with the `Modules` side `modules` ([`block_scopes_modules_side`], in a frame that
/// outlives this one).
#[cfg(feature = "records")]
pub fn block_scopes_bodies_side<'a, 'o: 'a, S: SourceTexts<'a>, P: Par>(
    modules: &crate::body_scope::ModulesSide<'o>,
    input: &CrateInput<'a>,
    deps: &[&'a [u8]],
    sysroot: Sysroot,
    sources: &S,
    source: usize,
    par: &P,
    prepares: &'a Prepares<'a>,
    bump: Bump<'a>,
) -> Result<crate::body_scope::BlockScopesVerdict<'a>, crate::body_scope::DifferentialError<'a>> {
    use crate::body_scope::{BodyScope, BodyScopeRefusal, DifferentialError};
    use crate::surface::BlockScopes;

    let alloc = bump.alloc();
    let decoded = handed(Form::InPlace, deps, bump).map_err(DifferentialError::Names)?;
    let kept = crate::expansions::KeptExpansions::none(alloc);
    let leak = |names: CrateNames<'a>| -> &'a CrateNames<'a> { bump.alloc_val(names) };

    let bodies_par = Strategy { par, scopes: BlockScopes::Bodies };
    let solve = |names: CrateNames<'a>, built: &Built<'_, 'a>| -> Result<_, CrateScopeError<'a>> {
        let c = leak(names);
        let body_deps = crate::resolve::BodyDeps::of_built(built, alloc);
        let mut scopes: GuardedVec<'a, BodyScope<'a>> = GuardedVec::with_capacity_in(c.bodies.len(), alloc);
        let mut refused: GuardedVec<'a, BodyScopeRefusal<'a>> = GuardedVec::new_in(alloc);
        // The block modules (as `Modules` keys them) of each refused body: its impls are
        // missing from the `Bodies` table because of the refusal (the verdict says how many).
        let mut refused_blocks: GuardedVec<'a, ItemKey> = GuardedVec::new_in(alloc);
        // The crate's tree record read once for every held body (rule 74, D189's floor).
        let tree = crate::resolve::ReadTree::of(c, bump).map_err(|error| CrateScopeError::Names(NamesError::TreeRecord { krate: input.name, error }))?;
        // Each body's work (its cells over its chain and the modules it reads, cells/mod.rs
        // `load_body`; the read list's scope bytes) in the driver's scratch, reset after it: tempo's `core` outgrew its 4 GiB
        // frame with every body's work kept (21 Nov 05:33). No macro call is open here (the
        // crate is solved), and a body's own calls run in this frame (resolve.rs
        // `solve_held_body_scratch`), so the scratch is never asked twice at once.
        let hook = |work: &mut dyn FnMut(blaze_own::Arena<'_>)| par.call_scratch(work);
        for held in c.bodies.iter() {
            match crate::body_scope::body_scope_scratch(&tree, &body_deps, input, source, *held, sources, prepares, &hook, bump) {
                Ok(scope) => scopes.push(scope),
                Err(refusal) => {
                    if u32::try_from(held.src.text.len()).is_err() {
                        return Err(CrateScopeError::Write { krate: input.name, error: BuildError::TooLarge { table: "body text" } });
                    }
                    let nested = with alloc = alloc { blaze_zir::nested::scan(held.src.text) };
                    refused_blocks.extend(crate::blocks::block_modules(c.key, held.src.key, &nested, alloc).iter().flatten().copied());
                    if !nested.head_calls.is_empty() {
                        refused_blocks.push(crate::blocks::head_call_module(c.key, held.src.key));
                    }
                    refused.push(refusal);
                }
            }
        }
        refused_blocks.sort_unstable();
        refused_blocks.dedup();
        Ok((c, scopes, refused, refused_blocks))
    };
    let ((bodies, scopes, refused, refused_blocks), _) = with_names(input, &decoded, sysroot, sources, source, &bodies_par, prepares, &kept, ResolveOpts::default(), bump, solve).map_err(DifferentialError::Names)?;

    let bodies_rows = crate::body_scope::bodies_impl_table(bodies, &scopes, alloc).map_err(|error| DifferentialError::Rows { krate: input.name, error })?;
    let diff = crate::body_scope::impl_diff(&modules.rows, &bodies_rows, alloc);
    let under_refused = |module: ItemKey| {
        refused_blocks.binary_search(&module).is_ok() || modules.chain(module).map_or(false, |chain| chain.iter().any(|m| refused_blocks.binary_search(m).is_ok()))
    };
    let only_modules_refused = diff.only_modules.iter().filter(|r| under_refused(r.module)).count();
    let mut headers = crate::body_scope::ImplHeaders::of(bodies, &scopes, alloc);
    headers.add_side(modules);
    Ok(crate::body_scope::BlockScopesVerdict {
        krate: input.name,
        held: bodies.bodies.len(),
        solved: scopes.len(),
        modules_made: scopes.iter().fold(0usize, |n, s| n.saturating_add(s.solved.made_outside)),
        refused,
        modules_rows: modules.rows.len(),
        bodies_rows: bodies_rows.len(),
        diff,
        only_modules_refused,
        headers,
    })
}

/// One crate's names (through [`resolve_one_with`]) against its dependencies' records, handed to
/// `then` with the dependencies as the solve read them; the answer is `then`'s, and every
/// question the solve asked of the dependencies.
fn with_names<'a, 'r, 'p: 'a, S: SourceTexts<'a>, P: Par, R>(
    input: &CrateInput<'a>,
    deps: &[Dep<'a>],
    sysroot: Sysroot,
    sources: &S,
    source: usize,
    par: &P,
    prepares: &'r Prepares<'p>,
    kept: &crate::expansions::KeptExpansions<'_, 'a>,
    opts: ResolveOpts<'a>,
    bump: Bump<'a>,
    then: impl FnOnce(CrateNames<'a>, &Built<'_, 'a>) -> Result<R, CrateScopeError<'a>>,
) -> Result<(R, GuardedVec<'a, Question<'a>>), CrateScopeError<'a>> {
    let alloc = bump.alloc();
    let mut slots: GuardedVec<'a, Option<Dep<'a>>> = GuardedVec::with_capacity_in(deps.len() + 1, alloc);
    let key = |i: usize| deps[i].key();
    let by_prefix = crate::resolve::crate_slots(deps.len(), key, alloc).map_err(CrateScopeError::Names)?;
    has_crate(&by_prefix, input.key, key)?;
    let mut graph_crates = GuardedVec::with_capacity_in(deps.len() + 1, alloc);
    for &d in deps {
        slots.push(Some(d));
        graph_crates.push(GraphCrate {
            name: d.name(),
            edition: d.edition(),
            implicit: input.implicit,
            features: GuardedVec::new_in(alloc),
            cfg: GuardedVec::new_in(alloc),
            deps: GuardedVec::new_in(alloc),
        });
    }
    let mut need = GuardedVec::new_in(alloc);
    for d in slots.iter().flatten() {
        for reached in d.reaches().iter() {
            if !has_crate(&by_prefix, reached, key)? {
                need.push(reached);
            }
        }
    }
    if !need.is_empty() {
        need.sort_unstable();
        need.dedup();
        return Err(CrateScopeError::Need(need));
    }
    let mut own_deps = GuardedVec::with_capacity_in(input.deps.len(), alloc);
    for &(name, index) in input.deps {
        let krate = u32::try_from(index)
            .ok()
            .filter(|_| index < deps.len())
            .ok_or(CrateScopeError::NoSuchDep { krate: input.name, name, index })?;
        own_deps.push(GraphDep { name, krate: CrateId(krate) });
    }
    graph_crates.push(GraphCrate {
        name: input.name,
        edition: input.edition,
        implicit: input.implicit,
        features: GuardedVec::from_slice_in(input.features, alloc),
        cfg: GuardedVec::from_slice_in(input.cfg, alloc),
        deps: own_deps,
    });
    slots.push(None);
    let graph = CrateGraph::new_in(graph_crates, sysroot, alloc).map_err(|e| CrateScopeError::Names(NamesError::Graph(e)))?;
    let id = CrateId(u32::try_from(deps.len()).map_err(|_| CrateScopeError::NoSuchDep { krate: input.name, name: input.name, index: deps.len() })?);
    let asked = Asked::new_in(bump);
    let built = Built { crates: &slots, by_prefix: &by_prefix, asked: Some(&asked) };
    // Each handed crate's facts decide what it reaches (`Need`) and the record's reach list.
    for d in slots.iter().flatten() {
        built.ask(|| Question::krate(*d, alloc));
    }
    let names = resolve_one_with::<S, P>(&graph, input, id, source, &built, sources, par, prepares, kept, opts, bump).map_err(CrateScopeError::Names)?;
    let answer = then(names, &built)?;
    Ok((answer, asked.take()))
}

#[cfg(test)]
mod skip_inner_tests {
    use super::*;
    use crate::task::Serial;
    use blaze_mem::{Frame, Tag};
    use blaze_own::Erased;
    use blaze_unit_graph::{Implicit, Prelude, StdIs};

    #[test]
    fn different_crates_with_the_same_item_prefix_are_refused() {
        let alloc = Alloc::global();
        let first = CrateItemKey(ContentId([1; 32]));
        let mut other = [1; 32];
        other[8] = 2;
        let second = CrateItemKey(ContentId(other));
        let a = error_record(first, "a", Edition::E2021, alloc).expect("first record");
        let b = error_record(second, "b", Edition::E2021, alloc).expect("second record");
        assert!(matches!(
            unmet_reaches(&[&a, &b], alloc),
            Err(CrateScopeError::Names(NamesError::CratePrefix { first: x, second: y })) if x == first && y == second
        ));
        assert!(unmet_reaches(&[&a, &a], alloc).expect("same crate twice").is_empty());
    }

    struct MapSources<'a>(&'a [(&'a str, &'a str)]);

    #[test]
    fn corrupt_kept_expansions_are_refused_even_with_a_short_rank_list() {
        struct Broken;
        impl Kept for Broken {
            fn find(&self, _: usize) -> Option<(&[u8], &[u8], &[u8])> {
                None
            }
            fn keeps_expansions(&self) -> Option<ProducerId<Expander>> {
                Some(blaze_ids::producer::Producers::for_tests(b"corrupt").get::<Expander>())
            }
            fn expansions(&self, _: usize) -> Option<&[u8]> {
                Some(b"cut")
            }
            fn made(&self, _: usize, _: &[u8], _: &[u8], _: &[u8]) {
                panic!("refused solve was published");
            }
        }
        let input = CrateInput {
            key: CrateItemKey(ContentId([1; 32])), name: "broken", edition: Edition::E2021,
            implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
            root: "/lib.rs", shown_from: "/", features: &[], cfg: &[], deps: &[],
            #[cfg(feature = "build-script")]
            script: None,
        };
        let ready = Ready { rank: Some(&[]), ..Ready::serial(Duration::from_secs(1)) };
        let frame = Frame::new(Tag::Nameres).expect("frame");
        let erased = Erased::new(&frame);
        let result = resolve_kept(&[input], Sysroot::default(), &MapSources(&[]), &Serial, &ready, &Broken, erased.bump());
        assert!(matches!(result, Err((0, CrateScopeError::Names(NamesError::SourceUnread { krate: "broken", .. })))));
    }

    impl<'a> SourceTexts<'a> for MapSources<'a> {
        fn read(&self, _krate: usize, path: &str) -> Option<&'a str> {
            self.0.iter().find(|(p, _)| *p == path).map(|(_, t)| *t)
        }
    }

    #[test]
    fn skipping_inner_writes_byte_identical_exports_and_empty_inner() {
        let files: &[(&str, &str)] = &[
            (
                "/pkg/src/lib.rs",
                "#![no_core]\npub mod pub_m;\nmod priv_m;\npub use pub_m::PubType;\npub fn top() { let _ = priv_m::secret(); }\n#[macro_export] macro_rules! exported { () => { pub struct FromMac; }; }\n",
            ),
            (
                "/pkg/src/pub_m.rs",
                "pub struct PubType;\nstruct HiddenInPub;\npub enum PubEnum { A, B }\n",
            ),
            (
                "/pkg/src/priv_m.rs",
                "pub(crate) fn secret() -> u32 { { struct InBlock; 1 } }\nstruct PrivateOnly;\n",
            ),
        ];
        let sources = MapSources(files);
        let input = CrateInput {
            key: CrateItemKey(ContentId::of("blaze-scope skip_inner test", b"demo")),
            name: "demo",
            edition: Edition::E2021,
            implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
            root: "/pkg/src/lib.rs",
            shown_from: "/pkg",
            features: &[],
            cfg: &[],
            deps: &[],
            #[cfg(feature = "build-script")]
            script: None,
        };
        let frame_full = Frame::new(Tag::Nameres).expect("full frame");
        let erased_full = Erased::new(&frame_full);
        let bump_full = erased_full.bump();
        let prepares_full = Prepares::new_in(bump_full);
        let full = resolve_crate_verified_with(
            &input,
            &[],
            Sysroot::default(),
            &sources,
            0,
            &Serial,
            prepares_full,
            ResolveOpts { write_inner: true, ..ResolveOpts::default() },
            bump_full,
        )
        .expect("resolve with inner");

        let frame_skip = Frame::new(Tag::Nameres).expect("skip frame");
        let erased_skip = Erased::new(&frame_skip);
        let bump_skip = erased_skip.bump();
        let prepares_skip = Prepares::new_in(bump_skip);
        let skipped = resolve_crate_verified_with(
            &input,
            &[],
            Sysroot::default(),
            &sources,
            0,
            &Serial,
            prepares_skip,
            ResolveOpts { write_inner: false, ..ResolveOpts::default() },
            bump_skip,
        )
        .expect("resolve without inner");

        assert!(!full.inner.is_empty(), "write_inner = true must populate inner");
        assert!(skipped.inner.is_empty(), "write_inner = false must skip inner");
        assert_eq!(&*skipped.record, &*full.record, "exports record must be byte-identical");
        assert!(skipped.names.tree_record.is_empty(), "dead tree_record must be skipped on default path");
    }

    #[test]
    fn used_dep_prefixes_tracks_semantic_refs_and_excludes_unused_deps() {
        let frame = Frame::new(Tag::Nameres).expect("frame");
        let erased = Erased::new(&frame);
        let bump = erased.bump();

        let make_dep = |name: &'static str, src: &'static str| {
            let files: [(&'static str, &'static str); 1] = [("/dep/src/lib.rs", src)];
            let sources = MapSources(&files);
            let input = CrateInput {
                key: CrateItemKey(ContentId::of("blaze-scope used_dep_prefixes dep", name.as_bytes())),
                name,
                edition: Edition::E2021,
                implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
                root: "/dep/src/lib.rs",
                shown_from: "/dep",
                features: &[],
                cfg: &[],
                deps: &[],
                #[cfg(feature = "build-script")]
                script: None,
            };
            let prepares = Prepares::new_in(bump);
            let scope = resolve_crate_verified_with(
                &input,
                &[],
                Sysroot::default(),
                &sources,
                0,
                &Serial,
                prepares,
                ResolveOpts::default(),
                bump,
            )
            .expect("resolve dep");
            (input.key, crate::resolve::aligned(&scope.record, bump))
        };

        // `bstd` simulates a crate whose package name (`blaze-std`) differs from its `[lib] name` (`bstd`).
        let (bstd_key, bstd_rec) = make_dep("bstd", "#![no_core]\npub fn magic() {}\n");
        let (ext_key, ext_rec) = make_dep("used_ext", "#![no_core]\npub fn init() {}\n");
        let (mac_key, mac_rec) = make_dep("used_mac", "#![no_core]\n#[macro_export] macro_rules! emit { () => { pub struct Emitted; }; }\n");
        let (ghost_key, ghost_rec) = make_dep("ghost", "#![no_core]\npub fn unused() {}\n");

        let app_files: [(&'static str, &'static str); 1] = [(
            "/app/src/lib.rs",
            "#![no_core]\nuse bstd::magic;\nextern crate used_ext as _;\nused_mac::emit!();\n// ghost::comment_only\npub const S: &str = \"ghost::string_only\";\n#[cfg(false)]\nuse ghost::unused;\nmod ghost { pub struct LocalShadow; }\npub use ghost::LocalShadow;\n",
        )];
        let app_sources = MapSources(&app_files);
        let deps = [
            Verified::check(bstd_rec).expect("verify bstd"),
            Verified::check(ext_rec).expect("verify ext"),
            Verified::check(mac_rec).expect("verify mac"),
            Verified::check(ghost_rec).expect("verify ghost"),
        ];
        let app_deps = [
            ("bstd", 0),
            ("used_ext", 1),
            ("used_mac", 2),
            ("ghost", 3),
        ];
        let app_input = CrateInput {
            key: CrateItemKey(ContentId::of("blaze-scope used_dep_prefixes app", b"app")),
            name: "app",
            edition: Edition::E2021,
            implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
            root: "/app/src/lib.rs",
            shown_from: "/app",
            features: &[],
            cfg: &[],
            deps: &app_deps,
            #[cfg(feature = "build-script")]
            script: None,
        };
        let prepares = Prepares::new_in(bump);
        let app_scope = resolve_crate_verified_with(
            &app_input,
            &deps,
            Sysroot::default(),
            &app_sources,
            0,
            &Serial,
            prepares,
            ResolveOpts::default(),
            bump,
        )
        .expect("resolve app");

        let used = app_scope.used_dep_prefixes(bump.alloc());
        assert!(used.contains(&bstd_key.prefix()), "bstd (`use bstd::magic`) must be marked used");
        assert!(used.contains(&ext_key.prefix()), "used_ext (`extern crate used_ext as _`) must be marked used");
        assert!(used.contains(&mac_key.prefix()), "used_mac (`used_mac::emit!()`) must be marked used");
        assert!(!used.contains(&ghost_key.prefix()), "ghost (comment/string/cfg(false)/shadowed local) must NOT be marked used");
        assert!(!used.contains(&app_input.key.prefix()), "own crate prefix must never be returned");
    }
}
