//! Body proc-macro calls of a checkout, found through the parsed ZIR item directory
//! and `ZirView::lower_item_body_expanding`, and run
//! through the proc-macro hook (`hook::ProcMacros` behind `ByName::with_names` over `Lists`): found,
//! expanded, failed by cause, per macro; then the same pass again, answered from the records.
//! Item-position calls, attributes and derives are not expanded by this body API; their
//! expansion census and generated-item bodies are unavailable. Each file uses its package edition.
//!
//! `tempo_pipeline <checkout> <module store> <unit list> <out>`: the unit list is
//! blaze-unit-graph's listing (its `proc-macro u.. name version [features] ..` lines name every
//! macro crate of the graph, built or not); records and compiled modules go under `<out>`. The
//! checkout is read, never built or written.
//!
//! A call's path is resolved by a stand-in until blaze-scope's `Names::macro_path` resolves
//! macro paths: first its first segment is read through the file's `use` items (`uses.rs`:
//! under `use tokio::select;`, `select!` is `tokio::select!`), then among the macro crates the
//! lock reaches from the file's package (for `a::m`, from its dependency `a`), the exports of
//! that name and kind, the nearest in the lock's dependency graph winning; two at the same
//! distance are ambiguous and counted, never guessed. A call read through a `use` that names no
//! proc macro there is counted apart and never matched by name to another crate's. A
//! single-segment attribute the language defines (`test`, `inline`, ..) is the language's.

#![feature(allocator_api)]
#![forbid(unsafe_code)]

mod common;
#[path = "tempo_pipeline/uses.rs"]
mod uses;
#[cfg(test)]
#[path = "tempo_pipeline/resolve_tests.rs"]
mod resolve_tests;

use std::{
    borrow::Cow,
    collections::{BTreeMap, HashMap, VecDeque},
    fs,
    io::{self, Write},
    path::{Path, PathBuf},
    sync::{
        Arc, Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    time::Instant,
};

use blaze_expand::{
    DefAt, DefSite, Export, ExpandCx, HostAsk, HostError, HostWhy, IncludeAs, Included, LocalInner, MacroDefinition, MacroKind, Place, PlaceOf,
    ProcCall, ProcDiagnostic, ProcKind, ProcLevel, Produced, TokenStream,
};
use blaze_id::CrateItemKey;
use blaze_manifest::lock::{Checksum, Lock, LockSource};
use blaze_zir::{Bodies as ParseBodies, DropWith, ItemKind, ZirView, outline_auto_extensions};
use blaze_zir::body::{
    BodyCall, BodyOut, Cfg, CfgAnswer, ConstIdx, Expand, Expansion, ExprId, TypeId,
    ZirBodyView as View,
    by_name::{ByName, Lists, MacroNames, NoMacro, PathAt, Resolved},
};
use blaze_typeck::{ItemKey, PNode, PTy, PortableTys};
use blaze_typeck::zir::{Refused, Types, no_const_arg, to_typeck};
use blaze_own::Alloc;
use blaze_proc_macro::{
    hook::{Finding, ProcCx, ProcMacros, Reached, crate_key},
    host::{Limits, Runtime},
    module::{Source, package_files_digest_in},
    sandbox::Package,
};
use blaze_surface::Edition;

use common::{RunError, expansion_records, modules, package_dir, package_of, sources};
use uses::{Bound, Uses};

/// A git macro crate's folder at the locked commit, from the identity the bootstrap
/// builder wrote beside its module (`git <commit> <path>`).
fn git_of(store: &Path, name: &str, version: &str, locked: &str) -> io::Result<String> {
    let mut folder: Option<String> = None;
    for dir in fs::read_dir(store.join("proc-macro/modules"))? {
        let identity = fs::read_to_string(dir?.path().join("identity"))?;
        let field = |key: &str| identity.lines().find_map(|line| line.strip_prefix(key).and_then(|it| it.strip_prefix(' ')));
        if field("name") == Some(name) && field("version") == Some(version) {
            if let Some(git) = field("git") {
                let (commit, path) = git.split_once(' ')
                    .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "expected git <commit> <path>"))?;
                if commit == locked {
                    if path.trim().is_empty() || folder.as_deref().is_some_and(|old| old != path) {
                        return Err(io::Error::new(io::ErrorKind::InvalidData, "empty or conflicting git package paths"));
                    }
                    folder = Some(path.to_owned());
                }
            }
        }
    }
    folder.ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, "no matching git identity"))
}

/// Attributes the language defines: a single-segment one is never a proc macro here.
const BUILTIN_ATTRS: &[&str] = &[
    "test", "bench", "inline", "allow", "warn", "deny", "forbid", "expect", "cfg", "cfg_attr", "doc", "must_use", "deprecated", "repr",
    "non_exhaustive", "path", "macro_export", "macro_use", "automatically_derived", "cold", "track_caller", "no_mangle", "export_name",
    "link", "link_name", "ignore", "should_panic", "derive", "global_allocator", "target_feature", "unsafe", "used", "naked", "diagnostic",
    "recursion_limit", "no_std", "no_implicit_prelude", "crate_type", "feature", "coverage", "instruction_set", "debugger_visualizer",
    "collapse_debuginfo", "may_dangle", "rustfmt", "clippy", "proc_macro", "proc_macro_derive", "proc_macro_attribute", "derive_const",
];

/// One package of the lock, its dependencies by index.
struct Locked {
    name: String,
    version: String,
    path: bool,
    checksum: Option<String>,
    deps: Vec<usize>,
}

/// Each package's distance from `from` in the lock's dependency graph (`u32::MAX`: not reached).
fn distances(lock: &[Locked], from: usize) -> Vec<u32> {
    let mut dist = vec![u32::MAX; lock.len()];
    dist[from] = 0;
    let mut queue = VecDeque::from([from]);
    while let Some(at) = queue.pop_front() {
        for dep in &lock[at].deps {
            if dist[*dep] == u32::MAX {
                dist[*dep] = dist[at] + 1;
                queue.push_back(*dep);
            }
        }
    }
    dist
}

/// One macro a registered crate exports.
struct Macro {
    package: usize,
    krate: CrateItemKey,
    kind: ProcKind,
    name: String,
    helpers: Vec<String>,
}

/// The resolver's shared half: the lock, every exported macro, distances, and what it could not
/// resolve.
struct Names {
    lock: Vec<Locked>,
    macros: Vec<Macro>,
    dist: Mutex<HashMap<usize, Arc<Vec<u32>>>>,
    unresolved: Mutex<BTreeMap<String, u64>>,
    ambiguous: Mutex<BTreeMap<String, u64>>,
    /// Calls read through a `use` of their file that name no proc macro there, by the path as
    /// written, as read, and why.
    through_use: Mutex<BTreeMap<String, u64>>,
}

impl Names {
    fn dist(&self, from: usize) -> Arc<Vec<u32>> {
        let mut held = self.dist.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        Arc::clone(held.entry(from).or_insert_with(|| Arc::new(distances(&self.lock, from))))
    }
}

/// The resolver for one file: [`Names`] from the file's package, through the file's `use`s.
struct Resolve<'n> {
    names: &'n Names,
    member: usize,
    uses: &'n Uses,
}

impl<'d> MacroNames<'d> for Resolve<'_> {
    fn resolve<'a>(
        &self,
        path: &str,
        _: PathAt,
        kind: ProcKind,
        alloc: Alloc<'a>,
    ) -> Result<Resolved<'d, 'a>, NoMacro<'a>>
    where
        'd: 'a,
    {
        self.find(path, kind, alloc).ok_or(NoMacro::NotListed)
    }
}

impl Resolve<'_> {
    /// The proc macro `path` names among the lock's packages by distance, `None` when none or
    /// more than one nearest. Its first segment is read through the file's `use` items first.
    fn find<'d, 'a>(&self, path: &str, kind: ProcKind, alloc: Alloc<'a>) -> Option<Resolved<'d, 'a>> {
        let written: Vec<&str> = path.split([':', ' ']).filter(|it| !it.is_empty()).collect();
        let name = *written.last()?;
        if written.len() == 1 && kind == ProcKind::Attr && BUILTIN_ATTRS.contains(&name) {
            return None;
        }
        if written.len() > 1 && matches!(written[0], "rustfmt" | "clippy" | "diagnostic" | "rustdoc") {
            return None;
        }
        // The Reference, "Use declarations" and "Paths": a path's first segment is the name its
        // scope binds; a `use` of the file binding it decides which crate the call is of
        // (`use tokio::select;`: `select!` is tokio's `macro_rules!`, never commonware's proc
        // macro of the same name).
        let through: Option<Vec<&str>> = match self.uses.get(written[0]) {
            Some(Bound::Path(target)) if !(written.len() == 1 && target.len() == 1) => {
                Some(target.iter().map(String::as_str).chain(written[1..].iter().copied()).collect())
            }
            Some(Bound::Path(_)) | None => None,
            Some(Bound::Twice) => {
                self.count_through(kind, &written, &written, "the file's `use`s bind it to two paths");
                return None;
            }
        };
        let segs: &[&str] = through.as_deref().unwrap_or(&written);
        // The name as read (`use commonware_macros::select as cs;`: `cs!` is `select`).
        let name = *segs.last()?;
        if through.is_some() && matches!(segs[0], "crate" | "self" | "super") {
            self.count_through(kind, &written, segs, "a `use` of the file's own crate: not followed by the stand-in");
            return None;
        }
        let from_member = self.names.dist(self.member);
        let start = match segs.first() {
            Some(first) if segs.len() > 1 && !matches!(*first, "crate" | "self" | "super" | "$crate") => {
                let reached = (0..self.names.lock.len())
                    .filter(|i| self.names.lock[*i].name.replace('-', "_") == *first && from_member[*i] != u32::MAX)
                    .min_by_key(|i| from_member[*i]);
                // A path whose first segment no package the lock reaches is named (`core::..`,
                // `std::..`, a module of the crate) names no dependency's proc macro here.
                match reached {
                    Some(at) => at,
                    None => {
                        if through.is_some() {
                            self.count_through(kind, &written, segs, "a `use` of a crate the lock does not reach");
                        }
                        return None;
                    }
                }
            }
            Some(_) | None => self.member,
        };
        let dist = self.names.dist(start);
        let label = format!("{kind:?} {}", segs.join("::"));
        let mut best: Vec<&Macro> = Vec::new();
        for m in self.names.macros.iter().filter(|m| m.kind == kind && m.name == name && dist[m.package] != u32::MAX) {
            match best.first().map(|b| dist[b.package]) {
                Some(d) if dist[m.package] > d => {}
                Some(d) if dist[m.package] == d => best.push(m),
                Some(_) | None => best = vec![m],
            }
        }
        let count = move |map: &Mutex<BTreeMap<String, u64>>| *map.lock().unwrap_or_else(std::sync::PoisonError::into_inner).entry(label).or_default() += 1;
        match best[..] {
            [] if through.is_some() => {
                self.count_through(kind, &written, segs, "the crate the `use` names reaches no proc macro of that name");
                None
            }
            [] => {
                count(&self.names.unresolved);
                None
            }
            [m] => {
                let at = DefAt {
                    site: DefSite { krate: m.krate, module: None },
                    edition: Edition::E2021,
                    export: Export::Exported,
                    local_inner: LocalInner::No,
                    transparency: None,
                };
                let helpers: Vec<&str> = m.helpers.iter().map(String::as_str).collect();
                match MacroDefinition::proc_macro(m.krate, kind, name, &helpers, at, alloc) {
                    Ok(def) => Some(Resolved::Def(def)),
                    Err(error) => {
                        let cause = format!("{kind:?} {}: {error}", segs.join("::"));
                        *self.names.unresolved.lock().unwrap_or_else(std::sync::PoisonError::into_inner).entry(cause).or_default() += 1;
                        None
                    }
                }
            }
            [_, _, ..] => {
                count(&self.names.ambiguous);
                None
            }
        }
    }

    /// A call read through a `use` of its file and left there: counted apart, by the path as
    /// written, as read and why.
    fn count_through(&self, kind: ProcKind, written: &[&str], read: &[&str], why: &str) {
        let label = format!("{kind:?} {} = {} ({why})", written.join("::"), read.join("::"));
        *self.names.through_use.lock().unwrap_or_else(std::sync::PoisonError::into_inner).entry(label).or_default() += 1;
    }
}

/// This host's cfg (macOS on arm64), tests on, features off, as stage h answers it.
struct HostCfg;

impl Cfg for HostCfg {
    fn atom(&mut self, name: &str, value: Option<&str>) -> CfgAnswer {
        let yes = matches!(
            (name, value),
            ("test" | "unix" | "debug_assertions" | "target_has_atomic", None)
                | ("target_os", Some("macos"))
                | ("target_family", Some("unix"))
                | ("target_arch", Some("aarch64"))
                | ("target_pointer_width", Some("64"))
                | ("target_endian", Some("little"))
                | ("target_vendor", Some("apple"))
                | ("target_env", Some(""))
                | ("panic", Some("unwind"))
                | ("target_has_atomic", Some("8" | "16" | "32" | "64" | "ptr"))
        );
        if yes { CfgAnswer::Yes } else { CfgAnswer::No }
    }
}

/// A file's outside but its proc macros: the package's cargo variables and the cfg.
struct Host {
    package: Arc<Package>,
    /// The cfg predicate's scratch: the thread's handle of the entry's heap.
    alloc: Alloc<'static>,
}

impl ExpandCx for Host {
    fn env(&self, name: &str) -> Result<Option<&str>, HostError> {
        match self.package.env.get(name) {
            blaze_proc_macro::package_env::EnvAnswer::Set(value) => Ok(Some(value)),
            blaze_proc_macro::package_env::EnvAnswer::Unset => Ok(None),
            blaze_proc_macro::package_env::EnvAnswer::Unknown => Err(HostError { ask: HostAsk::Env, why: HostWhy::Refused }),
        }
    }

    fn cfg(&self, predicate: &TokenStream<'_>) -> Result<bool, HostError> {
        let mut atom = |name: &str, value: Option<&str>| -> Result<bool, ()> { Ok(HostCfg.atom(name, value) == CfgAnswer::Yes) };
        blaze_expand::cfg_predicate(predicate, self.alloc, &mut atom).map_err(|_| HostError { ask: HostAsk::Cfg, why: HostWhy::Refused })
    }

    fn include(&self, _: &str, _: IncludeAs) -> Result<Included<'_>, HostError> {
        Err(HostError { ask: HostAsk::Include, why: HostWhy::Refused })
    }

    fn place(&self, _: PlaceOf) -> Result<Place<'_>, HostError> {
        Err(HostError { ask: HostAsk::Place, why: HostWhy::Refused })
    }

    fn run_proc_macro<'a>(&self, _: &MacroDefinition<'_>, _: ProcCall<'_>, _: Alloc<'a>) -> Result<Produced<'a>, HostError> {
        Err(HostError { ask: HostAsk::ProcMacro, why: HostWhy::Refused })
    }
}

/// Per macro: calls, runs that gave output, outputs with an error diagnostic (a panic or an
/// emitted error), and refusals by the host's cause.
#[derive(Default, Clone, Copy)]
struct Tally {
    calls: u64,
    produced: u64,
    errors: u64,
    panics: u64,
    limit: u64,
    refused: u64,
    failed: u64,
}

/// [`ProcCx`] with each call tallied by its macro.
struct Counted<'p, 'r> {
    cx: ProcCx<'p, 'r, Host>,
    labels: &'p HashMap<CrateItemKey, String>,
    tally: &'p Mutex<BTreeMap<String, Tally>>,
    /// Per macro, its first few distinct panic messages.
    panics: &'p Mutex<BTreeMap<String, Vec<(String, String)>>>,
}

impl ExpandCx for Counted<'_, '_> {
    fn env(&self, name: &str) -> Result<Option<&str>, HostError> {
        self.cx.env(name)
    }

    fn cfg(&self, predicate: &TokenStream<'_>) -> Result<bool, HostError> {
        self.cx.cfg(predicate)
    }

    fn include(&self, path: &str, how: IncludeAs) -> Result<Included<'_>, HostError> {
        self.cx.include(path, how)
    }

    fn place(&self, what: PlaceOf) -> Result<Place<'_>, HostError> {
        self.cx.place(what)
    }

    fn place_of_call(&self, what: PlaceOf, call: u32) -> Result<Place<'_>, HostError> {
        self.cx.place_of_call(what, call)
    }

    fn run_proc_macro<'a>(&self, def: &MacroDefinition<'_>, call: ProcCall<'_>, alloc: Alloc<'a>) -> Result<Produced<'a>, HostError> {
        let krate = match def.kind() {
            MacroKind::ProcMacro { krate, .. } => self.labels.get(&krate).map_or("?", String::as_str),
            MacroKind::Rules | MacroKind::Macro2 | MacroKind::BuiltinFn(_) | MacroKind::BuiltinAttr(_) | MacroKind::BuiltinDerive(_) => "?",
        };
        let label = format!("{:?} {krate} {}", call.kind, def.proc_name().unwrap_or("?"));
        let input = call.input;
        let result = self.cx.run_proc_macro(def, call, alloc);
        let mut tally = self.tally.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        let t = tally.entry(label.clone()).or_default();
        t.calls += 1;
        match &result {
            Ok(produced) => {
                t.produced += 1;
                // syn's errors come back as `::core::compile_error! { "..." }` in the output.
                let tokens = &produced.tokens;
                if let Some(at) = (0..tokens.len()).find(|i| tokens.text_at(*i) == "compile_error") {
                    t.errors += 1;
                    let message = (at..tokens.len().min(at + 6)).map(|i| tokens.text_at(i)).collect::<Vec<_>>().join(" ");
                    let mut first = self.panics.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
                    let entry = first.entry(format!("{label} (compile_error)")).or_default();
                    if !entry.iter().any(|(m, _)| *m == message) && entry.len() < 6 {
                        let given = (0..input.len())
                            .map(|i| match input.text_at(i) {
                                "" => format!("{:?}", input.tokens()[i].kind),
                                text => text.to_owned(),
                            })
                            .collect::<Vec<_>>()
                            .join(" ");
                        // The whole input: a derive's input is read in full when its macro refuses it.
                        entry.push((format!("{message}\n      input: {given}"), String::new()));
                    }
                }
                if let Some(message) = produced.diagnostics.iter().find_map(|d| match d {
                    ProcDiagnostic::Panicked { message } => Some(*message),
                    ProcDiagnostic::Emitted { .. } => None,
                }) {
                    t.panics += 1;
                    let text = message.get(&produced.text).map(str::to_owned).unwrap_or_default();
                    let mut first = self.panics.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
                    let entry = first.entry(label).or_default();
                    if !entry.iter().any(|(m, _)| *m == text) && entry.len() < 4 {
                        entry.push((text, String::new()));
                    }
                } else if produced.diagnostics.iter().any(|d| matches!(d, ProcDiagnostic::Emitted { level: ProcLevel::Error, .. })) {
                    t.errors += 1;
                }
            }
            Err(e) => match e.why {
                HostWhy::Limit(_) => t.limit += 1,
                HostWhy::Refused => t.refused += 1,
                HostWhy::Unreadable | HostWhy::TimedOut | HostWhy::Failed => t.failed += 1,
            },
        }
        result
    }
}

/// The expander, each call it failed noted by its path.
struct Noted<'n, E> {
    inner: E,
    failed: &'n Mutex<BTreeMap<String, u64>>,
    expanded: u64,
    unsupported: u64,
    failed_calls: u64,
}

impl<E: Expand> Expand for Noted<'_, E> {
    fn expand_body<'out>(
        &mut self, call: BodyCall<'_>, cfg: &mut dyn Cfg, out: &mut BodyOut<'out>,
    ) -> Expansion using alloc: Alloc<'out> {
        let e = self.inner.expand_body(call, cfg, out);
        match e {
            Expansion::Expanded => self.expanded += 1,
            Expansion::Unsupported => self.unsupported += 1,
            Expansion::Failed => {
                self.failed_calls += 1;
                *self.failed.lock().unwrap_or_else(std::sync::PoisonError::into_inner).entry(format!("body call {}", call.path)).or_default() += 1;
            }
        }
        e
    }

    fn begin_body(&mut self) {
        self.inner.begin_body();
    }
}

/// Bodies by where their item came from: `[a file's item, an item declared in a body]`.
/// Generated item bodies are unavailable through the body-only expansion API.
#[derive(Default)]
struct Bodies {
    seen: [u64; 2],
    clean: [u64; 2],
    cfg_out: [u64; 2],
    /// The first cause that stopped a body, by cause, with the bodies it stopped.
    first: BTreeMap<String, [u64; 2]>,
}

struct Unresolved;

impl Types for Unresolved {
    fn ty(&mut self, _: &View<'_>, _: TypeId, tys: &mut PortableTys<'_>) -> Result<PTy, Refused> {
        tys.intern(PNode::Infer).map_err(Refused::Check)
    }

    fn repeat_len(&mut self, _: &View<'_>, _: ExprId) -> Result<u64, Refused> {
        Ok(0)
    }

    fn const_arg(&mut self, view: &View<'_>, c: ConstIdx, _: &mut PortableTys<'_>) -> Result<PTy, Refused> {
        Err(no_const_arg(view, c))
    }
}

impl Bodies {
    fn check(&mut self, from: usize, view: &View<'_>, alloc: Alloc<'_>) {
        if view.cfg_out() {
            self.cfg_out[from] += 1;
            return;
        }
        self.seen[from] += 1;
        let cause = if let Some(u) = view.unhandled().next() {
            let kind = format!("{:?} ({:?})", blaze_zir::syntax_kind(u.syntax), u.why);
            if kind.starts_with("MACRO_CALL") {
                let piece = view.text_at(u.range).unwrap_or("");
                format!("lower: a macro call, not expanded: {}", piece.split('!').next().unwrap_or(piece).trim())
            } else {
                format!("lower: unhandled {kind}")
            }
        } else if let Some(diag) = view.diags().next() {
            match diag {
                Ok(diag) => format!("lower: {:?}", diag.kind),
                Err(_) => "lower: a bad row".to_owned(),
            }
        } else {
            let mut tys = PortableTys::new_in(alloc);
            let converted = with alloc = alloc { to_typeck(view, ItemKey(0), &mut tys, &mut Unresolved) };
            match converted {
                Ok(_) => {
                    self.clean[from] += 1;
                    return;
                }
                Err(Refused::NoBody) => "to_typeck: no body".to_owned(),
                Err(Refused::Form { what, .. }) => format!("to_typeck: {what}"),
                Err(Refused::Bad(_)) => "to_typeck: a bad row".to_owned(),
                Err(Refused::Check(_)) => "to_typeck: a table error".to_owned(),
                Err(Refused::Text(_)) => "to_typeck: a text error".to_owned(),
            }
        };
        self.first.entry(cause).or_default()[from] += 1;
    }

    fn add(&mut self, other: Bodies) {
        for i in 0..2 {
            self.seen[i] += other.seen[i];
            self.clean[i] += other.clean[i];
            self.cfg_out[i] += other.cfg_out[i];
        }
        for (cause, n) in other.first {
            let at = self.first.entry(cause).or_default();
            for i in 0..2 {
                at[i] += n[i];
            }
        }
    }
}

fn edition_of(manifest: &str, root: &str) -> Edition {
    let find = |text: &str| text.lines().find_map(|line| line.trim().strip_prefix("edition").map(|it| it.trim().trim_start_matches('=').trim().trim_matches('"').to_owned()));
    let written = find(manifest).filter(|it| !it.starts_with('.') && !it.contains("workspace")).or_else(|| find(root));
    match written.as_deref() {
        Some("2015") => Edition::E2015,
        Some("2018") => Edition::E2018,
        Some("2021") => Edition::E2021,
        Some(_) | None => Edition::E2024,
    }
}

#[derive(Clone, Copy, Default)]
struct Census {
    items: u64,
    item_calls: u64,
    body_calls_expanded: u64,
    body_calls_unsupported: u64,
    body_calls_failed: u64,
    parse_failed: u64,
}

impl Census {
    fn add(&mut self, other: Self) {
        self.items += other.items;
        self.item_calls += other.item_calls;
        self.body_calls_expanded += other.body_calls_expanded;
        self.body_calls_unsupported += other.body_calls_unsupported;
        self.body_calls_failed += other.body_calls_failed;
        self.parse_failed += other.parse_failed;
    }
}

#[derive(Clone, Copy)]
enum Availability {
    Enabled,
    CfgOut,
    Unknown,
}

/// Visit the eager ZIR directory once, including items declared inside written bodies.
/// A parent's cfg applies to its descendants; generated items have no directory here.
fn census(zir: ZirView<'_>, expand: &mut dyn Expand, bodies: &mut Bodies, alloc: Alloc<'_>) -> Result<Census, &'static str> {
    let mut stats = Census::default();
    let mut scopes: Vec<(Availability, bool)> = Vec::new();
    for (item, &kind) in zir.item_kind.iter().enumerate() {
        stats.items += 1;
        let kind = ItemKind::from_byte(kind).ok_or("invalid ZIR item kind")?;
        let id = u32::try_from(item).map_err(|_| "ZIR item index exceeds u32")?;
        let (mut availability, in_body) = match zir.item_parent(id) {
            Some(parent) => {
                let index = usize::try_from(parent).map_err(|_| "ZIR parent index exceeds usize")?;
                *scopes.get(index).ok_or("ZIR parent does not precede its child")?
            }
            None => (Availability::Enabled, false),
        };
        if matches!(availability, Availability::Enabled) && zir.item_flags[item] & blaze_zir::item_flags::CFG_GATED != 0 {
            availability = match zir.lower_item_signature(item, &mut HostCfg, alloc) {
                Ok(signature) if signature.view().cfg_out() => Availability::CfgOut,
                Ok(_) => Availability::Enabled,
                Err(_) => Availability::Unknown,
            };
        }
        let has_body = matches!(kind, ItemKind::Fn | ItemKind::Const | ItemKind::Static);
        scopes.push((availability, in_body || has_body));
        if kind == ItemKind::MacroCall {
            if matches!(availability, Availability::Enabled) {
                stats.item_calls += 1;
            }
            continue;
        }
        if !has_body || (kind == ItemKind::Fn && zir.item_body_range[item].is_empty()) {
            continue;
        }
        let from = usize::from(in_body);
        match availability {
            Availability::CfgOut => {
                bodies.cfg_out[from] += 1;
                continue;
            }
            Availability::Unknown => {
                bodies.seen[from] += 1;
                bodies.first.entry("lower: a cfg or value name not known".to_owned()).or_default()[from] += 1;
                continue;
            }
            Availability::Enabled => {}
        }
        match zir.lower_item_body_expanding(item, &mut HostCfg, &mut blaze_zir::body::NoModule, expand, alloc) {
            Ok(body) => {
                let view = body.view();
                // Associated constants without an initializer have no body.
                if kind == ItemKind::Fn || view.body().is_some() || view.cfg_out() || view.unhandled().next().is_some() || view.diags().next().is_some() {
                    bodies.check(from, &view, alloc);
                }
            }
            Err(_) => {
                bodies.seen[from] += 1;
                bodies.first.entry("lower: a cfg or value name not known".to_owned()).or_default()[from] += 1;
            }
        }
    }
    Ok(stats)
}

fn main() -> bstd::entry::Exit {
    let heap = blaze_own::Heap::process();
    bstd::entry::run_with(bstd::entry::Os::process(), |cx, io| run_pipeline(cx, io, heap).map_err(|e| e.0))
}

fn run_pipeline(cx: &bstd::cx::Cx, io: bstd::io::Io, heap: &'static blaze_own::Heap) -> Result<(), RunError> {
    let args: Vec<String> = std::env::args().collect();
    // `--no-proc-macros`: register no macro crate, so every procedural macro call is left
    // unresolved: the "before" of the bodies' check.
    let (checkout, store, units, out, without) = match &args[..] {
        [_, checkout, store, units, out] => (checkout, store, units, out, false),
        [_, checkout, store, units, out, flag] if flag == "--no-proc-macros" => (checkout, store, units, out, true),
        [..] => return Err(RunError::new(heap.alloc(), format_args!(
            "usage: tempo_pipeline <checkout> <module store> <unit list> <out> [--no-proc-macros]"
        ))),
    };
    let (checkout, store, out) = (Path::new(checkout), Path::new(store), PathBuf::from(out));
    // The process heap, named once at the entry: the runtime's, and every allocator the file
    // loop hands down.
    let read_text = |path: &Path| fs::read_to_string(path);
    let lock_text = read_text(&checkout.join("Cargo.lock"))
        .map_err(|e| RunError::new(heap.alloc(), format_args!("reading the checkout's Cargo.lock: {e}")))?;
    let parsed = Lock::read(lock_text.as_bytes(), heap.alloc())
        .map_err(|e| RunError::new(heap.alloc(), format_args!("the checkout's Cargo.lock: {e}")))?;
    // Keep the resolver's graph in lock order so every resolved dependency index is exact.
    let lock: Vec<Locked> = parsed.packages.iter().map(|pkg| Locked {
        name: pkg.name.as_str().to_owned(),
        version: pkg.version.to_string(),
        path: matches!(&pkg.source, LockSource::Path),
        checksum: match &pkg.checksum {
            Checksum::Sha256(sum) => Some(sum.as_str().to_owned()),
            Checksum::Absent => None,
        },
        deps: pkg.deps.iter().map(|id| id.index()).collect(),
    }).collect();
    let locked = blaze_proc_macro::module::LockedPackages::of(&parsed);
    let mut built = modules(store, checkout, &locked, heap.alloc())?;
    let runtime = Runtime::new(heap)
        .map_err(|e| RunError::new(heap.alloc(), format_args!("proc-macro runtime: {e}")))?;
    let fs_root = blaze_proc_macro::record::open_fs_root_from_io(cx, &io, "/")
        .map_err(|e| RunError::new(heap.alloc(), format_args!("fs root: {e}")))?;
    let records = expansion_records(&fs_root, &out)
        .map_err(|e| RunError::new(heap.alloc(), format_args!("expansion records: {e}")))?;
    let mut procs = ProcMacros::new(blaze_proc_macro::hook::ProcMacrosOpts {
        runtime: &runtime,
        store: &records,
        limits: Limits::STANDARD,
        comptime_patch: blaze_proc_macro::hook::ComptimePatch::On,
    });
    let mut macros = Vec::new();
    let mut labels = HashMap::new();
    let unit_list = read_text(Path::new(units))
        .map_err(|e| RunError::new(heap.alloc(), format_args!("reading {units}: {e}")))?;
    let mut registered = 0usize;
    for line in unit_list.lines().filter(|_| !without).filter_map(|l| l.trim().strip_prefix("proc-macro u")).filter(|l| l.starts_with(|c: char| c.is_ascii_digit())) {
        let mut words = line.split_whitespace().skip(1);
        let (Some(name), Some(version)) = (words.next(), words.next()) else {
            return Err(RunError::new(heap.alloc(), format_args!("{units}: expected name and version in proc-macro u{line}")));
        };
        let mut candidates = lock.iter().enumerate().filter(|(_, pkg)| pkg.name == name && pkg.version == version);
        let (package, _) = candidates.next()
            .ok_or_else(|| RunError::new(heap.alloc(), format_args!("{name} {version} missing from Cargo.lock")))?;
        if candidates.next().is_some() {
            return Err(RunError::new(heap.alloc(), format_args!("{name} {version} has multiple sources in Cargo.lock")));
        }
        let features: Vec<&str> = line
            .split_once('[')
            .and_then(|(_, rest)| rest.split_once(']'))
            .map(|(list, _)| list.split(',').map(str::trim).filter(|it| !it.is_empty()).collect())
            .unwrap_or_default();
        // The source as the module is keyed by it: a path crate by its files as they are, a
        // registry crate by the lock's checksum, a git crate by its commit and its folder in the
        // repository, which the lock does not say (taken from the builder's identity).
        let digest;
        let git_path;
        let source = match &parsed.packages[package].source {
            LockSource::Path => {
                let dir = package_dir(checkout, name)
                    .map_err(|e| RunError::new(heap.alloc(), format_args!("package {name}: {e}")))?;
                digest = package_files_digest_in(&dir, heap.alloc())
                    .map_err(|e| RunError::new(heap.alloc(), format_args!("its files ({}): {e}", dir.display())))?;
                Source::Path { files_sha256: digest.as_str() }
            }
            LockSource::Git { commit, .. } => {
                let commit = commit.as_str();
                git_path = git_of(store, name, version, commit)
                    .map_err(|e| RunError::new(heap.alloc(), format_args!("reading git identity of {name} {version} at {commit}: {e}")))?;
                Source::Git { commit, path: git_path.as_str() }
            }
            LockSource::Registry { .. } => {
                let checksum = lock[package].checksum.as_deref().filter(|sum| !sum.is_empty())
                    .ok_or_else(|| RunError::new(heap.alloc(), format_args!("{name} {version} missing registry checksum in Cargo.lock")))?;
                Source::Registry { checksum }
            }
        };
        let key = procs.add_reached(store, &locked, &Reached { name, version, source, features: &features, compiler: "" })
            .map_err(|e| RunError::new(heap.alloc(), format_args!("{e}")))?;
        // The builder's key and this crate's agree, or the module reads as missing.
        if let Some(at) = built.iter().position(|m| m.name == name && m.version == version && crate_key(&m.key) == key) {
            built.swap_remove(at);
        } else if built.iter().any(|m| m.name == name && m.version == version) {
            return Err(RunError::new(heap.alloc(), format_args!("{name} {version}: builder and runner module keys differ")));
        }
        let exports = match procs.exports(key) {
            Ok(Some(exports)) => exports,
            Ok(None) => {
                return Err(RunError::new(heap.alloc(), format_args!("macro crate {name} {version}: not registered in runner")));
            }
            Err(error) => {
                return Err(RunError::new(heap.alloc(), format_args!("macro crate {name} {version}: {error}")));
            }
        };
        for e in exports {
            macros.push(Macro { package, krate: key, kind: e.kind, name: e.name.clone(), helpers: e.helpers.clone() });
        }
        labels.insert(key, format!("{name} {version}"));
        registered += 1;
    }
    println!("macro crates: {registered} registered, {} with a module", procs.crates().filter(|c| c.2).count());
    let names = Names {
        lock,
        macros,
        dist: Mutex::new(HashMap::new()),
        unresolved: Mutex::new(BTreeMap::new()),
        ambiguous: Mutex::new(BTreeMap::new()),
        through_use: Mutex::new(BTreeMap::new()),
    };
    let root_manifest = read_text(&checkout.join("Cargo.toml"))
        .map_err(|e| RunError::new(heap.alloc(), format_args!("reading the checkout's Cargo.toml: {e}")))?;
    let files = sources(checkout)
        .map_err(|e| RunError::new(heap.alloc(), format_args!("listing sources under {}: {e}", checkout.display())))?;
    let threads = std::thread::available_parallelism().map_or(8, |n| n.get().min(12));
    println!("ZIR body census: using package editions for parsing, imports and proc-macro hosts");
    println!("item calls, attributes and derives are not expanded; attribute census, generated-item bodies and item expansion depth are unavailable");
    for pass in ["first pass", "second pass (records)"] {
        let tally: Mutex<BTreeMap<String, Tally>> = Mutex::new(BTreeMap::new());
        let panics: Mutex<BTreeMap<String, Vec<(String, String)>>> = Mutex::new(BTreeMap::new());
        let failed: Mutex<BTreeMap<String, u64>> = Mutex::new(BTreeMap::new());
        let mut stats = Census::default();
        let mut files_n = 0usize;
        let mut b = Bodies::default();
        let next = AtomicUsize::new(0);
        let started = Instant::now();
        std::thread::scope(|s| -> Result<(), String> {
            let mut workers = Vec::new();
            for _ in 0..threads {
                workers.push(s.spawn(|| -> Result<_, String> {
                    let mut mine = (Census::default(), 0usize, Bodies::default());
                    loop {
                        let at = next.fetch_add(1, Ordering::Relaxed);
                        let Some(path) = files.get(at) else { break };
                        let text = read_text(path).map_err(|e| format!("reading {}: {e}", path.display()))?;
                        let package = Arc::new(package_of(checkout, path).map_err(|e| format!("package of {}: {e}", path.display()))?);
                        let blaze_proc_macro::sandbox::Files::Member { workspace, root } = &package.files else {
                            return Err(format!("{}: expected a workspace member", path.display()));
                        };
                        let dir = workspace.join(root.seen().folder());
                        let manifest = read_text(&dir.join("Cargo.toml"))
                            .map_err(|e| format!("reading Cargo.toml in {}: {e}", dir.display()))?;
                        let edition = edition_of(&manifest, &root_manifest);
                        let pkg_name = match package.env.get("CARGO_PKG_NAME") {
                            blaze_proc_macro::package_env::EnvAnswer::Set(name) => name.to_owned(),
                            blaze_proc_macro::package_env::EnvAnswer::Unset | blaze_proc_macro::package_env::EnvAnswer::Unknown => String::new(),
                        };
                        let Some(member) = (0..names.lock.len()).find(|i| names.lock[*i].path && names.lock[*i].name == pkg_name) else {
                            continue;
                        };
                        // A file that does not lex has no `use` read: said, and its calls resolved
                        // by name alone (the driver refuses its text the same way).
                        let uses = Uses::of(&text, edition, heap.alloc()).unwrap_or_else(|e| {
                            println!("  {}: does not lex ({e:?}): its `use` items not read", path.display());
                            Uses::default()
                        });
                        let resolve = Resolve { names: &names, member, uses: &uses };
                        let counted = Counted { cx: ProcCx { inner: Host { package: Arc::clone(&package), alloc: heap.alloc() }, procs: &procs, package, edition }, labels: &labels, tally: &tally, panics: &panics };
                        let rules: &[(&str, blaze_expand::Prepared<'_>)] = &[];
                        let at = DefAt {
                            site: DefSite { krate: CrateItemKey(blaze_ids::ContentId([1; 32])), module: None },
                            edition,
                            export: Export::Exported,
                            local_inner: LocalInner::No,
                            transparency: None,
                        };
                        let lists = Lists { rules, builtin_at: at, then: Some(&resolve) };
                        let mut by_name = Noted {
                            inner: ByName::with_names(&lists, counted, heap.alloc()), failed: &failed,
                            expanded: 0, unsupported: 0, failed_calls: 0,
                        };
                        let mut bodies = Bodies::default();
                        let parse_edition = blaze_zir::parser_edition(edition);
                        let parsed = outline_auto_extensions(&text, parse_edition, ParseBodies::Parsed, heap.alloc());
                        let mut stats = match parsed {
                            Ok(file) => {
                                let stats = census(file.view(), &mut by_name, &mut bodies, heap.alloc());
                                file.drop_with(heap.alloc());
                                stats.unwrap_or_else(|error| {
                                    println!("  {}: ZIR census failed: {error}", path.display());
                                    bodies = Bodies::default();
                                    Census { parse_failed: 1, ..Census::default() }
                                })
                            }
                            Err(error) => {
                                println!("  {}: ZIR parse failed: {error:?}", path.display());
                                Census { parse_failed: 1, ..Census::default() }
                            }
                        };
                        stats.body_calls_expanded = by_name.expanded;
                        stats.body_calls_unsupported = by_name.unsupported;
                        stats.body_calls_failed = by_name.failed_calls;
                        mine.2.add(bodies);
                        mine.0.add(stats);
                        mine.1 += 1;
                    }
                    Ok(mine)
                }));
            }
            for worker in workers {
                let (census, count, bodies) = worker.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic))?;
                stats.add(census);
                files_n += count;
                b.add(bodies);
            }
            Ok(())
        }).map_err(|e| RunError::new(heap.alloc(), format_args!("{e}")))?;
        let elapsed = started.elapsed();
        let tally = tally.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner);
        let sum = tally.values().fold(Tally::default(), |a, t| Tally {
            calls: a.calls + t.calls,
            produced: a.produced + t.produced,
            errors: a.errors + t.errors,
            panics: a.panics + t.panics,
            limit: a.limit + t.limit,
            refused: a.refused + t.refused,
            failed: a.failed + t.failed,
        });
        let mut stdout = io::stdout().lock();
        let _ = writeln!(stdout, "== {pass}: {files_n} files of the workspace's packages, {:.2?} on {threads} threads; {} ZIR items, {} files failed parsing", elapsed, stats.items, stats.parse_failed);
        let _ = writeln!(
            stdout,
            "  ZIR: {} item calls not expanded; body calls expanded {}, unsupported {}, failed {}",
            stats.item_calls, stats.body_calls_expanded, stats.body_calls_unsupported, stats.body_calls_failed
        );
        if files_n != 0 {
            // Each half is exactly representable, so only the sum rounds.
            let count = |n: u64| {
                let [a, b, c, d, e, f, g, h] = n.to_le_bytes();
                let low = u32::from_le_bytes([a, b, c, d]);
                let high = u32::from_le_bytes([e, f, g, h]);
                f64::from(high) * 4_294_967_296.0 + f64::from(low)
            };
            let pct = |c: u64, s: u64| if s == 0 { 0.0 } else { 100.0 * count(c) / count(s) };
            for (i, from) in ["of a file's items", "of items declared in bodies"].iter().enumerate() {
                let _ = writeln!(
                    stdout,
                    "  bodies {from}: {} bodies: {} clean ({:.1}%), {} turned off by cfg",
                    b.seen[i],
                    b.clean[i],
                    pct(b.clean[i], b.seen[i]),
                    b.cfg_out[i]
                );
            }
            let mut causes: Vec<_> = b.first.iter().collect();
            causes.sort_by_key(|(_, n)| core::cmp::Reverse(n[0] + n[1]));
            let non_macro: u64 = b.first.iter().filter(|(c, _)| !c.starts_with("lower: a macro call")).map(|(_, n)| n[0] + n[1]).sum();
            let _ = writeln!(stdout, "  bodies stopped by anything but an unexpanded macro call: {non_macro}");
            for (cause, n) in causes.iter().take(12) {
                let _ = writeln!(stdout, "    first cause {cause}: {} / {}", n[0], n[1]);
            }
        }
        let _ = writeln!(
            stdout,
            "  proc-macro calls {}: output {} (panicked {}, an error emitted {}), refused {}, limit {}, failed {}",
            sum.calls, sum.produced, sum.panics, sum.errors, sum.refused, sum.limit, sum.failed
        );
        if pass.starts_with("first") {
            println!("  per macro: calls / output / panicked / error / refused / limit / failed");
            let mut rows: Vec<_> = tally.iter().collect();
            rows.sort_by(|a, b| b.1.calls.cmp(&a.1.calls).then(a.0.cmp(b.0)));
            for (label, t) in rows {
                println!("    {label}: {} / {} / {} / {} / {} / {} / {}", t.calls, t.produced, t.panics, t.errors, t.refused, t.limit, t.failed);
            }
            for (label, messages) in panics.lock().unwrap_or_else(std::sync::PoisonError::into_inner).iter() {
                for (message, _) in messages {
                    // A `compile_error` entry carries its call's whole input; a panic's message is cut.
                    match label.ends_with("(compile_error)") {
                        true => println!("  panic of {label}: {message}"),
                        false => println!("  panic of {label}: {}", message.chars().take(400).collect::<String>()),
                    }
                }
            }
            let mut by_cause: BTreeMap<Cow<'static, str>, (u64, String)> = BTreeMap::new();
            let _ = writeln!(stdout, "  results kept: {:?}", procs.keep_all().map_err(|error| error.to_string()));
            for finding in procs.take_findings() {
                let cause = match &finding {
                    Finding::MissingModule { .. } => Cow::Borrowed("missing module"),
                    Finding::Unloadable { .. } => Cow::Borrowed("module does not load"),
                    Finding::Compiled(_) => Cow::Borrowed("compiled record refused"),
                    Finding::UnknownCrate { .. } => Cow::Borrowed("unregistered crate"),
                    Finding::NoSuchMacro { .. } => Cow::Borrowed("no such macro in its module"),
                    Finding::Call { error, .. } => Cow::Owned(format!("call: {:?}", error.error.host_error().why)),
                    Finding::Record { .. } => Cow::Borrowed("record"),
                    Finding::PatchBug(_) => Cow::Borrowed("comptime patch bug"),
                };
                let e = by_cause.entry(cause).or_insert((0, finding.to_string()));
                e.0 += 1;
            }
            println!("  findings by cause (count, first):");
            for (cause, (n, first)) in &by_cause {
                println!("    {cause}: {n}; {}", first.chars().take(300).collect::<String>());
            }
            let show = |what: &str, map: &Mutex<BTreeMap<String, u64>>| {
                let map = map.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
                let mut rows: Vec<_> = map.iter().collect();
                rows.sort_by(|a, b| b.1.cmp(a.1));
                println!("  {what}: {} paths, {} calls; the most called:", rows.len(), rows.iter().map(|r| *r.1).sum::<u64>());
                for (k, n) in rows.iter().take(40) {
                    println!("    {k}: {n}");
                }
            };
            show("unresolved (no macro crate the lock reaches exports it)", &names.unresolved);
            show("ambiguous", &names.ambiguous);
            show("through the file's `use` (not sent to a proc macro of another crate)", &names.through_use);
            show("failed expansions, by what and path", &failed);
        }
    }
    Ok(())
}
