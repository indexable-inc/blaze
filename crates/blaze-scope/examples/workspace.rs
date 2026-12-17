//! A cargo workspace's names: `workspace <workspace dir> <blaze-fetch store folder>`.
//!
//! The IO around `blaze_scope::units::unit_crates` and `resolve_crates`:
//! - the unit graph as blaze-unit-graph's `units` example builds it: the lock, the members'
//!   manifests through `Layout`, every other package's manifest from the store folder's records
//!   (`StoreSources`), the platform `aarch64-apple-darwin` for target and host;
//! - the installed toolchain (`$HOME/.blaze/toolchain`, the pinned id) and its packs;
//! - `SourceTexts`: a member's files from disk, a registry or git package's from its record
//!   (`StoreSources::files`), a toolchain crate's from its pack;
//! - one `resolve_crates` on one thread (`Serial`).
//!
//! Printed: the crates, the time of each phase, modules, items, and what does not resolve,
//! counted from each finished module's scope errors (`ScopeError::Import` and `::Macro`, the
//! solver's own verdict), its ten largest causes with one example each, the crates the
//! unresolved paths point into, and the peak footprint. A measurement (rule 82), not a test.

#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::host_glue]

use std::collections::BTreeMap;
use std::io::{self, Read};
use std::{path::{Path, PathBuf}, process::ExitCode};
use std::time::Instant;

use blaze_pack::{PackView, SourceId};
use blaze_manifest::layout::{Entry, Layout, Need, Pass as LayoutPass};
use blaze_manifest::lock::{Lock, LockSource};
use blaze_own::Alloc;
use blaze_scope::resolve::{CrateNames, Found, SourceTexts, Unread, resolve_crates};
use blaze_scope::task::{Loc, Serial};
use blaze_scope::units::{Member, Origin, unit_crates};
use blaze_surface::{BuiltinDerive, CallShape, PathKind, ScopeError};
use blaze_toolchain::{Shelf, ToolchainView};
use blaze_unit_graph::{Ask, CfgAtom, Package, Pass, Records, Resolution, Resolver, StoreSources, TargetDesc};

const TRIPLE: &str = "aarch64-apple-darwin";

/// `rustc --print cfg` for the target, as blaze-unit-graph's `units` example passes it.
const MAC_CFG: &[(&str, Option<&str>)] = &[
    ("panic", Some("unwind")),
    ("target_abi", Some("")),
    ("target_arch", Some("aarch64")),
    ("target_endian", Some("little")),
    ("target_env", Some("")),
    ("target_family", Some("unix")),
    ("target_feature", Some("aes")),
    ("target_feature", Some("crc")),
    ("target_feature", Some("dit")),
    ("target_feature", Some("dotprod")),
    ("target_feature", Some("dpb")),
    ("target_feature", Some("dpb2")),
    ("target_feature", Some("fcma")),
    ("target_feature", Some("fhm")),
    ("target_feature", Some("flagm")),
    ("target_feature", Some("fp16")),
    ("target_feature", Some("frintts")),
    ("target_feature", Some("jsconv")),
    ("target_feature", Some("lor")),
    ("target_feature", Some("lse")),
    ("target_feature", Some("neon")),
    ("target_feature", Some("paca")),
    ("target_feature", Some("pacg")),
    ("target_feature", Some("pan")),
    ("target_feature", Some("pmuv3")),
    ("target_feature", Some("ras")),
    ("target_feature", Some("rcpc")),
    ("target_feature", Some("rcpc2")),
    ("target_feature", Some("rdm")),
    ("target_feature", Some("sb")),
    ("target_feature", Some("sha2")),
    ("target_feature", Some("sha3")),
    ("target_feature", Some("ssbs")),
    ("target_feature", Some("vh")),
    ("target_has_atomic", Some("128")),
    ("target_has_atomic", Some("16")),
    ("target_has_atomic", Some("32")),
    ("target_has_atomic", Some("64")),
    ("target_has_atomic", Some("8")),
    ("target_has_atomic", Some("ptr")),
    ("target_os", Some("macos")),
    ("target_pointer_width", Some("64")),
    ("target_vendor", Some("apple")),
    ("unix", None),
];

fn mac(alloc: Alloc<'static>) -> TargetDesc<'static> {
    let mut cfg = blaze_own::Vec::new_in(alloc);
    for (name, value) in MAC_CFG {
        cfg.push(match value {
            Some(v) => CfgAtom::pair(name, v, alloc),
            None => CfgAtom::flag(name, alloc),
        });
    }
    TargetDesc::new(TRIPLE, cfg, alloc)
}

fn leak<T>(value: T) -> &'static T {
    Box::leak(Box::new(value))
}

fn leak_str(text: String) -> &'static str {
    Box::leak(text.into_boxed_str())
}

/// Runs a `Layout` anchored at `anchor` to its end: the members it read.
fn layout(anchor: &Path, alloc: Alloc<'static>) -> Result<blaze_manifest::layout::Units<'static>, String> {
    let mut reader = Layout::new("", alloc).map_err(|e| e.to_string())?;
    for _ in 0..64 {
        let needs = match reader.pass() {
            Ok(LayoutPass::Done(units)) => return Ok(units),
            Ok(LayoutPass::Need(needs)) => needs,
            Err(e) => return Err(e.to_string()),
        };
        for need in needs.iter() {
            match need {
                Need::Manifest(path) => {
                    let text = match std::fs::read_to_string(anchor.join(path.as_str())) {
                        Ok(text) => Some(text),
                        Err(e) if e.kind() == io::ErrorKind::NotFound => None,
                        Err(e) => return Err(format!("{path}: {e}")),
                    };
                    reader.manifest(path, text.as_deref()).map_err(|e| format!("{}: {e}", path.as_str()))?;
                }
                Need::Listing(dir) => {
                    let listed = match std::fs::read_dir(anchor.join(dir.as_str())) {
                        Ok(listing) => {
                            let mut entries = Vec::new();
                            for entry in listing {
                                let entry = entry.map_err(|e| format!("{dir}: {e}"))?;
                                let kind = entry.file_type().map_err(|e| format!("{}: {e}", entry.path().display()))?;
                                entries.push((entry.file_name().to_string_lossy().into_owned(), kind.is_dir()));
                            }
                            entries.sort();
                            Some(entries)
                        }
                        Err(e) if e.kind() == io::ErrorKind::NotFound => None,
                        Err(e) => return Err(format!("{dir}: {e}")),
                    };
                    let entries: Option<Vec<Entry<'_>>> = listed.as_ref().map(|l| l.iter().map(|(name, is_dir)| Entry { name, is_dir: *is_dir }).collect());
                    reader.listing(dir, entries.as_deref());
                }
            }
        }
    }
    Err("no layout after 64 passes".to_string())
}

/// The lifetime peak `phys_footprint` (`rusage_info_v4`'s `ri_lifetime_max_phys_footprint`).
#[cfg(target_os = "macos")]
fn max_footprint() -> io::Result<u64> {
    // SAFETY: libproc.h declares the output as rusage_info_t *, where rusage_info_t is void *.
    unsafe extern "C" {
        fn proc_pid_rusage(pid: i32, flavor: i32, buffer: *mut *mut core::ffi::c_void) -> i32;
    }
    let pid = i32::try_from(std::process::id()).map_err(io::Error::other)?;
    let mut info = [0u64; 40];
    // SAFETY: flavor 4 writes one rusage_info_v4 (296 bytes, aligned to 8)
    // into the exclusive 320-byte buffer and does not retain the pointer.
    let ok = unsafe { proc_pid_rusage(pid, 4, info.as_mut_ptr().cast()) };
    if ok != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(info[2 + 28])
}

/// The lifetime peak resident set, in bytes: `getrusage(RUSAGE_SELF)`'s `ru_maxrss`, which
/// Linux counts in kibibytes (as `blaze_core::process` reads a child's).
#[cfg(all(target_os = "linux", target_pointer_width = "64"))]
fn max_footprint() -> io::Result<u64> {
    /// `struct rusage` on 64-bit Linux: two 16-byte `timeval`s, then fourteen `long`s,
    /// `ru_maxrss` first.
    #[repr(C)]
    struct Rusage {
        _times: [i64; 4],
        maxrss: i64,
        _rest: [i64; 13],
    }
    // SAFETY: getrusage takes an int and an output pointer to the LP64 layout above.
    unsafe extern "C" {
        fn getrusage(who: i32, usage: *mut Rusage) -> i32;
    }
    let mut usage = Rusage { _times: [0; 4], maxrss: 0, _rest: [0; 13] };
    // SAFETY: `Rusage` has `struct rusage`'s layout; `RUSAGE_SELF` is 0. The call writes it
    // and does not keep it.
    if unsafe { getrusage(0, &mut usage) } != 0 {
        return Err(io::Error::last_os_error());
    }
    u64::try_from(usage.maxrss).map_err(io::Error::other)?
        .checked_mul(1024).ok_or_else(|| io::Error::other("peak RSS exceeds u64 bytes"))
}

/// blaze-fetch's store folder: one file a record, `records/<hex of the key>`.
struct Folder {
    records: PathBuf,
}

impl Records<'static> for Folder {
    fn record(&mut self, source: &SourceId<'_>) -> Option<&'static [u8]> {
        let path = self.records.join(blaze_hex::Hex(&source.key().0).to_string());
        // Keep an owned snapshot even if another process rewrites the store.
        match std::fs::read(&path) {
            Ok(bytes) => Some(Box::leak(bytes.into_boxed_slice())),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
            Err(e) => {
                eprintln!("{}: {e}", path.display());
                std::process::exit(2);
            }
        }
    }
}

/// The installed toolchain's files: `<home>/.blaze/toolchain/<64 hex digits>`.
struct DirShelf {
    place: String,
}

impl Shelf for DirShelf {
    type Error = std::io::Error;
    type Bytes = Vec<u8>;

    fn at(&self) -> blaze_toolchain::shelf::ShelfAt {
        blaze_toolchain::shelf::ShelfAt::Home
    }

    fn size(&mut self, name: &str) -> Result<Option<u64>, std::io::Error> {
        match std::fs::metadata(format!("{}/{name}", self.place)) {
            Ok(m) => Ok(Some(m.len())),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e),
        }
    }

    fn read(&mut self, name: &str, size: u64) -> Result<Vec<u8>, std::io::Error> {
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(usize::try_from(size).map_err(io::Error::other)?).map_err(io::Error::other)?;
        std::fs::File::open(format!("{}/{name}", self.place))?.take(size).read_to_end(&mut bytes)?;
        Ok(bytes)
    }
}

/// Where one crate's files are read from.
enum Place {
    /// A member's folder on disk.
    Disk(PathBuf),
    /// A package's record (its folder in it, `""` or ending in `/`), or a toolchain pack.
    Pack(PackView<'static>, String),
}

/// Each crate's path prefix (its `shown_from`) and where its files are.
struct Texts {
    places: Vec<(String, Place)>,
    alloc: Alloc<'static>,
}

impl<'a> SourceTexts<'a> for Texts {
    fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
        match self.source(krate, path) {
            Found::Known(text) => Some(text),
            Found::Absent => None,
            Found::Unknown(e) => {
                eprintln!("{e}");
                std::process::exit(2);
            }
        }
    }

    fn source(&self, krate: usize, path: &str) -> Found<&'a str, Unread<'a>> {
        match self.source_data(krate, path, path) {
            Found::Known(bytes) => match core::str::from_utf8(bytes) {
                Ok(text) => Found::Known(text),
                Err(e) => Found::Unknown(Unread { path: leak_str(path.to_owned()), why: leak(e.to_string()) }),
            },
            Found::Absent => Found::Absent,
            Found::Unknown(e) => Found::Unknown(e),
        }
    }

    fn read_data(&self, krate: usize, from: &str, path: &str) -> Option<&'a [u8]> {
        self.source_data(krate, from, path).known().unwrap_or_else(|e| {
            eprintln!("{e}");
            std::process::exit(2);
        })
    }

    fn source_data(&self, krate: usize, _from: &str, path: &str) -> Found<&'a [u8], Unread<'a>> {
        let Some((prefix, place)) = self.places.get(krate) else { return Found::Absent };
        let Some(rest) = path.strip_prefix(prefix.as_str()) else { return Found::Absent };
        let unread = |why: String| Found::Unknown(Unread { path: leak_str(path.to_owned()), why: leak(why) });
        match place {
            Place::Disk(dir) => match std::fs::read(dir.join(rest)) {
                Ok(bytes) => Found::Known(bytes.leak()),
                Err(e) if e.kind() == io::ErrorKind::NotFound => Found::Absent,
                Err(e) => unread(e.to_string()),
            },
            Place::Pack(view, dir) => {
                let full = format!("{dir}{rest}");
                let file = match view.read(&full, self.alloc) {
                    Ok(Some(file)) => file,
                    Ok(None) => return Found::Absent,
                    Err(e) => return unread(format!("{e:?}")),
                };
                let bytes: &'static [u8] = match file.bytes {
                    blaze_pack::FileBytes::Borrowed(b) => b,
                    blaze_pack::FileBytes::Owned(v) => v.leak_static(),
                };
                Found::Known(bytes)
            }
        }
    }
}

fn add(map: &mut BTreeMap<String, (usize, String)>, cause: String, example: impl FnOnce() -> String) {
    let entry = map.entry(cause).or_insert_with(|| (0, example()));
    entry.0 += 1;
}

fn at(c: &CrateNames<'_>, loc: Loc) -> String {
    c.line_of(loc).map_or_else(|| format!("file {} (not read)", loc.file), |(file, line)| format!("{}:{line}", file.shown))
}

fn show_path(kind: PathKind, segments: &[&str]) -> String {
    let start = match kind {
        PathKind::Plain => String::new(),
        PathKind::Crate => "crate::".to_string(),
        PathKind::SelfMod => "self::".to_string(),
        PathKind::Super(n) => "super::".repeat(usize::from(n)),
        PathKind::Abs => "::".to_string(),
        PathKind::DollarCrate(_) => "$crate::".to_string(),
    };
    format!("{start}{}", segments.join("::"))
}

fn print_top(title: &str, map: &BTreeMap<String, (usize, String)>, n: usize) {
    let mut rows: Vec<_> = map.iter().collect();
    rows.sort_by(|a, b| b.1.0.cmp(&a.1.0).then(a.0.cmp(b.0)));
    println!("{title} ({} kinds):", rows.len());
    for (cause, (count, example)) in rows.iter().take(n) {
        println!("  {count:>6}  {cause}");
        if !example.is_empty() {
            println!("          e.g. {example}");
        }
    }
}

fn main() -> Result<ExitCode, String> {
    let args: Vec<String> = std::env::args().collect();
    let (Some(root), Some(store)) = (args.get(1).map(PathBuf::from), args.get(2).map(PathBuf::from)) else {
        eprintln!("usage: workspace <workspace dir> <blaze-fetch store folder>");
        std::process::exit(2);
    };
    let alloc = Alloc::global();

    // Phase 1: the unit graph.
    let t_graph = Instant::now();
    let lock_path = root.join("Cargo.lock");
    let bytes = std::fs::read(&lock_path).map_err(|e| format!("{}: {e}", lock_path.display()))?;
    let lock = leak(Lock::read(&bytes, alloc).map_err(|e| format!("Cargo.lock: {e}"))?);
    drop(bytes);
    let ws = layout(&root, alloc).map_err(|e| format!("workspace layout: {e}"))?;
    let written = ws.resolver.as_ref().map(|(r, _)| r.as_str());
    let resolver = Resolver::of(written, ws.root_edition).map_err(|_| format!("unknown resolver {written:?}"))?;
    let mut roots = blaze_unit_graph::scratch(alloc);
    let mut members: Vec<Member<'static>> = Vec::new();
    let mut member_dirs: BTreeMap<u32, PathBuf> = BTreeMap::new();
    let mut facts = Vec::new();
    for m in ws.members.iter() {
        let Some(id) = lock.named(&m.name).find(|id| matches!(lock.package(*id).source, LockSource::Path)) else {
            println!("member {} is not in Cargo.lock as a path package", m.name.as_str());
            continue;
        };
        roots.push(id);
        let dir: &'static str = Box::leak(m.dir.as_str().to_owned().into_boxed_str());
        members.push(Member::new(id, dir).map_err(|e| e.to_string())?);
        member_dirs.insert(id.0, root.join(m.dir.as_str()));
        facts.push((id, Package::from_member(m, alloc)));
    }
    let ask: &'static Ask<'static> = leak(Ask { roots, features: blaze_unit_graph::scratch(alloc), all_features: false, no_default_features: false, tests: false });
    let target: &'static TargetDesc<'static> = leak(mac(alloc));
    let mut res = Resolution::new(lock, target, target, ask, resolver, alloc);
    for (id, p) in facts {
        res.member(id, p).map_err(|e| e.to_string())?;
    }
    let folder = Folder { records: store.join("records") };
    let mut sources = StoreSources::new(lock, folder, PackView::open_source_put, alloc).map_err(|e| e.to_string())?;
    let mut passes = 0;
    let graph = loop {
        passes += 1;
        if passes > 64 {
            return Err("no graph after 64 passes".to_string());
        }
        match res.pass().map_err(|e| e.to_string())? {
            Pass::Done(graph) => break graph,
            Pass::Partial(partial) => return Err(format!("no unit graph: the manifests of {:?} are missing", partial.missing())),
            Pass::Need(needs) => {
                for id in needs.iter() {
                    let facts = sources.package(*id).map_err(|e| e.to_string())?;
                    res.package(*id, Some(facts)).map_err(|e| e.to_string())?;
                }
            }
        }
    };
    let graph = leak(graph);
    let graph_ms = t_graph.elapsed().as_secs_f64() * 1e3;
    println!("workspace     {}", root.display());
    println!("unit graph    {} units, {} members, {passes} passes", graph.units.len(), members.len());

    // Phase 2: the toolchain and the crate list.
    let t_tc = Instant::now();
    let home = std::env::var("HOME").map_err(|e| format!("HOME: {e}"))?;
    let mut shelf = DirShelf { place: format!("{home}/{}", blaze_paths::home::TOOLCHAIN) };
    let id = blaze_toolchain::PINNED;
    let manifest: &'static [u8] = Box::leak(
        blaze_toolchain::shelf::open_manifest(&mut shelf, id).map_err(|e| format!("the toolchain at {}: {e}", shelf.place))?.into_boxed_slice(),
    );
    let view = ToolchainView::open(manifest, id).map_err(|e| format!("the toolchain manifest: {e}"))?;
    let crates = leak(unit_crates(graph, lock, &members, view, TRIPLE, alloc).unwrap_or_else(|e| {
        eprintln!("the workspace's crates: {e}");
        std::process::exit(2);
    }));
    let mut places = Vec::with_capacity(crates.crates.len());
    let mut packs: BTreeMap<u32, PackView<'static>> = BTreeMap::new();
    for c in crates.crates.iter() {
        let place = match c.origin {
            Origin::Toolchain { krate, .. } => {
                let pack = match packs.entry(krate) {
                    std::collections::btree_map::Entry::Occupied(entry) => *entry.get(),
                    std::collections::btree_map::Entry::Vacant(entry) => {
                        let row = view.krate(krate);
                        let bytes = blaze_toolchain::shelf::open_pack(&mut shelf, id, &row).map_err(|e| e.to_string())?;
                        let pack = PackView::open_verified(Box::leak(bytes.into_boxed_slice()))
                            .map_err(|e| format!("toolchain pack of `{}`: {e:?}", row.name))?;
                        *entry.insert(pack)
                    }
                };
                Place::Pack(pack, String::new())
            }
            Origin::Unit(u) => {
                let package = graph.units[u.index()].package;
                match member_dirs.get(&package.0) {
                    Some(dir) => Place::Disk(dir.clone()),
                    None => {
                        let (view, dir) = sources.files(package).map_err(|e| e.to_string())?;
                        let dir = if dir.is_empty() { String::new() } else { format!("{}/", dir.as_str()) };
                        Place::Pack(view, dir)
                    }
                }
            }
        };
        places.push((c.shown_from.as_str().to_string(), place));
    }
    let texts = Texts { places, alloc };
    // A refused crate (a member proc macro the shelf has no wasm32-wasip1 side for) is not
    // resolved with no dependencies: the run stops, naming it (rule 3).
    let inputs = match crates.checked_inputs() {
        Ok(inputs) => inputs,
        Err(refused) => {
            eprintln!("the workspace's crates: {}", refused.why);
            return Ok(ExitCode::from(2));
        }
    };
    let tc_ms = t_tc.elapsed().as_secs_f64() * 1e3;
    let procs = crates.crates.iter().filter(|c| c.implicit.proc_macro).count();
    println!(
        "crates        {} ({} toolchain, {} workspace, of which {procs} proc macros); {} with a build script whose cfg is not joined",
        crates.crates.len(),
        crates.toolchain,
        crates.crates.len() - crates.toolchain,
        crates.build_scripts
    );

    // Phase 3: the names.
    let frame = blaze_mem::Frame::new(blaze_mem::Tag::Nameres).map_err(|e| format!("name resolution frame: {e}"))?;
    let erased = blaze_own::Erased::new(&frame);
    let t_res = Instant::now();
    let names = resolve_crates(&inputs, crates.sysroot, &texts, &Serial, erased.bump()).unwrap_or_else(|e| {
        eprintln!("the names: {e}");
        std::process::exit(2);
    });
    let res_ms = t_res.elapsed().as_secs_f64() * 1e3;
    println!("time          graph {graph_ms:.0} ms, toolchain {tc_ms:.0} ms, resolve {res_ms:.0} ms (1 thread)");

    // What it came to, from each finished module's scope errors.
    let (mut modules, mut items, mut imports_bad, mut macros_bad, mut notes, mut externs_bad) = (0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
    let mut ws_imports_bad = 0;
    let mut ws_macros_bad = 0;
    let mut causes: BTreeMap<String, (usize, String)> = BTreeMap::new();
    let mut into: BTreeMap<String, (usize, String)> = BTreeMap::new();
    // A proc macro's host dependencies (syn, quote, proc_macro2, proc_macro) are not in the graph
    // by design: what its paths name there is counted apart, out of the tables below.
    let (mut pm_imports, mut pm_macros) = (0, 0);
    let mut pm_causes: BTreeMap<String, (usize, String)> = BTreeMap::new();
    let mut pm_into: BTreeMap<String, (usize, String)> = BTreeMap::new();
    for (k, c) in names.crates().iter().enumerate() {
        let workspace = k >= crates.toolchain;
        let pm = c.implicit.proc_macro;
        let (causes, into) = if pm { (&mut pm_causes, &mut pm_into) } else { (&mut causes, &mut into) };
        modules += names.modules(k).count();
        items += names.items(k).count();
        notes += c.notes.len();
        let deps = &crates.crates[k].deps;
        // The crate a path written in `c` points into, by its first segment.
        let target = |kind: PathKind, first: &str| -> String {
            match kind {
                PathKind::Crate | PathKind::SelfMod | PathKind::Super(_) => format!("{} (itself)", c.name),
                PathKind::DollarCrate(_) => "$crate (a macro's crate)".to_string(),
                PathKind::Plain | PathKind::Abs => match deps.iter().find(|(n, _)| *n == first) {
                    Some((_, d)) => crates.crates[*d].name.to_string(),
                    None if matches!(first, "std" | "core" | "alloc" | "proc_macro") => format!("{first} (toolchain)"),
                    None if kind == PathKind::Abs => format!("`::{first}`: no such crate"),
                    None => format!("{} (itself, or a name not found)", c.name),
                },
            }
        };
        let use_loc = |fragment, index: u32| c.tables.use_locs.get(&fragment).and_then(|locs| locs.get(index as usize).copied());
        for r in c.done.values() {
            let mpath = c.path_of(r.scope.as_ref().module).unwrap_or_default().to_string();
            for error in r.scope.as_ref().errors.iter() {
                match error {
                    ScopeError::Import { site, path, segment, why } => {
                        imports_bad += 1;
                        ws_imports_bad += usize::from(workspace);
                        let segs: Vec<&str> = path.segments.iter().copied().collect();
                        let seg = segs.get(*segment as usize).copied().unwrap_or("");
                        let first = segs.first().copied().unwrap_or("");
                        let cause = if *segment == 0 { format!("import {why:?}: first segment `{seg}`") } else { format!("import {why:?}: `{seg}` in `{first}::..`") };
                        let fragment = site.expansion.unwrap_or(r.scope.as_ref().module);
                        let example = || {
                            let place = use_loc(fragment, site.index).map_or_else(|| mpath.clone(), |loc| at(c, loc));
                            format!("{}: {place}: use {}", c.name, show_path(path.kind, &segs))
                        };
                        pm_imports += usize::from(pm);
                        add(causes, cause, example);
                        add(into, format!("import into {}", target(path.kind, first)), || format!("{}: {}", c.name, show_path(path.kind, &segs)));
                    }
                    ScopeError::Macro { call, path, why, .. } => {
                        macros_bad += 1;
                        ws_macros_bad += usize::from(workspace);
                        let segs: Vec<&str> = path.segments.iter().copied().collect();
                        let last = segs.last().copied().unwrap_or("");
                        let first = segs.first().copied().unwrap_or("");
                        let src = c.tables.calls.get(call);
                        let cause = if src.map(|it| it.kind) == Some(CallShape::Derive) && !BuiltinDerive::ALL.into_iter().any(|it| it.name() == last) {
                            format!("needs a procedural macro: derive `{last}`")
                        } else {
                            format!("macro {why:?}: `{last}`")
                        };
                        let example = || {
                            let place = src.map_or_else(|| mpath.clone(), |src| at(c, src.loc));
                            format!("{}: {place}: {}!", c.name, show_path(path.kind, &segs))
                        };
                        pm_macros += usize::from(pm);
                        add(causes, cause, example);
                        let whence = if segs.len() == 1 { format!("{} (a bare name)", c.name) } else { target(path.kind, first) };
                        add(into, format!("macro path into {whence}"), || format!("{}: {}", c.name, show_path(path.kind, &segs)));
                    }
                    ScopeError::ExternCrate { name } => {
                        externs_bad += 1;
                        add(causes, format!("extern crate `{name}` not found"), || format!("{}: {mpath}", c.name));
                    }
                    ScopeError::RestrictedNotAncestor { .. }
                    | ScopeError::Duplicate { .. }
                    | ScopeError::WiderReexport { .. }
                    | ScopeError::Ambiguous { .. }
                    | ScopeError::Inconsistent { .. }
                    | ScopeError::RecursionLimit { .. }
                    | ScopeError::Refused { .. } => {}
                }
            }
        }
    }
    println!("modules       {modules}");
    println!("items         {items}");
    println!("unresolved    {imports_bad} imports ({ws_imports_bad} in workspace units), {macros_bad} macro paths ({ws_macros_bad} in workspace units), {externs_bad} extern crates");
    println!("              counted from each finished module's ModuleScope errors (ScopeError::Import, ::Macro, ::ExternCrate)");
    println!(
        "              of these, in proc-macro crates (their host deps not in the graph by design): {pm_imports} imports, {pm_macros} macro paths; the rest: {} imports, {} macro paths",
        imports_bad - pm_imports,
        macros_bad - pm_macros
    );
    println!("notes         {notes}");
    print_top("\nthe ten most common causes, outside proc-macro crates", &causes, 10);
    print_top("\nwhere the unresolved paths point (by first segment), outside proc-macro crates", &into, 20);
    print_top("\nin proc-macro crates, the five most common causes", &pm_causes, 5);
    #[cfg(any(target_os = "macos", all(target_os = "linux", target_pointer_width = "64")))]
    {
        let bytes = max_footprint().map_err(|e| format!("peak memory: {e}"))?;
        println!("\nmemory        lifetime peak footprint {:.1} MiB", bytes as f64 / (1 << 20) as f64);
    }
    Ok(ExitCode::SUCCESS)
}
