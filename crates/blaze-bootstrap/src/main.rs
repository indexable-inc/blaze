//! Thin OS CLI driver for `blaze-bootstrap` over the `#![no_std]` core library.
//!
//! All compiler logic lives in `blaze_bootstrap` and the severed core crates. This binary only
//! handles host argv, filesystem reads/writes, offline shelf/pack file loading, executable
//! permissions, and process exit status.

#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::io::{self, Write as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use blaze_bootstrap::cli::{BuildArgs, CliAction, USAGE, parse_args};
use blaze_bootstrap::codegen::emit_and_link;
use blaze_bootstrap::error::{BootstrapError, fmt_msg};
use blaze_bootstrap::front::compile_reachable;
use blaze_bootstrap::graph::{
    bin_name_of, build_ask, format_closure, format_missing_packages, select_target_bin, topo_sort,
};
use blaze_bootstrap::scope::{crate_index_of_unit, resolve_workspace, verify_workspace_scopes};
use blaze_bootstrap::target::TargetSpec;
use blaze_manifest::layout::{Entry as LayoutEntry, Layout, Need, Pass as LayoutPass, Units};
use blaze_manifest::lock::{Lock, LockSource};
use blaze_mem::{Frame, Tag};
use blaze_own::{AString, Alloc, Bump, Erased, Heap};
use blaze_pack::{FileBytes, PackView, SourceId};
use blaze_scope::resolve::SourceTexts;
use blaze_scope::units::{Member, Origin, unit_crates};
use blaze_toolchain::shelf::{ShelfAt, open_manifest, open_pack};
use blaze_toolchain::{PINNED, Shelf, ToolchainView};
use blaze_unit_graph::{Package, Pass, Records, Resolution, Resolver, StoreSources};

fn main() -> ExitCode {
    let heap = Heap::process();
    let alloc = heap.alloc();

    let raw_args: Vec<String> = std::env::args().skip(1).collect();
    let arg_refs: Vec<&str> = raw_args.iter().map(String::as_str).collect();

    let action = match parse_args(&arg_refs, alloc) {
        Ok(action) => action,
        Err(err) => {
            drop(write_err(&format!("{err}\n")));
            return ExitCode::from(2);
        }
    };

    match action {
        CliAction::Help => {
            if write_out(USAGE).is_err() {
                return ExitCode::from(1);
            }
            ExitCode::SUCCESS
        }
        CliAction::Build(args) => {
            let Ok(frame) = Frame::new(Tag::Nameres) else {
                drop(write_err("blaze-bootstrap: failed to allocate arena frame\n"));
                return ExitCode::from(1);
            };
            let erased = Erased::new(&frame);
            let bump = erased.bump();
            match run_build(&args, bump) {
                Ok(()) => ExitCode::SUCCESS,
                Err(err) => {
                    drop(write_err(&format!("blaze-bootstrap: {err}\n")));
                    ExitCode::from(1)
                }
            }
        }
    }
}

fn run_build<'a>(args: &BuildArgs<'_>, bump: Bump<'a>) -> Result<(), BootstrapError<'a>> {
    let alloc = bump.alloc();

    let target = match args.target.as_ref() {
        Some(triple) => TargetSpec::parse(triple.as_str(), alloc)?,
        None => TargetSpec::host_default(),
    };
    let host = TargetSpec::host_default();

    let (workspace_root, start_rel) = resolve_manifest_root(args.manifest_path.as_ref(), alloc)?;

    // Stage 1: Sans-IO workspace manifest layout (`blaze-manifest`).
    let ws = read_workspace_layout(&workspace_root, &start_rel, alloc)?;

    // Stage 2: Offline `Cargo.lock` + unit graph (`blaze-unit-graph`).
    let lock_path = workspace_root.join("Cargo.lock");
    let lock_raw = fs::read(&lock_path).map_err(|err| {
        BootstrapError::Lock(fmt_msg(
            format_args!("could not read {}: {err}", lock_path.display()),
            alloc,
        ))
    })?;
    let lock_bytes: &'a [u8] = bump.alloc_slice_copy(&lock_raw);
    let lock: &'a Lock<'a> = bump.alloc_val(
        Lock::read(lock_bytes, alloc)
            .map_err(|err| BootstrapError::Lock(fmt_msg(format_args!("{err}"), alloc)))?,
    );

    let written_resolver = ws.resolver.as_ref().map(|(r, _)| r.as_str());
    let resolver = Resolver::of(written_resolver, ws.root_edition).map_err(|err| {
        BootstrapError::UnitGraph(fmt_msg(
            format_args!("unknown workspace resolver {:?}: {:?}", written_resolver, err),
            alloc,
        ))
    })?;

    let ask_val = build_ask(&ws, lock, args.package.as_ref().map(AString::as_str), alloc)?;
    let ask: &'a blaze_unit_graph::Ask<'a> = bump.alloc_val(ask_val);
    let target_desc: &'a blaze_unit_graph::TargetDesc<'a> = bump.alloc_val(target.target_desc(alloc));
    let host_desc: &'a blaze_unit_graph::TargetDesc<'a> = bump.alloc_val(host.target_desc(alloc));

    let mut res = Resolution::new(lock, target_desc, host_desc, ask, resolver, alloc);
    let mut members: Vec<Member<'a>> = Vec::new();
    let mut member_dirs: BTreeMap<u32, PathBuf> = BTreeMap::new();

    for m in ws.members.iter().chain(ws.path_packages.iter()) {
        let Some(id) = lock
            .named(m.name.as_str())
            .find(|id| matches!(lock.package(*id).source, LockSource::Path))
        else {
            continue;
        };
        if member_dirs.contains_key(&id.0) {
            continue;
        }
        let dir_str: &'a str = bump.alloc_str(m.dir.as_str());
        let member = Member::new(id, dir_str).map_err(|err| {
            BootstrapError::Units(fmt_msg(format_args!("{err}"), alloc))
        })?;
        members.push(member);
        member_dirs.insert(id.0, workspace_root.join(m.dir.as_str()));
        let pkg = Package::from_member(m, alloc);
        res.member(id, pkg).map_err(|err| {
            BootstrapError::UnitGraph(fmt_msg(format_args!("{err}"), alloc))
        })?;
    }

    let records_dirs = offline_records_dirs(args.out_dir.as_ref().map(AString::as_str));
    let folder = OfflineRecords { dirs: records_dirs, bump };
    let mut sources = StoreSources::new(lock, folder, PackView::open_source_put, alloc)
        .map_err(|err| BootstrapError::UnitGraph(fmt_msg(format_args!("{err}"), alloc)))?;

    let graph = resolve_unit_graph(&mut res, &mut sources, lock, alloc)?;
    let graph: &'a blaze_unit_graph::UnitGraph<'a> = bump.alloc_val(graph);

    let topo = topo_sort(graph, alloc)?;
    let selected_bin = select_target_bin(
        graph,
        args.package.as_ref().map(AString::as_str),
        args.bin.as_ref().map(AString::as_str),
        alloc,
    );

    let selected_opt = selected_bin.as_ref().ok().copied();
    if args.print_closure {
        let closure_text = format_closure(graph, &topo, selected_opt, target.triple(), alloc);
        write_out(closure_text.as_str())
            .map_err(|err| BootstrapError::Io(fmt_msg(format_args!("stdout: {err}"), alloc)))?;
        return Ok(());
    }

    let selected_unit = selected_bin?;
    let bin_name = bin_name_of(graph, selected_unit).ok_or_else(|| {
        BootstrapError::NoBinary(fmt_msg(
            format_args!("selected unit u{} is not a binary target", selected_unit.0),
            alloc,
        ))
    })?;

    // Stage 3: Offline sysroot toolchain shelf (`blaze-toolchain`) + `unit_crates`.
    let sysroot_dir = resolve_sysroot_dir(args.sysroot.as_ref().map(AString::as_str), alloc)?;
    let mut shelf = DirShelf { root: sysroot_dir };
    let tc_id = PINNED;
    let tc_manifest_raw = open_manifest(&mut shelf, tc_id).map_err(|err| {
        BootstrapError::Toolchain(fmt_msg(
            format_args!("offline sysroot at {}: {err}", shelf.root.display()),
            alloc,
        ))
    })?;
    let tc_manifest_bytes: &'a [u8] = bump.alloc_slice_copy(&tc_manifest_raw);
    let tc_view = ToolchainView::open(tc_manifest_bytes, tc_id).map_err(|err| {
        BootstrapError::Toolchain(fmt_msg(format_args!("{err}"), alloc))
    })?;

    let unit_crates_val = unit_crates(graph, lock, &members, tc_view, target.triple(), alloc)
        .map_err(|err| BootstrapError::Units(fmt_msg(format_args!("{err}"), alloc)))?;
    let crates: &'a blaze_scope::units::UnitCrates<'a> = bump.alloc_val(unit_crates_val);

    let mut places = Vec::with_capacity(crates.crates.len());
    let mut loaded_packs: BTreeMap<u32, PackView<'a>> = BTreeMap::new();
    for c in crates.crates.iter() {
        let place = match c.origin {
            Origin::Toolchain { krate, .. } => {
                let pack_view = if let Some(&cached) = loaded_packs.get(&krate) {
                    cached
                } else {
                    let row = tc_view.krate(krate);
                    let raw = open_pack(&mut shelf, tc_id, &row).map_err(|err| {
                        BootstrapError::Toolchain(fmt_msg(format_args!("{err}"), alloc))
                    })?;
                    let bytes: &'a [u8] = bump.alloc_slice_copy(&raw);
                    let pv = PackView::open_verified(bytes).map_err(|err| {
                        BootstrapError::Toolchain(fmt_msg(
                            format_args!("corrupt toolchain pack `{}`: {err:?}", row.name),
                            alloc,
                        ))
                    })?;
                    loaded_packs.insert(krate, pv);
                    pv
                };
                SourcePlace::Pack(pack_view, String::new())
            }
            Origin::Unit(u) => {
                let pkg = graph.units[u.index()].package;
                match member_dirs.get(&pkg.0) {
                    Some(dir) => SourcePlace::Disk(dir.clone()),
                    None => {
                        let (pv, dir) = sources.files(pkg).map_err(|err| {
                            BootstrapError::UnitGraph(fmt_msg(format_args!("{err}"), alloc))
                        })?;
                        let prefix = if dir.is_empty() {
                            String::new()
                        } else {
                            format!("{}/", dir.as_str())
                        };
                        SourcePlace::Pack(pv, prefix)
                    }
                }
            }
        };
        places.push((c.shown_from.as_str().to_owned(), place));
    }

    // Stage 4: Offline name resolution + expansion (`blaze-scope`).
    let texts = OfflineTexts { places, bump };
    let names: &'a blaze_scope::resolve::Names<'a> = bump.alloc_val(resolve_workspace(crates, &texts, bump)?);
    let scope_summary = verify_workspace_scopes(names, crates, alloc)?;
    let bin_krate = crate_index_of_unit(crates, selected_unit, alloc)?;

    // Stage 5: Front-end ZIR -> typeck -> AIR -> verified LIR (`blaze-zir`, `blaze-typeck`, `blaze-build`).
    let compiled = compile_reachable(names, crates, bin_krate, alloc)?;

    // Stage 6: Native codegen + standalone Mach-O/ELF linking (`blaze-emit`, `blaze-tier`, `blaze-export`).
    let linked = emit_and_link(&compiled, bin_name, target, alloc)?;

    // Stage 7: Write verified executable to `--out` or `<out_dir>/<bin_name>`.
    let out_path = match args.out.as_ref() {
        Some(explicit) => PathBuf::from(explicit.as_str()),
        None => {
            let dir = args
                .out_dir
                .as_ref()
                .map_or("target/blaze-bootstrap", AString::as_str);
            Path::new(dir).join(bin_name)
        }
    };
    if let Some(parent) = out_path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent).map_err(|err| {
            BootstrapError::Io(fmt_msg(
                format_args!("create_dir_all {}: {err}", parent.display()),
                alloc,
            ))
        })?;
    }
    fs::write(&out_path, linked.bytes.as_slice()).map_err(|err| {
        BootstrapError::Io(fmt_msg(
            format_args!("write {}: {err}", out_path.display()),
            alloc,
        ))
    })?;
    mark_executable(&out_path, alloc)?;

    write_out(&format!(
        "blaze-bootstrap: built `{bin_name}` -> {} ({} bytes, {} fns, {} crates [{} toolchain, {} workspace], target={})\n",
        out_path.display(),
        linked.exported.len,
        linked.function_count,
        scope_summary.crates,
        scope_summary.toolchain_crates,
        scope_summary.workspace_crates,
        target.triple(),
    ))
    .map_err(|err| BootstrapError::Io(fmt_msg(format_args!("stdout: {err}"), alloc)))?;
    Ok(())
}

fn resolve_manifest_root<'a>(
    manifest_arg: Option<&AString<'_>>,
    alloc: Alloc<'a>,
) -> Result<(PathBuf, String), BootstrapError<'a>> {
    let cwd = std::env::current_dir().map_err(|err| {
        BootstrapError::Io(fmt_msg(format_args!("current_dir: {err}"), alloc))
    })?;
    let manifest_path = match manifest_arg {
        Some(p) => {
            let pb = PathBuf::from(p.as_str());
            if pb.is_absolute() { pb } else { cwd.join(pb) }
        }
        None => cwd.join("Cargo.toml"),
    };
    let root = manifest_path
        .parent()
        .ok_or_else(|| {
            BootstrapError::Cli(fmt_msg(
                format_args!("manifest path `{}` has no parent directory", manifest_path.display()),
                alloc,
            ))
        })?
        .to_path_buf();
    Ok((root, String::new()))
}

fn read_workspace_layout<'a>(
    anchor: &Path,
    start: &str,
    alloc: Alloc<'a>,
) -> Result<Units<'a>, BootstrapError<'a>> {
    let mut reader = Layout::new(start, alloc)
        .map_err(|err| BootstrapError::Layout(fmt_msg(format_args!("{err}"), alloc)))?
        .with_path_packages();
    for _ in 0..64 {
        let needs = match reader.pass() {
            Ok(LayoutPass::Done(units)) => return Ok(units),
            Ok(LayoutPass::Need(needs)) => needs,
            Err(err) => {
                return Err(BootstrapError::Layout(fmt_msg(format_args!("{err}"), alloc)));
            }
        };
        for need in needs.iter() {
            match need {
                Need::Manifest(rel) => {
                    let text = fs::read_to_string(anchor.join(rel.as_str())).ok();
                    reader.manifest(rel.as_str(), text.as_deref()).map_err(|err| {
                        BootstrapError::Layout(fmt_msg(
                            format_args!("{}: {err}", rel.as_str()),
                            alloc,
                        ))
                    })?;
                }
                Need::Listing(dir) => {
                    let listed: Option<Vec<(String, bool)>> =
                        fs::read_dir(anchor.join(dir.as_str())).ok().map(|rd| {
                            let mut entries: Vec<(String, bool)> = rd
                                .flatten()
                                .map(|e| {
                                    (
                                        e.file_name().to_string_lossy().into_owned(),
                                        e.file_type().is_ok_and(|t| t.is_dir()),
                                    )
                                })
                                .collect();
                            entries.sort();
                            entries
                        });
                    let entries: Option<Vec<LayoutEntry<'_>>> = listed.as_ref().map(|rows| {
                        rows.iter()
                            .map(|(name, is_dir)| LayoutEntry { name, is_dir: *is_dir })
                            .collect()
                    });
                    reader.listing(dir.as_str(), entries.as_deref());
                }
            }
        }
    }
    Err(BootstrapError::Layout(fmt_msg(
        format_args!("workspace layout did not converge within 64 passes"),
        alloc,
    )))
}

fn resolve_unit_graph<'l, 'b, 'a, R: Records<'b>>(
    res: &mut Resolution<'l, 'a>,
    sources: &mut StoreSources<'l, 'b, 'a, R>,
    lock: &Lock<'a>,
    alloc: Alloc<'a>,
) -> Result<blaze_unit_graph::UnitGraph<'a>, BootstrapError<'a>> {
    for _ in 0..64 {
        match res
            .pass()
            .map_err(|err| BootstrapError::UnitGraph(fmt_msg(format_args!("{err}"), alloc)))?
        {
            Pass::Done(graph) => return Ok(graph),
            Pass::Partial(partial) => {
                let names = format_missing_packages(lock, partial.missing(), alloc);
                return Err(BootstrapError::MissingManifests(names));
            }
            Pass::Need(needs) => {
                for &id in needs.iter() {
                    let pkg_opt = sources.package(id).ok();
                    res.package(id, pkg_opt).map_err(|err| {
                        BootstrapError::UnitGraph(fmt_msg(format_args!("{}", err), alloc))
                    })?;
                }
            }
        }
    }
    Err(BootstrapError::UnitGraph(fmt_msg(
        format_args!("unit graph resolution did not converge within 64 passes"),
        alloc,
    )))
}

fn offline_records_dirs(out_dir: Option<&str>) -> Vec<PathBuf> {
    let mut dirs = Vec::new();
    if let Some(out) = out_dir {
        dirs.push(Path::new(out).join("records"));
    }
    if let Ok(home) = std::env::var("BLAZE_HOME") {
        dirs.push(PathBuf::from(home).join("records"));
    }
    if let Ok(home) = std::env::var("HOME") {
        dirs.push(PathBuf::from(home).join(".blaze").join("records"));
    }
    dirs
}

fn resolve_sysroot_dir<'a>(
    explicit: Option<&str>,
    alloc: Alloc<'a>,
) -> Result<PathBuf, BootstrapError<'a>> {
    if let Some(dir) = explicit {
        return Ok(PathBuf::from(dir));
    }
    let home = std::env::var("HOME").map_err(|err| {
        BootstrapError::Toolchain(fmt_msg(
            format_args!("--sysroot was not specified and HOME is unavailable: {}", err),
            alloc,
        ))
    })?;
    Ok(PathBuf::from(home).join(blaze_paths::home::TOOLCHAIN))
}

struct OfflineRecords<'a> {
    dirs: Vec<PathBuf>,
    bump: Bump<'a>,
}

impl<'a> Records<'a> for OfflineRecords<'a> {
    fn record(&mut self, source: &SourceId<'_>) -> Option<&'a [u8]> {
        let hex_name = format!("{}", blaze_hex::Hex(&source.key().0));
        for dir in &self.dirs {
            let path = dir.join(&hex_name);
            if let Ok(bytes) = fs::read(path) {
                return Some(self.bump.alloc_slice_copy(&bytes));
            }
        }
        None
    }
}

struct DirShelf {
    root: PathBuf,
}

impl Shelf for DirShelf {
    type Error = io::Error;
    type Bytes = Vec<u8>;

    fn at(&self) -> ShelfAt {
        ShelfAt::Home
    }

    fn size(&mut self, name: &str) -> Result<Option<u64>, io::Error> {
        match fs::metadata(self.root.join(name)) {
            Ok(meta) => Ok(Some(meta.len())),
            Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(err) => Err(err),
        }
    }

    fn read(&mut self, name: &str, _size: u64) -> Result<Vec<u8>, io::Error> {
        fs::read(self.root.join(name))
    }
}

enum SourcePlace<'a> {
    Disk(PathBuf),
    Pack(PackView<'a>, String),
}

struct OfflineTexts<'a> {
    places: Vec<(String, SourcePlace<'a>)>,
    bump: Bump<'a>,
}

impl<'a> SourceTexts<'a> for OfflineTexts<'a> {
    fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
        let (prefix, place) = self.places.get(krate)?;
        let rest = path.strip_prefix(prefix.as_str())?;
        match place {
            SourcePlace::Disk(dir) => {
                let text = fs::read_to_string(dir.join(rest)).ok()?;
                Some(self.bump.alloc_str(&text))
            }
            SourcePlace::Pack(view, dir) => {
                let mut full = AString::with_capacity_in(dir.len() + rest.len(), self.bump.alloc());
                full.push_str(dir.as_str());
                full.push_str(rest);
                let file = view.read(full.as_str(), self.bump.alloc()).ok()??;
                match file.bytes {
                    FileBytes::Borrowed(bytes) => core::str::from_utf8(bytes).ok(),
                    FileBytes::Owned(owned) => {
                        let text = core::str::from_utf8(owned.as_slice()).ok()?;
                        Some(self.bump.alloc_str(text))
                    }
                }
            }
        }
    }
}

#[cfg(unix)]
fn mark_executable<'a>(path: &Path, alloc: Alloc<'a>) -> Result<(), BootstrapError<'a>> {
    use std::os::unix::fs::PermissionsExt as _;
    let mut perms = fs::metadata(path)
        .map_err(|err| {
            BootstrapError::Io(fmt_msg(
                format_args!("metadata {}: {err}", path.display()),
                alloc,
            ))
        })?
        .permissions();
    perms.set_mode(0o755);
    fs::set_permissions(path, perms).map_err(|err| {
        BootstrapError::Io(fmt_msg(
            format_args!("chmod 0755 {}: {err}", path.display()),
            alloc,
        ))
    })
}

#[cfg(not(unix))]
fn mark_executable<'a>(_path: &Path, _alloc: Alloc<'a>) -> Result<(), BootstrapError<'a>> {
    Ok(())
}

fn write_out(text: &str) -> io::Result<()> {
    let mut out = io::stdout().lock();
    out.write_all(text.as_bytes())
}

fn write_err(text: &str) -> io::Result<()> {
    let mut err = io::stderr().lock();
    err.write_all(text.as_bytes())
}
