//! Thin OS CLI driver for `blaze-bootstrap` over the `#![no_std]` core library.
//!
//! All compiler logic lives in `blaze_bootstrap` and the severed core crates. This binary only
//! handles host argv, filesystem reads/writes, offline shelf/pack file loading, executable
//! permissions, native JIT placement and process exit status.

#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(unsafe_code)]

#[expect(unsafe_code, reason = "host executable mappings, guest entry and lazy ABI dispatch")]
mod jit;
mod output;
#[expect(unsafe_code, reason = "scoped host threads for outlining, lowering, codegen and export")]
mod workers;

use core::cell::Cell;
use core::fmt;
use core::sync::atomic::{AtomicUsize, Ordering};
use std::collections::BTreeMap;
use std::fs;
use std::io::{self, Write as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use blaze_bootstrap::cache::{
    FnCacheKey, FnCacheStats, FnCodeCache, decode_cache_entry, encode_cache_entry,
};
use blaze_bootstrap::cli::{BuildArgs, CliAction, RunArgs, USAGE, parse_args, parse_changes};
use blaze_bootstrap::codegen::emit_and_link;
use blaze_bootstrap::error::{BootstrapError, fmt_msg};
use blaze_bootstrap::front::{CompiledProgram, compile_reachable};
use blaze_bootstrap::graph::{
    ExtraCrateEnvs, StageEnvTable, WorkspaceFs, bin_name_of, bootstrap_crates, build_ask, compute_cli_stage_envs,
    find_path_lock_id, format_closure, format_missing_packages, select_target_bin, topo_sort, unique_bin_owner,
};
use blaze_bootstrap::guarded::Buffer;
use blaze_bootstrap::scope::{crate_index_of_unit, resolve_workspace, verify_workspace_scopes};
use blaze_bootstrap::target::TargetSpec;
use blaze_manifest::layout::{Entry as LayoutEntry, Layout, Need, Pass as LayoutPass, Units};
use blaze_manifest::lock::Lock;
use blaze_own::{Alloc, Bump, DropWith, Heap, HeapArena, LinearGuard, cap};
use blaze_pack::{PackView, SourceId};
use blaze_scope::GuardedString;
use blaze_scope::crate_env::CrateEnv;
use blaze_scope::resolve::{Found, SourceTexts, Unread};
use blaze_scope::units::{Member, Origin};
use blaze_toolchain::shelf::{HOME_SHELF, ShelfAt, open_manifest, open_pack};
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
        CliAction::Build(args) => execute(&args, None, heap),
        CliAction::Run(args) => execute(&args.build, Some(&args), heap),
    }
}

fn execute(args: &BuildArgs<'_>, guest: Option<&RunArgs<'_>>, heap: &Heap) -> ExitCode {
    let arena = HeapArena::new();
    match drive(args, guest, &arena, heap) {
        Ok(code) => ExitCode::from(code as u8),
        Err(err) => {
            drop(write_err(&format!("blaze-bootstrap: {err}\n")));
            ExitCode::from(1)
        }
    }
}

fn drive<'a>(
    args: &BuildArgs<'_>, guest: Option<&RunArgs<'_>>, arena: &'a HeapArena, heap: &'a Heap,
) -> Result<i32, BootstrapError<'a>> {
    let bump = arena.bump();
    let alloc = bump.alloc();

    let host = TargetSpec::host_default();
    if guest.is_some() {
        if let Some(triple) = args.target.as_deref() {
            if triple != host.triple() {
                return Err(BootstrapError::Target(fmt_msg(
                    format_args!("run requires host target `{}`, got `{triple}`", host.triple()), alloc,
                )));
            }
        }
    }
    let changes = if let Some(path) = args.check_changes.as_ref() {
        let manifest = path.as_str();
        let text = fs::read_to_string(Path::new(manifest)).map_err(|err| {
            BootstrapError::Io(fmt_msg(format_args!("read --check-changes {manifest}: {err}"), alloc))
        })?;
        Some(parse_changes(manifest, text.as_str(), alloc)?)
    } else {
        None
    };
    let check_items = changes.as_deref().or(args.check_items.as_deref());

    // Read-only probes never emit functions or need a writable cache directory.
    let fn_cache = if args.print_closure || check_items.is_some() {
        None
    } else if let Some(dir) = args.cache_dir.as_deref() {
        Some(DiskFnCache::open(dir, alloc)?)
    } else if let Ok(dir) = std::env::var("BLAZE_BOOTSTRAP_CACHE") {
        if dir.as_str().is_empty() { None } else { Some(DiskFnCache::open(dir.as_str(), alloc)?) }
    } else {
        None
    };

    let target = match args.target.as_ref() {
        Some(triple) => TargetSpec::parse(triple.as_str(), alloc)?,
        None => host,
    };

    let (workspace_root, manifest_path) = resolve_manifest_root(args.manifest_path.as_deref(), alloc)?;

    // Stage 1: Sans-IO workspace manifest layout (`blaze-manifest`).
    let ws = read_workspace_layout(&workspace_root, alloc)?;
    // Compare native paths directly. A member's directory is already normalized
    // by Layout, and the workspace's own path need not be UTF-8.
    let member = if workspace_root.join("Cargo.toml") == manifest_path {
        None
    } else {
        let selected = ws.members.iter().find(|m| {
            workspace_root.join(m.dir.as_str()).join("Cargo.toml") == manifest_path
        }).ok_or_else(|| BootstrapError::Layout(fmt_msg(
            format_args!("{} is not a member of {}", manifest_path.display(), workspace_root.display()),
            alloc,
        )))?;
        Some(selected.name.as_str())
    };

    let package = args.package.as_deref().or(member);
    // The Stage-0 Rust subset has no Instant. Mark phase boundaries for the
    // host to timestamp, including the start of a phase that later fails.
    let trace = check_items.is_some() || (package == Some("blaze-cli") && !args.print_closure);
    let phase = |name: &str| -> Result<(), BootstrapError<'a>> {
        if trace {
            write_err(&format!("blaze-bootstrap: phase={name}\n"))
                .map_err(|err| BootstrapError::Io(fmt_msg(format_args!("stderr: {err}"), alloc)))?;
        }
        Ok(())
    };

    // Stage 2: Offline `Cargo.lock` + unit graph (`blaze-unit-graph`).
    phase("graph")?;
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

    let root_package = match package {
        Some(_) => package,
        None => args.bin.as_deref().and_then(|bin: &str| unique_bin_owner(&ws, bin)),
    };
    let ask: &'a blaze_unit_graph::Ask<'a> = bump.alloc_val(build_ask(&ws, lock, root_package, alloc)?);
    let target_desc: &'a blaze_unit_graph::TargetDesc<'a> = bump.alloc_val(target.target_desc(alloc));
    let host_desc: &'a blaze_unit_graph::TargetDesc<'a> = bump.alloc_val(host.target_desc(alloc));

    let mut res = Resolution::new(lock, target_desc, host_desc, ask, resolver, alloc);
    let mut members: Vec<Member<'a>> = Vec::new();
    let mut member_ids = vec![false; lock.packages.len()];

    for m in ws.members.iter().chain(ws.path_packages.iter()) {
        let id = find_path_lock_id(
            lock, m.name.as_str(), m.version.as_ref().map(|v| v.as_str()), alloc,
        )?;
        if member_ids[id.index()] {
            continue;
        }
        member_ids[id.index()] = true;
        let dir_str: &'a str = bump.alloc_str(m.dir.as_str());
        let member = Member::new(id, dir_str).map_err(|err| {
            BootstrapError::Units(fmt_msg(format_args!("{err}"), alloc))
        })?;
        members.push(member);
        let pkg = Package::from_member(m, alloc);
        res.member(id, pkg).map_err(|err| {
            BootstrapError::UnitGraph(fmt_msg(format_args!("{err}"), alloc))
        })?;
    }

    let out_dir = args.out_dir.as_deref();
    let folder = OfflineRecords { dirs: offline_records_dirs(out_dir), bump };
    let mut sources = StoreSources::new(lock, folder, PackView::open_source_put, alloc)
        .map_err(|err| BootstrapError::UnitGraph(fmt_msg(format_args!("{err}"), alloc)))?;

    let graph = resolve_unit_graph(&mut res, &mut sources, lock, alloc)?;
    let graph: &'a blaze_unit_graph::UnitGraph<'a> = bump.alloc_val(graph);

    let topo = topo_sort(graph, alloc)?;
    let selected_bin = select_target_bin(
        graph,
        package,
        args.bin.as_deref(),
        alloc,
    );

    if args.print_closure {
        let closure_text = format_closure(graph, &topo, selected_bin.ok(), target.triple(), alloc);
        return write_out(closure_text.as_str()).map(|()| 0)
            .map_err(|err| BootstrapError::Io(fmt_msg(format_args!("stdout: {err}"), alloc)));
    }

    let selected_unit = selected_bin?;
    let bin_name = bin_name_of(graph, selected_unit).ok_or_else(|| {
        BootstrapError::NoBinary(fmt_msg(
            format_args!("selected unit u{} is not a binary target", selected_unit.0),
            alloc,
        ))
    })?;

    // Stage 3: Offline sysroot toolchain shelf (`blaze-toolchain`) + `unit_crates`.
    phase("packs")?;
    let sysroot_dir = resolve_sysroot_dir(args.sysroot.as_deref(), alloc)?;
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

    let mut unit_crates_val = bootstrap_crates(graph, lock, &members, tc_view, target.triple(), bump)?;
    // The scope include resolver derives a member's workspace by stripping its directory
    // from the package folder. UnitCrates initially gives every package a numbered root.
    for c in unit_crates_val.crates.iter_mut() {
        if let blaze_expand::seen::SeenRoot::Member { dir } = c.seen {
            let relative = c.root.as_str().strip_prefix(c.shown_from.as_str()).ok_or_else(|| {
                BootstrapError::Units(fmt_msg(format_args!("invalid root for {}", c.name), alloc))
            })?;
            let mut base = GuardedString::from_str_in(c.seen.mount(), alloc);
            base.push_str("/");
            if !dir.is_empty() {
                base.push_str(dir);
                base.push_str("/");
            }
            let mut root = base.clone();
            root.push_str(relative);
            c.shown_from = base;
            c.root = root;
        }
    }
    let crates: &'a blaze_scope::units::UnitCrates<'a> = bump.alloc_val(unit_crates_val);

    let mut places: Vec<(String, SourcePlace<'a>)> = Vec::with_capacity(crates.crates.len());
    let mut envs: Vec<CrateEnv<'a>> = Vec::with_capacity(crates.crates.len());
    let mut cli_indices: Vec<usize> = Vec::new();
    let mut loaded_packs: BTreeMap<u32, PackView<'a>> = BTreeMap::new();
    for (index, c) in crates.crates.iter().enumerate() {
        let env = crates.env_of(index, graph, bump).map_err(|err| {
            BootstrapError::Units(fmt_msg(format_args!("environment of {}: {err}", c.name), alloc))
        })?;
        // UnitCrates has no lock entry for sysroot units. The verified toolchain manifest
        // supplies the package identity used by both file! and CARGO_PKG_*.
        let place = match c.origin {
            Origin::Toolchain { krate, .. } => {
                let row = tc_view.krate(krate);
                let base: &'a CrateEnv<'a> = bump.alloc_val(env);
                let mut facts = base.facts();
                facts.package = Some((row.name, row.version));
                envs.push(CrateEnv::of(facts, alloc).map_err(|err| {
                    BootstrapError::Toolchain(fmt_msg(format_args!("environment of {}: {err}", c.name), alloc))
                })?);
                let pack_view = if let Some(&cached) = loaded_packs.get(&krate) {
                    cached
                } else {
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
                envs.push(env);
                let pkg = graph.units[u.index()].package;
                match c.seen {
                    blaze_expand::seen::SeenRoot::Member { .. } => {
                        if graph.units[u.index()].name.as_str() == "blaze-cli" {
                            cli_indices.push(index);
                        }
                        SourcePlace::Disk(workspace_root.clone())
                    }
                    blaze_expand::seen::SeenRoot::Package | blaze_expand::seen::SeenRoot::Git { .. } => {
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
        let prefix = match &place {
            SourcePlace::Disk(_) => format!("{}/", c.seen.mount()),
            SourcePlace::Pack(_, _) => c.shown_from.as_str().to_owned(),
        };
        places.push((prefix, place));
    }

    // Supply build-script facts only to workspace units of the CLI package.
    let workspace = StageWorkspace { root: &workspace_root, bump };
    let vars: &'a [(&'a str, &'a str)] = if !cli_indices.is_empty()
        && workspace.file_exists("crates/blaze-cli/Cargo.toml")?
    {
        let table: StageEnvTable<'a> = compute_cli_stage_envs(&workspace, bump)?;
        table.vars
    } else {
        &[]
    };
    let extra_envs: ExtraCrateEnvs<'a> = ExtraCrateEnvs {
        cli_indices: bump.alloc_slice_copy(&cli_indices),
        vars,
    };

    // Stage 4: Offline name resolution + expansion (`blaze-scope`).
    phase("resolve")?;
    let texts = OfflineTexts {
        places, envs, bump, unread: Cell::new(None),
    };
    let jobs = workers::jobs();
    let runner = workers::BootstrapPar { heap, jobs };
    let resolved = resolve_workspace(crates, &texts, &runner, bump);
    texts.check_reads()?;
    let names: &'a blaze_scope::resolve::Names<'a> = bump.alloc_val(resolved?);
    let scope_summary = verify_workspace_scopes(names, crates, alloc)?;
    let bin_krate = crate_index_of_unit(crates, selected_unit, alloc)?;
    if let Some(run) = guest {
        phase("jit")?;
        let result = blaze_bootstrap::front::with_lazy_front(
            names, crates, &texts, &extra_envs, bin_krate, arena, heap, &runner,
            |entry, kind, front| {
                jit::run(
                    front, entry, kind, bin_name, run.args.as_slice(),
                    fn_cache.as_ref().map(|c| c as &dyn FnCodeCache), run.opt, trace, alloc,
                )
            },
        );
        texts.check_reads()?;
        return result;
    }

    // Stage 5: Front-end ZIR -> typeck -> AIR -> verified LIR (`blaze-zir`, `blaze-typeck`, `blaze-build`).
    phase(if changes.is_some() {
        "check-changes"
    } else if check_items.is_some() {
        "check-item"
    } else {
        "reachable"
    })?;
    let mut progress = |line: &str| {
        write_err(line).map_err(|err| BootstrapError::Io(fmt_msg(format_args!("stderr: {err}"), alloc)))
    };
    let compiled = compile_reachable(
        names, crates, &texts, &extra_envs, bin_krate, arena, check_items, heap, &runner, trace, &mut progress,
    );
    texts.check_reads()?;
    let Some(compiled) = compiled? else {
        return phase("done").map(|()| 0);
    };

    // Stage 6: Native codegen + standalone Mach-O/ELF linking (`blaze-emit`, `blaze-tier`, `blaze-export`).
    phase("emit")?;
    let CompiledProgram { mut world, emit } = compiled;
    let view = world.view().map_err(BootstrapError::World)?;
    let linked = emit_and_link(
        &view, &emit, bin_name, target, alloc, trace, &mut progress,
        heap, jobs, workers::run, &workers::BootstrapExportRunner { jobs },
        fn_cache.as_ref().map(|c| c as &dyn FnCodeCache),
    )?;

    // Stage 7: Write verified executable to `--out` or `<out_dir>/<bin_name>`.
    phase("write")?;
    let out_path = match args.out.as_ref() {
        Some(explicit) => PathBuf::from(explicit.as_str()),
        None => Path::new(out_dir.unwrap_or("target/blaze-bootstrap")).join(bin_name),
    };
    if let Some(parent) = out_path.parent().filter(|dir| !dir.as_os_str().is_empty()) {
        fs::create_dir_all(parent).map_err(|err| {
            BootstrapError::Io(fmt_msg(
                format_args!("create_dir_all {}: {err}", parent.display()),
                alloc,
            ))
        })?;
    }
    output::write_executable(&out_path, linked.bytes.as_slice()).map_err(|err| {
        BootstrapError::Io(fmt_msg(
            format_args!("write {}: {err}", out_path.display()),
            alloc,
        ))
    })?;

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
    phase("done").map(|()| 0)
}

struct StageWorkspace<'s, 'a> {
    root: &'s Path,
    bump: Bump<'a>,
}

impl<'a> WorkspaceFs<'a> for StageWorkspace<'_, 'a> {
    type Bytes = Vec<u8>;

    fn read_file(&self, path: &str) -> Result<Self::Bytes, BootstrapError<'a>> {
        let full: PathBuf = self.root.join(path);
        fs::read(&full).map_err(|err| BootstrapError::Io(fmt_msg(
            format_args!("stage input {}: {err}", full.display()), self.bump.alloc(),
        )))
    }

    fn file_exists(&self, path: &str) -> Result<bool, BootstrapError<'a>> {
        let full: PathBuf = self.root.join(path);
        present(&full, self.bump.alloc())
    }

    fn list_dir(&self, path: &str) -> Result<&'a [(&'a str, bool)], BootstrapError<'a>> {
        let full: PathBuf = self.root.join(path);
        let listing = fs::read_dir(&full).map_err(|err| BootstrapError::Io(fmt_msg(
            format_args!("stage directory {}: {err}", full.display()), self.bump.alloc(),
        )))?;
        let mut rows: Vec<(&'a str, bool)> = Vec::new();
        // Stage 0 exposes only the entries returned by the host's directory read.
        #[cfg(mblaze)]
        let listing = listing.flatten();
        for entry in listing {
            #[cfg(not(mblaze))]
            let entry = entry.map_err(|err| BootstrapError::Io(fmt_msg(
                format_args!("stage directory entry in {}: {err}", full.display()), self.bump.alloc(),
            )))?;
            let filename = entry.file_name();
            #[cfg(mblaze)]
            let name: String = filename.to_string_lossy().into_owned();
            #[cfg(mblaze)]
            let name = name.as_str();
            #[cfg(not(mblaze))]
            let name = filename.to_str().ok_or_else(|| BootstrapError::Io(fmt_msg(
                format_args!("non-UTF-8 stage input in {}: {filename:?}", full.display()), self.bump.alloc(),
            )))?;
            let kind = entry.file_type().map_err(|err| BootstrapError::Io(fmt_msg(
                format_args!("stage input {}: {err}", full.join(name).display()), self.bump.alloc(),
            )))?;
            #[cfg(not(mblaze))]
            if !kind.is_dir() && !kind.is_file() {
                return Err(BootstrapError::Io(fmt_msg(
                    format_args!("invalid stage input type: {}", full.join(name).display()), self.bump.alloc(),
                )));
            }
            rows.push((self.bump.alloc_str(name), kind.is_dir()));
        }
        Ok(self.bump.alloc_slice_copy(&rows))
    }
}

fn resolve_manifest_root<'a>(
    manifest_arg: Option<&str>,
    alloc: Alloc<'a>,
) -> Result<(PathBuf, PathBuf), BootstrapError<'a>> {
    let cwd = std::env::current_dir().map_err(|err| {
        BootstrapError::Io(fmt_msg(format_args!("current_dir: {err}"), alloc))
    })?;
    let manifest_path = match manifest_arg {
        Some(p) => {
            let pb = PathBuf::from(p);
            if pb.is_absolute() { pb } else { cwd.join(pb) }
        }
        None => cwd.join("Cargo.toml"),
    };
    let mut root = manifest_path
        .parent()
        .ok_or_else(|| {
            BootstrapError::Cli(fmt_msg(
                format_args!("manifest path `{}` has no parent directory", manifest_path.display()),
                alloc,
            ))
        })?
        .to_path_buf();
    // Anchor Layout at the offline lock even when invoked from a member.
    loop {
        if present(&root.join("Cargo.lock"), alloc)? && present(&root.join("Cargo.toml"), alloc)? {
            return Ok((root, manifest_path));
        }
        let Some(parent) = root.parent() else { break };
        root = parent.to_path_buf();
    }
    Err(BootstrapError::Lock(fmt_msg(
        format_args!("no Cargo.lock beside {} or in an enclosing workspace", manifest_path.display()),
        alloc,
    )))
}

fn present<'a>(path: &Path, alloc: Alloc<'a>) -> Result<bool, BootstrapError<'a>> {
    match fs::metadata(path) {
        Ok(_) => Ok(true),
        Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(false),
        Err(err) => Err(BootstrapError::Io(fmt_msg(format_args!("{}: {err}", path.display()), alloc))),
    }
}

fn read_workspace_layout<'a>(
    anchor: &Path,
    alloc: Alloc<'a>,
) -> Result<Units<'a>, BootstrapError<'a>> {
    let mut reader = Layout::new("", alloc)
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
                    let path = anchor.join(rel.as_str());
                    let text = match fs::read_to_string(&path) {
                        Ok(text) => Some(text),
                        Err(err) if err.kind() == io::ErrorKind::NotFound => None,
                        Err(err) => return Err(BootstrapError::Io(fmt_msg(
                            format_args!("{}: {err}", path.display()), alloc,
                        ))),
                    };
                    reader.manifest(rel.as_str(), text.as_deref()).map_err(|err| {
                        BootstrapError::Layout(fmt_msg(
                            format_args!("{}: {err}", rel.as_str()),
                            alloc,
                        ))
                    })?;
                }
                Need::Listing(dir) => {
                    let path = anchor.join(dir.as_str());
                    let listing = match fs::read_dir(&path) {
                        Ok(listing) => listing,
                        Err(err) if err.kind() == io::ErrorKind::NotFound => {
                            reader.listing(dir.as_str(), None);
                            continue;
                        }
                        Err(err) => return Err(BootstrapError::Io(fmt_msg(
                            format_args!("{}: {err}", path.display()), alloc,
                        ))),
                    };
                    let mut rows: Vec<(String, bool)> = Vec::new();
                    // mblaze exposes only flatten() on ReadDir, losing per-entry errors.
                    for entry in listing.flatten() {
                        let name = entry.file_name().to_string_lossy().into_owned();
                        let kind = entry.file_type().map_err(|err| BootstrapError::Io(fmt_msg(
                            format_args!("{}: {err}", path.join(name.as_str()).display()), alloc,
                        )))?;
                        rows.push((name, kind.is_dir()));
                    }
                    let entries: Vec<LayoutEntry<'_>> = rows.iter()
                        .map(|(name, is_dir)| LayoutEntry { name, is_dir: *is_dir })
                        .collect();
                    reader.listing(dir.as_str(), Some(&entries));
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
    Ok(PathBuf::from(home).join(HOME_SHELF))
}

struct DiskFnCache {
    // The CLI supplies UTF-8. Keep a trailing separator so the first two
    // hex digits after this prefix are always the shard directory.
    root: String,
    hits: AtomicUsize,
    misses: AtomicUsize,
    stores: AtomicUsize,
    corrupt: AtomicUsize,
}

impl DiskFnCache {
    fn open<'a>(dir: &str, alloc: Alloc<'a>) -> Result<Self, BootstrapError<'a>> {
        fs::create_dir_all(dir).map_err(|err| {
            BootstrapError::Io(fmt_msg(format_args!("create function cache {dir}: {err}"), alloc))
        })?;
        let mut root = dir.to_owned();
        if !dir.is_empty() && !dir.ends_with("/") {
            root.push_str("/");
        }
        Ok(Self {
            root,
            hits: AtomicUsize::new(0),
            misses: AtomicUsize::new(0),
            stores: AtomicUsize::new(0),
            corrupt: AtomicUsize::new(0),
        })
    }

    // Stage-0 PathBuf::join and parent allocate in the host's unsynchronized
    // process-lifetime path list. Keep all per-request storage local instead.
    fn path(&self, key: &FnCacheKey) -> String {
        let bytes = key.to_hex();
        let hex = core::str::from_utf8(&bytes).expect("lowercase hex is ASCII");
        format!("{}{}/{hex}.bzfn", self.root.as_str(), &hex[..2])
    }

    #[cfg(not(mblaze))]
    fn publish(&self, path: &str, frame: &[u8]) -> io::Result<()> {
        // Exclusive creation keeps a stale file from an earlier process with a
        // recycled PID from being overwritten. Only unlink files we created.
        static TMP_SEQ: AtomicUsize = AtomicUsize::new(0);
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp = Path::new(path).with_extension(format!("tmp.{}.{seq}", std::process::id()));
        let mut file = fs::File::create_new(&tmp)?;
        let written = file.write_all(frame);
        drop(file);
        let result = written.and_then(|()| fs::rename(&tmp, path));
        if result.is_err() {
            drop(fs::remove_file(&tmp));
        }
        result
    }

    #[cfg(mblaze)]
    fn publish(&self, path: &str, frame: &[u8]) -> io::Result<()> {
        // Stage 0 lacks rename. Readers verify the complete frame before use,
        // so a racing read or interrupted write can only cost a cache miss.
        fs::write(path, frame)
    }
}

impl FnCodeCache for DiskFnCache {
    fn get<'a>(&self, key: &FnCacheKey, alloc: Alloc<'a>) -> Option<Buffer<'a, u8>> {
        let path = self.path(key);
        if let Ok(raw) = fs::read(path.as_str()) {
            if let Some(record) = decode_cache_entry(key, &raw, alloc) {
                self.hits.fetch_add(1, Ordering::Relaxed);
                return Some(record);
            }
            self.corrupt.fetch_add(1, Ordering::Relaxed);
        }
        self.misses.fetch_add(1, Ordering::Relaxed);
        None
    }

    fn put(&self, key: &FnCacheKey, record_bytes: &[u8]) {
        let path = self.path(key);
        let shard = &path.as_str()[..self.root.len() + 2];
        let arena = HeapArena::with_chunk(0);
        let frame = encode_cache_entry(key, record_bytes, arena.alloc());
        let result = match fs::create_dir_all(shard) {
            Ok(()) => self.publish(path.as_str(), frame.as_slice()),
            Err(err) => Err(err),
        };
        match result {
            Ok(()) => {
                self.stores.fetch_add(1, Ordering::Relaxed);
            }
            Err(err) => {
                drop(write_err(&format!("blaze-bootstrap: cache write {path}: {err}\n")));
            }
        }
    }

    fn stats(&self) -> FnCacheStats {
        FnCacheStats {
            hits: self.hits.load(Ordering::Relaxed),
            misses: self.misses.load(Ordering::Relaxed),
            stores: self.stores.load(Ordering::Relaxed),
            corrupt: self.corrupt.load(Ordering::Relaxed),
        }
    }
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

// Give the Display object a sized, arena-backed payload even when the message is a slice.
struct ReadFailure<'a> {
    message: &'a str,
}

impl fmt::Display for ReadFailure<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.message)
    }
}

struct OfflineTexts<'a> {
    places: Vec<(String, SourcePlace<'a>)>,
    envs: Vec<CrateEnv<'a>>,
    // Item expansion still asks for Option. Keep the original I/O error for the driver.
    unread: Cell<Option<Unread<'a>>>,
    bump: Bump<'a>,
}

impl<'a> OfflineTexts<'a> {
    fn check_reads(&self) -> Result<(), BootstrapError<'a>> {
        if let Some(err) = self.unread.get() {
            return Err(BootstrapError::Io(fmt_msg(format_args!("{err}"), self.bump.alloc())));
        }
        Ok(())
    }

    fn unread(&self, path: &str, why: String) -> Unread<'a> {
        let failure = ReadFailure { message: self.bump.alloc_str(&why) };
        let cause = Unread {
            path: self.bump.alloc_str(path),
            why: self.bump.alloc_val(failure),
        };
        if self.unread.get().is_none() {
            self.unread.set(Some(cause));
        }
        cause
    }
}

impl<'a> SourceTexts<'a> for OfflineTexts<'a> {
    fn crate_env(&self, krate: usize) -> Option<&CrateEnv<'a>> {
        self.envs.get(krate)
    }

    fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
        match self.source(krate, path) {
            Found::Known(text) => Some(text),
            Found::Absent | Found::Unknown(_) => None,
        }
    }

    fn read_data(&self, krate: usize, from: &str, path: &str) -> Option<&'a [u8]> {
        match self.source_data(krate, from, path) {
            Found::Known(bytes) => Some(bytes),
            Found::Absent | Found::Unknown(_) => None,
        }
    }

    fn source(&self, krate: usize, path: &str) -> Found<&'a str, Unread<'a>> {
        match self.source_data(krate, path, path) {
            Found::Known(bytes) => match core::str::from_utf8(bytes) {
                Ok(text) => Found::Known(text),
                Err(err) => Found::Unknown(self.unread(path, format!("invalid UTF-8 at byte {}", err.valid_up_to()))),
            },
            Found::Absent => Found::Absent,
            Found::Unknown(err) => Found::Unknown(err),
        }
    }

    fn source_data(&self, krate: usize, _from: &str, path: &str) -> Found<&'a [u8], Unread<'a>> {
        let Some((prefix, place)) = self.places.get(krate) else {
            return Found::Unknown(self.unread(path, format!("no offline source for crate {krate}")));
        };
        let Some(rest) = path.strip_prefix(prefix.as_str()) else {
            return Found::Absent;
        };
        if !blaze_expand::is_root_relative(rest) {
            return Found::Unknown(self.unread(path, String::from("invalid offline source path")));
        }
        match place {
            SourcePlace::Disk(dir) => match fs::read(dir.join(rest)) {
                Ok(bytes) => Found::Known(self.bump.alloc_slice_copy(&bytes)),
                Err(err) if err.kind() == io::ErrorKind::NotFound => Found::Absent,
                Err(err) => Found::Unknown(self.unread(path, format!("{err}"))),
            },
            SourcePlace::Pack(view, dir) => {
                let alloc = self.bump.alloc();
                let mut full = LinearGuard::new(
                    with alloc = alloc { cap::String::with_capacity(dir.len() + rest.len()) },
                    move |s| s.drop_with(alloc),
                );
                with alloc = alloc {
                    full.push_str(dir.as_str());
                    full.push_str(rest);
                }
                match view.read_bump(full.as_str(), self.bump) {
                    Ok(Some(bytes)) => Found::Known(bytes),
                    Ok(None) => Found::Absent,
                    Err(err) => Found::Unknown(self.unread(path, format!("{err:?}"))),
                }
            }
        }
    }
}

fn write_out(text: &str) -> io::Result<()> {
    let mut out = io::stdout().lock();
    out.write_all(text.as_bytes())
}

fn write_err(text: &str) -> io::Result<()> {
    let mut err = io::stderr().lock();
    err.write_all(text.as_bytes())
}

#[cfg(all(test, not(mblaze)))]
mod run_tests {
    use super::*;

    #[test]
    fn run_rejects_cross_target_before_opening_the_manifest() {
        let heap = Heap::process();
        let arena = HeapArena::new();
        let host = TargetSpec::host_default();
        let other = match host {
            TargetSpec::MacosArm64 => TargetSpec::LinuxArm64,
            TargetSpec::LinuxArm64 | TargetSpec::LinuxX86_64 => TargetSpec::MacosArm64,
        };
        let CliAction::Run(command) = parse_args(&[
            "run", "--manifest-path", "nonexistent/Cargo.toml", "--target", other.triple(),
        ], heap.alloc()).unwrap() else { panic!("expected run") };
        let result = drive(&command.build, Some(&command), &arena, heap);
        assert!(matches!(result, Err(BootstrapError::Target(msg)) if msg.contains(host.triple())));
    }

    struct Workspace(PathBuf);

    impl Drop for Workspace {
        fn drop(&mut self) {
            fs::remove_dir_all(&self.0).expect("remove the private JIT test workspace");
        }
    }

    #[test]
    fn lazy_run_reuses_disk_records_and_skips_the_cold_branch() {
        let root = std::env::temp_dir().join(format!("bootstrap-jit-{}", std::process::id()));
        fs::create_dir(&root).unwrap();
        let workspace = Workspace(root);
        let root = &workspace.0;
        let manifest = root.join("Cargo.toml");
        let cache = root.join("cache");
        fs::create_dir(root.join("src")).unwrap();
        fs::write(&manifest, r#"[package]
name = "seed"
version = "0.1.0"
edition = "2021"
"#).unwrap();
        fs::write(root.join("Cargo.lock"), r#"version = 3

[[package]]
name = "seed"
version = "0.1.0"
"#).unwrap();
        fs::write(root.join("src/main.rs"), r#"
#![no_std]
#![no_main]
extern "C" { fn strlen(text: *const u8) -> usize; }
static OFFSET: i32 = 18;
fn leaf_fn(x: i32) -> i32 { x + OFFSET }
fn used_fn(x: i32, scale: f64) -> i32 {
    if scale == 4.5 { leaf_fn(x) } else { 0 }
}
fn never_called_fn() -> i32 { -1 }
#[no_mangle]
pub extern "C" fn main(argc: i32, argv: *const *const u8) -> i32 {
    if argc != 2 { return never_called_fn(); }
    // SAFETY: the runner supplies a NUL-terminated argv[0] for the duration of main.
    let len = unsafe { strlen(*argv) };
    used_fn(argc, 4.5) + used_fn(len as i32, 4.5)
}
"#).unwrap();
        let heap = Heap::process();
        let CliAction::Run(command) = parse_args(&[
            "run", "--manifest-path", manifest.to_str().unwrap(), "-p", "seed",
            "--bin", "seed", "--cache-dir", cache.to_str().unwrap(), "--", "--guest",
        ], heap.alloc()).unwrap() else { panic!("expected run") };

        for hits in [0, 3] {
            let arena = HeapArena::new();
            let code = drive(&command.build, Some(&command), &arena, heap).unwrap();
            assert_eq!(code, 42);
            let stats = jit::last_stats();
            // main, used_fn, leaf_fn and the cold branch each have a stub.
            // The second calls to used_fn and leaf_fn bypass the resolver.
            assert!(stats.stub_allocs >= 4);
            assert_eq!(stats.compiled_fns, 3);
            assert_eq!(stats.resolutions, 3);
            assert_eq!(stats.cache_hits, hits);
            assert_eq!(stats.cache_misses, 3 - hits);
        }
    }
}
