//! Thin OS CLI driver for `blaze-bootstrap` over the `#![no_std]` core library.
//!
//! All compiler logic lives in `blaze_bootstrap` and the severed core crates. This binary only
//! handles host argv, filesystem reads/writes, offline shelf/pack file loading, executable
//! permissions, native JIT placement and process exit status.

#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(unsafe_code)]

#[cfg(not(target_os = "windows"))]
#[expect(unsafe_code, reason = "host executable mappings, guest entry and lazy ABI dispatch")]
mod jit;
#[cfg(all(mblaze, not(target_os = "windows")))]
use jit as capture_host;
#[cfg(all(mblaze, target_os = "windows"))]
#[expect(unsafe_code, reason = "Stage 0 host file attributes and environment presence")]
mod capture_host {
    // Use the narrow strings used by the Stage 0 host for both reads.
    // Its C headers supply the declarations and the Win32 calling convention.
    unsafe extern "C" {
        fn GetFileAttributesA(path: *const ()) -> u32;
        fn mb_os_getenv(name: *const ()) -> *const ();
    }

    fn terminated(text: &str) -> Result<Vec<u8>, &'static str> {
        if text.contains('\0') {
            return Err("NUL in host input");
        }
        let mut bytes = text.as_bytes().to_vec();
        bytes.push(0);
        Ok(bytes)
    }

    pub(super) fn environment_absent(name: &str) -> Result<bool, &'static str> {
        let key = terminated(name)?;
        // SAFETY: key is NUL-terminated and lives through the call. Only test
        // for presence in the same CRT environment read by mb_host_var.
        Ok(unsafe { mb_os_getenv(key.as_ptr() as *const ()).is_null() })
    }

    pub(super) fn stage_is_directory(path: &str) -> Result<bool, &'static str> {
        const DIRECTORY: u32 = 0x10;
        const DEVICE: u32 = 0x40;
        const REPARSE_POINT: u32 = 0x400;
        let name = terminated(path)?;
        // SAFETY: name is NUL-terminated and lives through the call. Query
        // attributes before opening the input so directory links are refused.
        let attrs = unsafe { GetFileAttributesA(name.as_ptr() as *const ()) };
        if attrs == u32::MAX {
            return Err("cannot read file attributes");
        }
        if attrs & (DEVICE | REPARSE_POINT) != 0 {
            return Err("refusing links and special files");
        }
        Ok(attrs & DIRECTORY != 0)
    }
}
mod output;
#[expect(unsafe_code, reason = "scoped host threads for outlining, lowering, codegen and export")]
mod workers;

use core::cell::Cell;
use core::fmt;
use core::sync::atomic::{AtomicUsize, Ordering};
use std::fs;
use std::io;
#[cfg(not(mblaze))]
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use blaze_bootstrap::cache::{
    FnCacheKey, FnCacheStats, FnCodeCache, decode_cache_entry, encode_cache_entry,
};
use blaze_bootstrap::cli::{BuildArgs, CliAction, RunArgs, USAGE, parse_args, parse_changes};
use blaze_bootstrap::codegen::emit_and_link;
use blaze_bootstrap::error::{BootstrapError, fmt_msg};
use blaze_bootstrap::front::compile_reachable;
use blaze_bootstrap::graph::{
    ExtraCrateEnvs, StageEnvTable, WorkspaceFs, bin_name_of, bootstrap_crates, build_ask, compute_cli_stage_envs,
    find_path_lock_id, format_closure, format_missing_packages, join_script, script_directory,
    select_target_bin, topo_sort, unique_bin_owner, unit_kind_label,
};
use blaze_bootstrap::guarded::Buffer;
use blaze_bootstrap::len64;
use blaze_bootstrap::scope::{crate_index_of_unit, resolve_workspace, verify_workspace_scopes};
use blaze_bootstrap::target::TargetSpec;
use blaze_ids::{ContentId, Hasher};
use blaze_manifest::layout::{Entry as LayoutEntry, Layout, Need, Pass as LayoutPass, Units};
use blaze_manifest::lock::Lock;
use blaze_own::blaze_int::idx as index;
use blaze_own::{Alloc, Bump, DropWith, Heap, HeapArena, LinearGuard, cap};
use blaze_pack::{Mode, PackView, SourceId};
use blaze_scope::GuardedString;
use blaze_scope::crate_env::CrateEnv;
use blaze_scope::resolve::{Found, SourceTexts, Unread};
use blaze_scope::units::{Member, Origin};
use blaze_toolchain::shelf::{HOME_SHELF, ShelfAt, open_manifest, open_pack};
use blaze_toolchain::{PINNED, Shelf, ToolchainView};
use blaze_unit_graph::{Package, Pass, Records, Resolution, Resolver, SourceError, StoreSources, UnitId};

fn main() -> ExitCode {
    let heap = Heap::process();
    let alloc = heap.alloc();

    // Stage 0 exposes only UTF-8 arguments. Native args() panics on raw OS bytes.
    #[cfg(mblaze)]
    let raw_args = {
        let mut args: Buffer<'_, String> = Buffer::new_in(alloc);
        for arg in std::env::args().skip(1) {
            args.push(arg);
        }
        args
    };
    #[cfg(not(mblaze))]
    let raw_args = {
        let mut args: Buffer<'_, String> = Buffer::new_in(alloc);
        for arg in std::env::args_os().skip(1) {
            let Ok(text) = arg.into_string() else {
                drop(write_err("blaze-bootstrap: expected UTF-8 arguments\n"));
                return ExitCode::from(2);
            };
            args.push(text);
        }
        args
    };
    let mut arg_refs: Buffer<'_, &str> = Buffer::with_capacity_in(raw_args.len(), alloc);
    for arg in raw_args.iter() {
        arg_refs.push(arg.as_str());
    }

    let action = match parse_args(arg_refs.as_slice(), alloc) {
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
        // A guest main returns i32. Unix exposes the low byte as its process status.
        Ok(code) => {
            let [status, ..] = code.to_le_bytes();
            ExitCode::from(status)
        }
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
        if TargetSpec::host().is_none() {
            return Err(BootstrapError::Target(fmt_msg(
                format_args!("run requires a supported native host, cannot execute the default {} target", host.triple()),
                alloc,
            )));
        }
        if let Some(triple) = args.target.as_deref() {
            if triple != host.triple() {
                return Err(BootstrapError::Target(fmt_msg(
                    format_args!("run requires host target `{}`, got `{triple}`", host.triple()), alloc,
                )));
            }
        }
    }
    // The bootstrap runner relies on POSIX executable mappings and pthread TLS.
    // Windows JIT execution lives in the Stage 2 CLI and its separate launcher.
    #[cfg(target_os = "windows")]
    if guest.is_some() {
        return Err(BootstrapError::Target(fmt_msg(
            format_args!("blaze-bootstrap run is unavailable on Windows. Use blaze-bootstrap build or the Stage 2 blaze run command."),
            alloc,
        )));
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

    // Probes validate the same package tree without opening the cache.
    let cache_dir: Option<&str> = if let Some(dir) = args.cache_dir.as_deref() {
        Some(dir)
    } else if let Ok(dir) = std::env::var("BLAZE_BOOTSTRAP_CACHE") {
        if dir.as_str().is_empty() { None } else { Some(bump.alloc_str(dir.as_str())) }
    } else {
        None
    };
    let disk_cache = if args.print_closure || check_items.is_some() {
        None
    } else if let Some(dir) = cache_dir {
        Some(DiskFnCache::open(dir, alloc)?)
    } else {
        None
    };
    let fn_cache = match disk_cache.as_ref() {
        Some(disk) => {
            let cache: &dyn FnCodeCache = disk;
            Some(cache)
        }
        None => None,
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
    let selected_manifest = |path: PathBuf| {
        // Stage 0 exposes UTF-8 text only. Keep the root and literal ".." components.
        #[cfg(mblaze)]
        {
            let candidate = path.as_os_str();
            let requested = manifest_path.as_os_str();
            if candidate.starts_with("/") != requested.starts_with("/") {
                return false;
            }
            let mut parts: Buffer<'_, &str> = Buffer::new_in(alloc);
            for part in requested.split('/') {
                if !part.is_empty() && part != "." {
                    parts.push(part);
                }
            }
            let mut index = 0;
            for part in candidate.split('/') {
                if !part.is_empty() && part != "." {
                    if parts.get(index) != Some(&part) {
                        return false;
                    }
                    index += 1;
                }
            }
            index == parts.len()
        }
        #[cfg(not(mblaze))]
        { path == manifest_path }
    };
    let member = if selected_manifest(workspace_root.join("Cargo.toml")) {
        None
    } else {
        let selected = ws.members.iter().find(|m| {
            selected_manifest(workspace_root.join(m.dir.as_str()).join("Cargo.toml"))
        }).ok_or_else(|| BootstrapError::Layout(fmt_msg(
            format_args!("{} is not a member of {}", manifest_path.display(), workspace_root.display()),
            alloc,
        )))?;
        Some(selected.name.as_str())
    };

    let package = args.package.as_deref().or(member);
    // The Stage-0 Rust subset has no Instant. Mark phase boundaries for the
    // host to timestamp, including the start of a phase that later fails.
    let trace = check_items.is_some() || fn_cache.is_some() || (package == Some("blaze-cli") && !args.print_closure);
    let phase = |name: &str| -> Result<(), BootstrapError<'a>> {
        if trace {
            write_err(&format!(
                "blaze-bootstrap: phase={name}\nblaze-bootstrap: arena_used_bytes={} arena_held_bytes={}\n",
                arena.used(), arena.held(),
            ))
            .map_err(|err| BootstrapError::Io(fmt_msg(format_args!("stderr: {err}"), alloc)))?;
        }
        Ok(())
    };

    // Stage 2: Offline `Cargo.lock` + unit graph (`blaze-unit-graph`).
    phase("graph")?;
    let lock_path = workspace_root.join("Cargo.lock");
    let lock_raw = stage_bytes(&lock_path).map_err(|err| {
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

    let root_package = if let (None, Some(bin)) = (package, args.bin.as_deref()) {
        Some(unique_bin_owner(&ws, bin, alloc)?)
    } else {
        package
    };
    let ask: &'a blaze_unit_graph::Ask<'a> = bump.alloc_val(build_ask(&ws, lock, root_package, alloc)?);
    let target_desc: &'a blaze_unit_graph::TargetDesc<'a> = bump.alloc_val(target.target_desc(alloc));
    let host_desc: &'a blaze_unit_graph::TargetDesc<'a> = bump.alloc_val(host.target_desc(alloc));

    let mut res = Resolution::new(lock, target_desc, host_desc, ask, resolver, alloc);
    let mut members: Buffer<'a, Member<'a>> = Buffer::new_in(alloc);
    let mut member_dirs = LinearGuard::new(
        with alloc = alloc { cap::Vec::<Option<&'a str>>::from_elem(None, lock.packages.len()) },
        |v| v.drop_in_bump(),
    );

    for m in ws.members.iter().chain(ws.path_packages.iter()) {
        let id = find_path_lock_id(
            lock, m.name.as_str(), m.version.as_ref().map(|v| v.as_str()), alloc,
        )?;
        let member_dir = member_dirs.get_mut(id.index()).ok_or_else(|| BootstrapError::UnitGraph(fmt_msg(
            format_args!("{}: unknown lock package {}", m.name.as_str(), id.index()), alloc,
        )))?;
        if member_dir.is_some() {
            continue;
        }
        let dir_str: &'a str = bump.alloc_str(m.dir.as_str());
        *member_dir = Some(dir_str);
        let member = Member::new(id, dir_str).map_err(|err| {
            BootstrapError::Units(fmt_msg(format_args!("{err}"), alloc))
        })?;
        members.push(member);
        let mut pkg = Package::from_member(m, alloc);
        // Filter before Resolution assigns UnitIds. A sibling binary must never
        // become a root for pack loading, module discovery or scope validation.
        if let Some(wanted) = args.bin.as_deref() {
            pkg.bins.retain(|bin| bin.name.as_str() == wanted);
        }
        res.member(id, pkg).map_err(|err| {
            BootstrapError::UnitGraph(fmt_msg(format_args!("{err}"), alloc))
        })?;
    }

    let out_dir = args.out_dir.as_deref();
    let folder = OfflineRecords { dirs: offline_records_dirs(out_dir, alloc), bump, unread: None };
    let mut sources = StoreSources::new(lock, folder, PackView::open_source_put, alloc)
        .map_err(|err| BootstrapError::UnitGraph(fmt_msg(format_args!("{err}"), alloc)))?;

    let graph = resolve_unit_graph(&mut res, &mut sources, lock, alloc)?;
    let graph: &'a blaze_unit_graph::UnitGraph<'a> = bump.alloc_val(graph);

    // Topological sorting validates every dependency and script endpoint.
    // Check package IDs before indexing the lock and per-package input tables.
    let topo = topo_sort(graph, alloc)?;
    for unit in graph.units.iter() {
        if unit.package.index() >= member_dirs.len() {
            return Err(BootstrapError::UnitGraph(fmt_msg(
                format_args!("{}: unknown lock package {}", unit.name.as_str(), unit.package.index()), alloc,
            )));
        }
    }
    let selected_bin = select_target_bin(
        graph,
        root_package,
        args.bin.as_deref(),
        alloc,
    );

    if args.print_closure {
        // An unqualified closure may describe a library or several binaries.
        let marker = if args.bin.is_some() {
            Some(selected_bin?)
        } else {
            match selected_bin {
                Ok(id) => Some(id),
                Err(BootstrapError::NoBinary(_)) => None,
                Err(err) => return Err(err),
            }
        };
        let closure_text = format_closure(graph, lock, &topo, marker, target.triple(), alloc)?;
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
    let mut installed: Option<(ToolchainView<'a>, DirShelf)> = None;
    let mut unit_crates_val = if args.no_sysroot {
        blaze_scope::units::freestanding_units(graph, lock, members.as_slice(), alloc)
            .map_err(|err| BootstrapError::Units(fmt_msg(format_args!("{err}"), alloc)))?
    } else {
        let root = resolve_sysroot_dir(args.sysroot.as_deref(), alloc)?;
        let mut shelf = DirShelf { root };
        let raw = open_manifest(&mut shelf, PINNED).map_err(|err| {
            BootstrapError::Toolchain(fmt_msg(
                format_args!("offline sysroot at {}: {err}", shelf.root.display()),
                alloc,
            ))
        })?;
        let bytes: &'a [u8] = bump.alloc_slice_copy(&raw);
        let view = ToolchainView::open(bytes, PINNED).map_err(|err| {
            BootstrapError::Toolchain(fmt_msg(format_args!("{err}"), alloc))
        })?;
        installed = Some((view, shelf));
        bootstrap_crates(graph, lock, members.as_slice(), view, target.triple(), bump)?
    };
    // The scope include resolver derives a member's workspace by stripping its directory
    // from the package folder. UnitCrates initially gives every package a numbered root.
    let workspace = StageWorkspace { root: &workspace_root, bump };
    let mut cli: Option<StageEnvTable<'a>> = None;
    let empty: &'a [(&'a str, &'a str)] = &[];
    let mut vars = LinearGuard::new(
        with alloc = alloc { cap::Vec::<&'a [(&'a str, &'a str)]>::from_elem(empty, unit_crates_val.crates.len()) },
        |v| v.drop_in_bump(),
    );
    let mut generated: Buffer<'a, Option<(String, Generated<'a>)>> =
        Buffer::from_elem_in(None, unit_crates_val.crates.len(), alloc);
    let mut captures = LinearGuard::new(
        cap::BTreeMap::<(String, ContentId), Capture<'a>>::new(), |m| m.drop_in_bump(),
    );
    let build_root = Path::new(out_dir.unwrap_or("target/blaze-bootstrap"));
    let out_path = match args.out.as_ref() {
        Some(explicit) => PathBuf::from(explicit.as_str()),
        None if target == TargetSpec::WindowsArm64 => build_root.join(format!("{bin_name}.exe")),
        None => build_root.join(bin_name),
    };
    let inputs = script_inputs(
        graph, &topo, lock, member_dirs.as_slice(), &workspace, build_root, &out_path, cache_dir, &mut sources,
    )?;
    for (index, vars_slot) in vars.iter_mut().enumerate() {
        let macro_side = unit_crates_val.macro_side(index);
        let c = unit_crates_val.crates.get_mut(index).ok_or_else(|| BootstrapError::Units(fmt_msg(
            format_args!("no crate for environment {index}"), alloc,
        )))?;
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
        let Origin::Unit(u) = c.origin else { continue };
        let unit = graph_unit(graph, u, alloc)?;
        let Some(script) = unit.build_script else { continue };
        if unit.name.as_str() == "blaze-cli"
            && matches!(c.seen, blaze_expand::seen::SeenRoot::Member { dir: "crates/blaze-cli" })
        {
            *vars_slot = if let Some(table) = cli.as_ref() {
                table.vars
            } else {
                let table = compute_cli_stage_envs(&workspace, bump)?;
                let values = table.vars;
                cli = Some(table);
                values
            };
        } else {
            let native = if macro_side { None } else if unit.for_host { Some(host) } else { Some(target) };
            let triple = match native {
                Some(spec) => spec.triple(),
                None => blaze_scope::units::MACRO_TARGET,
            };
            let script_key = inputs.get(script.index()).copied().flatten().ok_or_else(|| BootstrapError::Units(fmt_msg(
                format_args!("{}: missing script dependency digest", c.name), alloc,
            )))?;
            let dir = script_directory(unit, graph_unit(graph, script, alloc)?, lock, triple, alloc)?;
            let locator = (dir.as_str().to_owned(), script_key.digest);
            let capture = if let Some(&stored) = captures.get(&locator) {
                stored
            } else {
                let stored = read_capture(build_root, dir.as_str(), script_key, bump)?;
                with alloc = alloc { captures.insert(locator, stored); }
                stored
            };
            *vars_slot = join_script(c, capture.output, capture.digest, native, bump)?;
            let mount = format!("{}{}/", c.shown_from.as_str(), blaze_bootstrap::graph::OUT_MOUNT);
            let slot = generated.get_mut(index).ok_or_else(|| BootstrapError::Units(fmt_msg(
                format_args!("{}: missing generated source slot", c.name), alloc,
            )))?;
            *slot = Some((mount, capture.files));
        }
        unit_crates_val.build_scripts = unit_crates_val.build_scripts.checked_sub(1).ok_or_else(|| {
            BootstrapError::Units(fmt_msg(format_args!("{}: uncounted build script", c.name), alloc))
        })?;
    }
    let extra_envs = ExtraCrateEnvs { by_crate: bump.alloc_slice_copy(vars.as_slice()) };
    let crates: &'a blaze_scope::units::UnitCrates<'a> = bump.alloc_val(unit_crates_val);

    let mut places: Buffer<'a, (String, SourcePlace<'a>)> = Buffer::with_capacity_in(crates.crates.len(), alloc);
    let mut envs: Buffer<'a, CrateEnv<'a>> = Buffer::with_capacity_in(crates.crates.len(), alloc);
    let mut loaded_packs = LinearGuard::new(
        cap::BTreeMap::<u32, PackView<'a>>::new(), |m| m.drop_in_bump(),
    );
    for (index, c) in crates.crates.iter().enumerate() {
        let env = crates.env_of(index, graph, bump).map_err(|err| {
            BootstrapError::Units(fmt_msg(format_args!("environment of {}: {err}", c.name), alloc))
        })?;
        // UnitCrates has no lock entry for sysroot units. The verified toolchain manifest
        // supplies the package identity used by both file! and CARGO_PKG_*.
        let place = match c.origin {
            Origin::Toolchain { krate, .. } => {
                let Some((view, shelf)) = installed.as_mut() else {
                    return Err(BootstrapError::Toolchain(fmt_msg(
                        format_args!("toolchain crate {} in a --no-sysroot build", c.name), alloc,
                    )));
                };
                if krate >= view.crate_count() {
                    return Err(BootstrapError::Toolchain(fmt_msg(
                        format_args!("{}: invalid toolchain crate {krate}", c.name), alloc,
                    )));
                }
                let row = view.krate(krate);
                let base: &'a CrateEnv<'a> = bump.alloc_val(env);
                let mut facts = base.facts();
                facts.package = Some((row.name, row.version));
                envs.push(CrateEnv::of(facts, alloc).map_err(|err| {
                    BootstrapError::Toolchain(fmt_msg(format_args!("environment of {}: {err}", c.name), alloc))
                })?);
                let pack_view = if let Some(&cached) = loaded_packs.get(&krate) {
                    cached
                } else {
                    let raw = open_pack(shelf, PINNED, &row).map_err(|err| {
                        BootstrapError::Toolchain(fmt_msg(format_args!("{err}"), alloc))
                    })?;
                    let bytes: &'a [u8] = bump.alloc_slice_copy(&raw);
                    let pv = PackView::open_verified(bytes).map_err(|err| {
                        BootstrapError::Toolchain(fmt_msg(
                            format_args!("corrupt toolchain pack `{}`: {err:?}", row.name),
                            alloc,
                        ))
                    })?;
                    with alloc = alloc { loaded_packs.insert(krate, pv); }
                    pv
                };
                SourcePlace::Pack(pack_view, String::new())
            }
            Origin::Unit(u) => {
                // Only captures have a generated mount. CLI stage identities
                // are computed separately for producers.rs's body macros.
                // Without CrateEnv::joined, item expansion must either see
                // the final value or refuse the read (as it does for OUT_DIR).
                if generated.get(index).ok_or_else(|| BootstrapError::Units(fmt_msg(
                    format_args!("{}: missing generated source slot", c.name), alloc,
                )))?.is_some() {
                    let script_vars = extra_envs.vars_of(index).ok_or_else(|| BootstrapError::Units(fmt_msg(
                        format_args!("{}: missing script environment", c.name), alloc,
                    )))?;
                    for &(name, _) in script_vars {
                        let supported = match env.get(name) {
                            Ok(Some(base)) => extra_envs.lookup(index, name) == Some(base),
                            Ok(None) => false,
                            Err(_) => name == "OUT_DIR",
                        };
                        if !supported {
                            return Err(BootstrapError::Units(fmt_msg(
                                format_args!("{}: captured rustc-env {name} unsupported during item expansion", c.name),
                                alloc,
                            )));
                        }
                    }
                }
                envs.push(env);
                let pkg = graph_unit(graph, u, alloc)?.package;
                match c.seen {
                    blaze_expand::seen::SeenRoot::Member { .. } => {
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

    // Stage 4: Offline name resolution + expansion (`blaze-scope`).
    phase("resolve")?;
    let texts = OfflineTexts {
        places, generated, envs, bump, unread: Cell::new(None),
    };
    let jobs = workers::jobs();
    let runner = workers::BootstrapPar { heap, jobs };
    let resolved = resolve_workspace(crates, &texts, &runner, bump);
    texts.check_reads()?;
    let names: &'a blaze_scope::resolve::Names<'a> = bump.alloc_val(resolved?);
    if args.no_sysroot {
        for krate in names.crates() {
            if !krate.root_attrs.no_core {
                return Err(BootstrapError::Toolchain(fmt_msg(
                    format_args!("--no-sysroot requires #![no_core] in crate `{}`", krate.name),
                    alloc,
                )));
            }
        }
    }
    let scope_summary = verify_workspace_scopes(names, crates, alloc)?;
    let bin_krate = crate_index_of_unit(crates, selected_unit, alloc)?;
    #[cfg(not(target_os = "windows"))]
    if let Some(run) = guest {
        phase("jit")?;
        let result = blaze_bootstrap::front::with_lazy_front(
            names, crates, &texts, &extra_envs, bin_krate, arena, heap, &runner,
            |entry, kind, front| {
                jit::run(
                    front, entry, kind, bin_name, run.args.as_slice(),
                    fn_cache, run.opt, trace, alloc,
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

    // Stage 6: Native codegen + standalone Mach-O/ELF/PE32+ linking.
    phase("emit")?;
    let linked = emit_and_link(
        compiled, bin_name, target, trace, &mut progress,
        heap, jobs, workers::run, &workers::BootstrapExportRunner { jobs },
        fn_cache,
    )?;

    // Stage 7: Write verified executable to `--out` or `<out_dir>/<bin_name>`.
    phase("write")?;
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

type Generated<'a> = &'a [(&'a str, &'a [u8])];

#[derive(Clone, Copy)]
struct Capture<'a> {
    output: &'a str,
    files: Generated<'a>,
    digest: ContentId,
}

#[derive(Clone, Copy)]
struct ScriptInputs<'a> {
    digest: ContentId,
    // Package-relative paths omitted from hashing and forbidden as rerun inputs.
    excluded: &'a [&'a str],
}

fn overlaps_output(path: &str, output: &str) -> bool {
    path == "." || path == output
        || path.strip_prefix(output).map_or(false, |rest| rest.starts_with("/"))
        || output.strip_prefix(path).map_or(false, |rest| rest.starts_with("/"))
}

// Stage 0 compares slice prefixes as raw bytes. Compare each string by content.
#[cfg(mblaze)]
fn path_parts_start_with(path: &[&str], prefix: &[&str]) -> bool {
    if prefix.len() > path.len() {
        return false;
    }
    for (i, &part) in prefix.iter().enumerate() {
        let Some(&actual) = path.get(i) else { return false };
        if actual != part {
            return false;
        }
    }
    true
}

// Compare absolute paths once per package. Stage 0 exposes only UTF-8 path
// strings, without Path::components or canonicalize.
fn capture_exclusion<'a>(
    package: &Path, build: &Path, bump: Bump<'a>,
) -> Result<Option<&'a str>, BootstrapError<'a>> {
    #[cfg(mblaze)]
    {
        let components = |path: &str| -> Buffer<'a, &'a str> {
            let mut parts: Buffer<'a, &'a str> = Buffer::new_in(bump.alloc());
            #[cfg(target_os = "windows")]
            let normalized = path.replace("\\", "/");
            #[cfg(target_os = "windows")]
            let path = normalized.as_str();
            for part in path.split('/') {
                match part {
                    "" | "." => {}
                    ".." => { let _ = parts.pop(); }
                    name => parts.push(bump.alloc_str(name)),
                }
            }
            parts
        };
        let base = components(package.as_os_str());
        let output = components(build.as_os_str());
        if path_parts_start_with(base.as_slice(), output.as_slice()) {
            return Err(BootstrapError::Units(fmt_msg(
                format_args!("output {} contains package {}", build.display(), package.display()), bump.alloc(),
            )));
        }
        if !path_parts_start_with(output.as_slice(), base.as_slice()) {
            return Ok(None);
        }
        let mut rel = LinearGuard::new(cap::String::new(), |s| s.drop_in_bump());
        let alloc = bump.alloc();
        with alloc = alloc {
            for part in output.iter().skip(base.len()) {
                if !rel.is_empty() { rel.push('/'); }
                rel.push_str(part);
            }
        }
        Ok(Some(bump.alloc_str(rel.as_str())))
    }
    #[cfg(not(mblaze))]
    {
        let resolve = |path: &Path| fs::canonicalize(path).map_err(|err| BootstrapError::Io(fmt_msg(
            format_args!("script inputs {}: {err}", path.display()), bump.alloc(),
        )));
        let base = resolve(package)?;
        // The executable and its parents may not exist until the first link.
        // Resolve the existing prefix, then normalize the missing suffix.
        let mut parent = build;
        while !present(parent, bump.alloc())? {
            parent = parent.parent().ok_or_else(|| BootstrapError::Io(fmt_msg(
                format_args!("no existing parent for output {}", build.display()), bump.alloc(),
            )))?;
        }
        let mut output = resolve(parent)?;
        let suffix = build.strip_prefix(parent).map_err(|err| BootstrapError::Io(fmt_msg(
            format_args!("output {} relative to {}: {err}", build.display(), parent.display()), bump.alloc(),
        )))?;
        for part in suffix.iter() {
            if part == ".." {
                let _ = output.pop();
            } else {
                output.push(part);
            }
        }
        if base.starts_with(&output) {
            return Err(BootstrapError::Units(fmt_msg(
                format_args!("output {} contains package {}", build.display(), package.display()), bump.alloc(),
            )));
        }
        let Ok(relative) = output.strip_prefix(&base) else { return Ok(None) };
        let text = relative.to_str().ok_or_else(|| BootstrapError::Io(fmt_msg(
            format_args!("non-UTF-8 driver output {}", output.display()), bump.alloc(),
        )))?;
        #[cfg(target_os = "windows")]
        let normalized = text.replace('\\', "/");
        #[cfg(target_os = "windows")]
        let text = normalized.as_str();
        Ok(Some(bump.alloc_str(text)))
    }
}

// A package tree covers source modules, manifests and package-relative
// rerun-if-changed inputs (including absent paths becoming present). For out/
// retain the exact bytes hashed, so a later read cannot switch generations.
fn capture_tree<'a>(
    tree: &StageWorkspace<'_, 'a>, outputs: Option<&[PathBuf]>,
) -> Result<(ScriptInputs<'a>, Generated<'a>), BootstrapError<'a>> {
    let bump = tree.bump;
    let alloc = bump.alloc();
    let mut exclusions = LinearGuard::new(cap::Vec::<&'a str>::new(), |v| v.drop_in_bump());
    if let Some(paths) = outputs {
        with alloc = alloc {
            exclusions.push(".git");
            exclusions.push("target");
        }
        for output in paths.iter() {
            if let Some(relative) = capture_exclusion(tree.root, output, bump)? {
                with alloc = alloc { exclusions.push(relative); }
            }
        }
    }
    let excluded: &'a [&'a str] = bump.alloc_slice_copy(exclusions.as_slice());
    let rows = tree_rows(tree, excluded)?;
    let mut key = Hasher::new("blaze-bootstrap capture tree 1");
    let mut files = LinearGuard::new(cap::Vec::<(&'a str, &'a [u8])>::new(), |v| v.drop_in_bump());
    for &(path, directory) in rows.iter() {
        key.part(path.as_bytes()).part(&[u8::from(directory)]);
        if !directory {
            let bytes = tree.read_file(path)?;
            key.part(&bytes);
            if outputs.is_none() {
                with alloc = alloc { files.push((path, bump.alloc_slice_copy(&bytes))); }
            }
        }
    }
    Ok((ScriptInputs { digest: key.finish(), excluded }, bump.alloc_slice_copy(files.as_slice())))
}

// Share the checked directory walk with source discovery, which needs only names.
fn tree_rows<'a>(
    tree: &StageWorkspace<'_, 'a>, excluded: &[&str],
) -> Result<Buffer<'a, (&'a str, bool)>, BootstrapError<'a>> {
    let bump = tree.bump;
    let mut pending: Buffer<'a, &'a str> = Buffer::new_in(bump.alloc());
    pending.push("");
    let mut rows = Buffer::new_in(bump.alloc());
    while let Some(dir) = pending.pop() {
        for &(name, directory) in tree.list_dir(dir)? {
            let path: &'a str = if dir.is_empty() { name } else { bump.alloc_str(&format!("{dir}/{name}")) };
            if excluded.iter().any(|&output| path == output) {
                continue;
            }
            // Creating parents of --out must not change the tree. Still walk
            // them so every sibling of the executable contributes its bytes.
            if !directory || !excluded.iter().any(|&output| overlaps_output(path, output)) {
                rows.push((path, directory));
            }
            if directory {
                pending.push(path);
            }
        }
    }
    rows.sort_unstable();
    Ok(rows)
}

fn graph_unit<'g, 'a>(
    graph: &'g blaze_unit_graph::UnitGraph<'a>, id: UnitId, alloc: Alloc<'a>,
) -> Result<&'g blaze_unit_graph::Unit<'a>, BootstrapError<'a>> {
    graph.units.get(id.index()).ok_or_else(|| BootstrapError::UnitGraph(fmt_msg(
        format_args!("unknown graph unit u{}", id.0), alloc,
    )))
}

// Only visit build-dependency closures. Hash each package once, and fold
// dependency edges in graph order, including the scripts of build dependencies.
fn script_inputs<'a, R: Records<'a>>(
    graph: &blaze_unit_graph::UnitGraph<'a>, topo: &[UnitId],
    lock: &Lock<'a>, members: &[Option<&str>], workspace: &StageWorkspace<'_, 'a>,
    build_root: &Path, out_path: &Path, cache_dir: Option<&str>,
    sources: &mut StoreSources<'_, 'a, 'a, R>,
) -> Result<Buffer<'a, Option<ScriptInputs<'a>>>, BootstrapError<'a>> {
    let bump = workspace.bump;
    let alloc = bump.alloc();
    let mut needed = LinearGuard::new(
        with alloc = alloc { cap::Vec::<bool>::from_elem(false, graph.units.len()) },
        |v| v.drop_in_bump(),
    );
    let invalid_unit = |id: UnitId| BootstrapError::UnitGraph(fmt_msg(
        format_args!("invalid script input unit u{}", id.0), alloc,
    ));
    let invalid_package = |pkg: usize| BootstrapError::UnitGraph(fmt_msg(
        format_args!("invalid script input package {pkg}"), alloc,
    ));
    for &id in topo.iter().rev() {
        let unit = graph_unit(graph, id, alloc)?;
        if let Some(script) = unit.build_script {
            let pkg = unit.package.index();
            let member = *members.get(pkg).ok_or_else(|| invalid_package(pkg))?;
            if unit.name.as_str() != "blaze-cli" || member != Some("crates/blaze-cli") {
                *needed.get_mut(script.index()).ok_or_else(|| invalid_unit(script))? = true;
            }
        }
        if *needed.get(id.index()).ok_or_else(|| invalid_unit(id))? {
            for dep in unit.deps.iter() {
                *needed.get_mut(dep.unit.index()).ok_or_else(|| invalid_unit(dep.unit))? = true;
            }
        }
    }
    let mut units: Buffer<'a, Option<ScriptInputs<'a>>> = Buffer::from_elem_in(None, graph.units.len(), alloc);
    if !needed.iter().any(|&yes| yes) {
        return Ok(units);
    }
    let cwd = std::env::current_dir().map_err(|err| BootstrapError::Io(fmt_msg(
        format_args!("script inputs current_dir: {err}"), alloc,
    )))?;
    let mut outputs: Buffer<'_, PathBuf> = Buffer::with_capacity_in(3, alloc);
    outputs.push(cwd.join(build_root));
    outputs.push(cwd.join(out_path));
    if let Some(dir) = cache_dir {
        outputs.push(cwd.join(dir));
    }
    let manifest = ContentId::of("blaze-bootstrap workspace manifest 1", &workspace.read_file("Cargo.toml")?);
    let mut trees = LinearGuard::new(
        with alloc = alloc { cap::Vec::<Option<ScriptInputs<'a>>>::from_elem(None, members.len()) },
        |v| v.drop_in_bump(),
    );
    for &id in topo {
        if !*needed.get(id.index()).ok_or_else(|| invalid_unit(id))? {
            continue;
        }
        let unit = graph_unit(graph, id, alloc)?;
        let pkg = unit.package.index();
        let member = *members.get(pkg).ok_or_else(|| invalid_package(pkg))?;
        let package = lock.packages.get(pkg).ok_or_else(|| invalid_package(pkg))?;
        let tree = trees.get_mut(pkg).ok_or_else(|| invalid_package(pkg))?;
        let source = if let Some(source) = *tree {
            source
        } else {
            let source = if let Some(dir) = member {
                let root = if dir.is_empty() { workspace.root.to_path_buf() } else { workspace.root.join(dir) };
                capture_tree(&StageWorkspace { root: &root, bump }, Some(outputs.as_slice()))?.0
            } else {
                let (pack, dir) = sources.files(unit.package).map_err(|err| BootstrapError::UnitGraph(
                    fmt_msg(format_args!("script inputs for {}: {err}", unit.name.as_str()), alloc),
                ))?;
                let digest = Hasher::new("blaze-bootstrap packed inputs 1").id(&pack.tree().id()).part(dir.as_bytes()).finish();
                ScriptInputs { digest, excluded: &[] }
            };
            *tree = Some(source);
            source
        };
        // V2 requires recapturing output and out/. Identical source trees at
        // different workspace paths can observe different CARGO_MANIFEST_DIR.
        // Preserve resolved unit identity without hashing graph-local IDs.
        let mut key = Hasher::new("blaze-bootstrap script unit 2");
        key.id(&source.digest).id(&manifest).part(&PINNED.0).part(unit.name.as_bytes()).part(unit.version.as_bytes())
            .part(package.source_text.as_bytes()).part(unit.crate_name.as_bytes())
            .part(unit.root.as_bytes()).opt_part(member.map(|dir| dir.as_bytes()))
            .part(unit_kind_label(unit).as_bytes())
            .part(&[u8::from(unit.for_host), u8::from(unit.feature_side == blaze_unit_graph::HostFeatureSide::Host)])
            .part(&len64(unit.edition.syntax.number()).to_le_bytes())
            .opt_part(unit.edition.blaze.map(|edition| edition.manifest().as_bytes()))
            .opt_part(unit.links.as_ref().map(|links| links.as_bytes()))
            .part(&len64(unit.features.len()).to_le_bytes());
        for feature in unit.features.iter() {
            key.part(b"feature").part(feature.as_bytes());
        }
        if matches!(unit.kind, blaze_unit_graph::UnitKind::BuildScript) {
            let path = unit.root.as_str();
            if !blaze_expand::is_root_relative(path) {
                return Err(BootstrapError::Units(fmt_msg(
                    format_args!("invalid build script path {path} for {}", unit.name.as_str()), alloc,
                )));
            }
            if let Some(dir) = member {
                if source.excluded.iter().any(|&output| overlaps_output(path, output)) {
                    return Err(BootstrapError::Units(fmt_msg(
                        format_args!("build script {path} for {} overlaps an excluded path", unit.name.as_str()), alloc,
                    )));
                }
                let root = workspace.root.join(dir);
                let script = StageWorkspace { root: &root, bump };
                key.part(&script.read_file(path)?);
            } else {
                let (pack, dir) = sources.files(unit.package).map_err(|err| BootstrapError::UnitGraph(
                    fmt_msg(format_args!("build script for {}: {err}", unit.name.as_str()), alloc),
                ))?;
                let file = if dir.is_empty() { path.to_owned() } else { format!("{}/{path}", dir.as_str()) };
                let entry = pack.find_entry(file.as_str()).ok_or_else(|| BootstrapError::Units(fmt_msg(
                    format_args!("missing build script {file} for {}", unit.name.as_str()), alloc,
                )))?;
                key.id(&entry.blake3.id());
            }
        }
        key.part(&len64(unit.cfg.len()).to_le_bytes());
        for atom in unit.cfg.iter() {
            key.part(b"cfg").part(atom.name.as_bytes()).opt_part(atom.value.as_ref().map(|s| s.as_bytes()));
        }
        key.part(&len64(unit.deps.len()).to_le_bytes());
        for dep in unit.deps.iter() {
            let input = units.get(dep.unit.index()).copied().flatten().ok_or_else(|| BootstrapError::Units(fmt_msg(
                format_args!("missing script input for {}", dep.name.as_str()), alloc,
            )))?;
            key.part(b"dep").part(dep.name.as_bytes()).id(&input.digest);
        }
        if let Some(script) = unit.build_script {
            let script_key = units.get(script.index()).copied().flatten().ok_or_else(|| BootstrapError::Units(fmt_msg(
                format_args!("missing nested script input for {}", unit.name.as_str()), alloc,
            )))?;
            let host = TargetSpec::host_default().triple();
            let dir = script_directory(unit, graph_unit(graph, script, alloc)?, lock, host, alloc)?;
            let capture = read_capture(build_root, dir.as_str(), script_key, bump)?;
            key.part(b"script").id(&capture.digest);
        }
        let slot = units.get_mut(id.index()).ok_or_else(|| invalid_unit(id))?;
        *slot = Some(ScriptInputs { digest: key.finish(), excluded: source.excluded });
    }
    Ok(units)
}

#[cfg(not(mblaze))]
fn require_stage_input(path: &Path, directory: bool) -> io::Result<()> {
    // A trailing slash or "/." would force symlink_metadata to follow a
    // directory link. Inspect the final component without that suffix.
    let kind = fs::symlink_metadata(path.components().as_path())?.file_type();
    if directory && !kind.is_dir() {
        return Err(io::Error::other("expected a directory, refusing links and special files"));
    }
    if !directory && kind.is_dir() {
        return Err(io::ErrorKind::IsADirectory.into());
    }
    if !directory && !kind.is_file() {
        return Err(io::Error::other("expected a regular file, refusing links and special files"));
    }
    Ok(())
}

#[cfg(mblaze)]
fn require_capture_input<'a>(path: &Path, directory: bool, alloc: Alloc<'a>) -> Result<(), BootstrapError<'a>> {
    let is_dir = capture_host::stage_is_directory(path.as_os_str()).map_err(|why| BootstrapError::Io(fmt_msg(
        format_args!("stage input {}: {why}", path.display()), alloc,
    )))?;
    if is_dir != directory {
        return Err(BootstrapError::Io(fmt_msg(
            format_args!("unexpected stage input type: {}", path.display()), alloc,
        )));
    }
    Ok(())
}

fn stage_text(path: &Path) -> io::Result<String> {
    #[cfg(not(mblaze))]
    require_stage_input(path, false)?;
    fs::read_to_string(path)
}

fn stage_bytes(path: &Path) -> io::Result<Vec<u8>> {
    #[cfg(not(mblaze))]
    require_stage_input(path, false)?;
    fs::read(path)
}

fn stage_directory(path: &Path) -> io::Result<fs::ReadDir> {
    #[cfg(not(mblaze))]
    require_stage_input(path, true)?;
    fs::read_dir(path)
}

fn read_capture<'a>(
    root: &Path, locator: &str, inputs: ScriptInputs<'a>, bump: Bump<'a>,
) -> Result<Capture<'a>, BootstrapError<'a>> {
    let alloc = bump.alloc();
    let folder = root.join(locator);
    #[cfg(not(mblaze))]
    for dir in [root, root.join("build").as_path(), folder.as_path()] {
        require_stage_input(dir, true).map_err(|err| BootstrapError::Io(fmt_msg(
            format_args!("capture directory {}: {err}", dir.display()), alloc,
        )))?;
    }
    let path = folder.join("output");
    #[cfg(mblaze)]
    {
        require_capture_input(root, true, alloc)?;
        require_capture_input(&root.join("build"), true, alloc)?;
        require_capture_input(&folder, true, alloc)?;
        require_capture_input(&path, false, alloc)?;
    }
    let stdout = stage_text(&path).map_err(|err| BootstrapError::Io(fmt_msg(
        format_args!("captured build.rs stdout {}: {err}", path.display()), alloc,
    )))?;
    let mut key = Hasher::new("blaze-bootstrap capture 1");
    key.part(locator.as_bytes()).id(&inputs.digest).part(stdout.as_bytes());
    for line in stdout.as_str().lines() {
        let Some(instruction) = line.strip_prefix("cargo::").or_else(|| line.strip_prefix("cargo:")) else {
            continue;
        };
        if let Some(name) = instruction.strip_prefix("rerun-if-env-changed=") {
            if name.is_empty() || name.contains('=') || name.contains('\0') {
                return Err(BootstrapError::Units(fmt_msg(
                    format_args!("{}: invalid {instruction}", path.display()), alloc,
                )));
            }
            key.part(name.as_bytes());
            // mb_host_var returns the same unit VarError for absence and invalid
            // UTF-8. Require a separate presence query before hashing None.
            #[cfg(mblaze)]
            let value: Option<String> = match std::env::var(name) {
                Ok(value) => Some(value),
                Err(err) => {
                    let absent = capture_host::environment_absent(name).map_err(|why| BootstrapError::Units(fmt_msg(
                        format_args!("{}: cannot verify environment input {name}: {why}", path.display()), alloc,
                    )))?;
                    if !absent {
                        return Err(BootstrapError::Units(fmt_msg(
                            format_args!("{}: present but unreadable environment input {name}: {err}", path.display()), alloc,
                        )));
                    }
                    None
                }
            };
            #[cfg(not(mblaze))]
            let value: Option<String> = match std::env::var(name) {
                Ok(value) => Some(value),
                Err(std::env::VarError::NotUnicode(_)) => return Err(BootstrapError::Units(fmt_msg(
                    format_args!("{}: non-UTF-8 environment input {name}", path.display()), alloc,
                ))),
                Err(std::env::VarError::NotPresent) => None,
            };
            key.opt_part(value.as_ref().map(|text| text.as_bytes()));
        }
        if let Some(value) = instruction.strip_prefix("rerun-if-changed=") {
            let rel = value.strip_prefix("./").unwrap_or(value);
            for &excluded in inputs.excluded {
                if overlaps_output(rel, excluded) {
                    return Err(BootstrapError::Units(fmt_msg(
                        format_args!("{}: rerun input {value} overlaps excluded path {excluded}", path.display()), alloc,
                    )));
                }
            }
            if rel != "." && (!blaze_expand::is_root_relative(rel) || rel.contains('\0')) {
                return Err(BootstrapError::Units(fmt_msg(
                    format_args!("{}: rerun input outside captured package: {value}", path.display()), alloc,
                )));
            }
        }
    }
    let out = folder.join("out");
    let (tree, files) = capture_tree(&StageWorkspace { root: &out, bump }, None)?;
    let digest = key.id(&tree.digest).finish();
    let hex = format!("{}", blaze_hex::Hex(&digest.0));
    let manifest = folder.join("digest");
    #[cfg(mblaze)]
    require_capture_input(&manifest, false, alloc).map_err(|err| BootstrapError::Io(fmt_msg(
        format_args!("{err}; current build.rs capture digest {hex}"), alloc,
    )))?;
    let expected = stage_text(&manifest).map_err(|err| BootstrapError::Io(fmt_msg(
        format_args!("{}: {err}; current build.rs capture digest {hex}", manifest.display()), alloc,
    )))?;
    if expected.as_str().trim() != hex.as_str() {
        return Err(BootstrapError::Units(fmt_msg(
            format_args!("{}: stale build.rs capture (current digest {hex}); recapture output and out/", manifest.display()), alloc,
        )));
    }
    Ok(Capture { output: bump.alloc_str(stdout.as_str()), files, digest })
}

struct StageWorkspace<'s, 'a> {
    root: &'s Path,
    bump: Bump<'a>,
}

impl<'a> WorkspaceFs<'a> for StageWorkspace<'_, 'a> {
    type Bytes = Vec<u8>;

    fn read_file(&self, path: &str) -> Result<Self::Bytes, BootstrapError<'a>> {
        let full: PathBuf = self.root.join(path);
        #[cfg(mblaze)]
        require_capture_input(&full, false, self.bump.alloc())?;
        stage_bytes(&full).map_err(|err| BootstrapError::Io(fmt_msg(
            format_args!("stage input {}: {err}", full.display()), self.bump.alloc(),
        )))
    }

    fn file_exists(&self, path: &str) -> Result<bool, BootstrapError<'a>> {
        let full: PathBuf = self.root.join(path);
        present(&full, self.bump.alloc())
    }

    fn list_dir(&self, path: &str) -> Result<&'a [(&'a str, bool)], BootstrapError<'a>> {
        // Bound the walk even on filesystems with directory cycles.
        #[cfg(mblaze)]
        {
            let mut depth: usize = 0;
            for _part in path.split('/') {
                depth += 1;
                if depth > 128 {
                    return Err(BootstrapError::Io(fmt_msg(
                        format_args!("stage directory depth exceeds 128 (possible link cycle): {}", self.root.join(path).display()),
                        self.bump.alloc(),
                    )));
                }
            }
        }
        let full: PathBuf = self.root.join(path);
        #[cfg(mblaze)]
        require_capture_input(&full, true, self.bump.alloc())?;
        let listing = stage_directory(&full).map_err(|err| BootstrapError::Io(fmt_msg(
            format_args!("stage directory {}: {err}", full.display()), self.bump.alloc(),
        )))?;
        let alloc = self.bump.alloc();
        let mut rows = LinearGuard::new(cap::Vec::<(&'a str, bool)>::new(), |v| v.drop_in_bump());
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
            #[cfg(mblaze)]
            let directory = {
                let child = full.join(name);
                capture_host::stage_is_directory(child.as_os_str()).map_err(|why| BootstrapError::Io(fmt_msg(
                    format_args!("stage input {}: {why}", child.display()), self.bump.alloc(),
                )))?
            };
            #[cfg(not(mblaze))]
            let kind = entry.file_type().map_err(|err| BootstrapError::Io(fmt_msg(
                format_args!("stage input {}: {err}", full.join(name).display()), self.bump.alloc(),
            )))?;
            #[cfg(not(mblaze))]
            if !kind.is_dir() && !kind.is_file() {
                return Err(BootstrapError::Io(fmt_msg(
                    format_args!("invalid stage input type: {}", full.join(name).display()), self.bump.alloc(),
                )));
            }
            #[cfg(not(mblaze))]
            let directory = kind.is_dir();
            with alloc = alloc { rows.push((self.bump.alloc_str(name), directory)); }
        }
        Ok(self.bump.alloc_slice_copy(rows.as_slice()))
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
                    let text = match stage_text(&path) {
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
                    let listing = match stage_directory(&path) {
                        Ok(listing) => listing,
                        Err(err) if err.kind() == io::ErrorKind::NotFound => {
                            reader.listing(dir.as_str(), None);
                            continue;
                        }
                        Err(err) => return Err(BootstrapError::Io(fmt_msg(
                            format_args!("{}: {err}", path.display()), alloc,
                        ))),
                    };
                    let mut rows: Buffer<'_, (String, bool)> = Buffer::new_in(alloc);
                    // Stage 0 returns the host's directory entries directly.
                    #[cfg(mblaze)]
                    let listing = listing.flatten();
                    for entry in listing {
                        #[cfg(not(mblaze))]
                        let entry = entry.map_err(|err| BootstrapError::Io(fmt_msg(
                            format_args!("directory entry in {}: {err}", path.display()), alloc,
                        )))?;
                        #[cfg(mblaze)]
                        let name = entry.file_name().to_string_lossy().into_owned();
                        #[cfg(not(mblaze))]
                        let name = entry.file_name().into_string().map_err(|name| BootstrapError::Io(fmt_msg(
                            format_args!("non-UTF-8 workspace entry in {}: {name:?}", path.display()), alloc,
                        )))?;
                        let kind = entry.file_type().map_err(|err| BootstrapError::Io(fmt_msg(
                            format_args!("{}: {err}", path.join(name.as_str()).display()), alloc,
                        )))?;
                        rows.push((name, kind.is_dir()));
                    }
                    let mut entries: Buffer<'_, LayoutEntry<'_>> = Buffer::with_capacity_in(rows.len(), alloc);
                    for (name, is_dir) in rows.iter() {
                        entries.push(LayoutEntry { name: name.as_str(), is_dir: *is_dir });
                    }
                    reader.listing(dir.as_str(), Some(entries.as_slice()));
                }
            }
        }
    }
    Err(BootstrapError::Layout(fmt_msg(
        format_args!("workspace layout did not converge within 64 passes"),
        alloc,
    )))
}

fn resolve_unit_graph<'l, 'a>(
    res: &mut Resolution<'l, 'a>,
    sources: &mut StoreSources<'l, 'a, 'a, OfflineRecords<'a>>,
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
                let names = format_missing_packages(lock, partial.missing(), alloc)?;
                return Err(BootstrapError::MissingManifests(names));
            }
            Pass::Need(needs) => {
                for &id in needs.iter() {
                    let pkg_opt = match sources.package(id) {
                        Ok(pkg) => Some(pkg),
                        Err(SourceError::NotFetched { .. }) => {
                            if let Some(why) = sources.records().unread {
                                return Err(BootstrapError::Io(fmt_msg(format_args!("{why}"), alloc)));
                            }
                            None
                        }
                        Err(err) => return Err(BootstrapError::UnitGraph(fmt_msg(format_args!("{err}"), alloc))),
                    };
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

// Match the CLI's HOME override on Windows, where native shells usually set only USERPROFILE.
fn user_home() -> Option<PathBuf> {
    if let Ok(home) = std::env::var("HOME")
        && !home.as_str().is_empty()
    {
        return Some(PathBuf::from(home));
    }
    #[cfg(target_os = "windows")]
    if let Ok(home) = std::env::var("USERPROFILE")
        && !home.as_str().is_empty()
    {
        return Some(PathBuf::from(home));
    }
    None
}

fn offline_records_dirs<'a>(out_dir: Option<&str>, alloc: Alloc<'a>) -> Buffer<'a, PathBuf> {
    let mut dirs: Buffer<'a, PathBuf> = Buffer::new_in(alloc);
    if let Some(out) = out_dir {
        dirs.push(Path::new(out).join("records"));
    }
    if let Ok(home) = std::env::var("BLAZE_HOME") {
        dirs.push(PathBuf::from(home).join("records"));
    }
    if let Some(home) = user_home() {
        dirs.push(home.join(".blaze").join("records"));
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
    let home = user_home().ok_or_else(|| {
        BootstrapError::Toolchain(fmt_msg(
            format_args!("--sysroot was not specified and the home directory is unavailable"),
            alloc,
        ))
    })?;
    Ok(home.join(HOME_SHELF))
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
        let mut bytes = [0u8; 64];
        let hex = blaze_hex::encode_array_str(&key.0, &mut bytes);
        format!("{}{:02x}/{hex}.bzfn", self.root.as_str(), key.shard_byte())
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
    fn get<'a>(&self, key: &FnCacheKey, alloc: Alloc<'a>) -> Option<(Buffer<'a, u8>, usize)> {
        let path = self.path(key);
        match fs::read(path.as_str()) {
            Ok(raw) => {
                if let Some(record) = decode_cache_entry(key, &raw, alloc) {
                    self.hits.fetch_add(1, Ordering::Relaxed);
                    return Some(record);
                }
                self.corrupt.fetch_add(1, Ordering::Relaxed);
            }
            Err(err) if err.kind() == io::ErrorKind::NotFound => {}
            Err(err) => {
                drop(write_err(&format!("blaze-bootstrap: cache read {path}: {err}\n")));
            }
        }
        self.misses.fetch_add(1, Ordering::Relaxed);
        None
    }

    fn put(&self, key: &FnCacheKey, record_bytes: &[u8]) {
        let path = self.path(key);
        let Some((shard, _)) = path.as_str().rsplit_once('/') else {
            drop(write_err(&format!("blaze-bootstrap: invalid cache path {path}\n")));
            return;
        };
        let arena = HeapArena::with_chunk(0);
        let frame = match encode_cache_entry(key, record_bytes, arena.alloc()) {
            Ok(frame) => frame,
            Err(err) => {
                drop(write_err(&format!("blaze-bootstrap: cache frame for {path}: {err:?}\n")));
                return;
            }
        };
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
    dirs: Buffer<'a, PathBuf>,
    bump: Bump<'a>,
    // Records::record can report absence only. Preserve other failures for resolution.
    unread: Option<&'a str>,
}

impl<'a> Records<'a> for OfflineRecords<'a> {
    fn record(&mut self, source: &SourceId<'_>) -> Option<&'a [u8]> {
        let hex_name = format!("{}", blaze_hex::Hex(&source.key().0));
        for dir in self.dirs.iter() {
            let path = dir.join(&hex_name);
            match fs::read(&path) {
                Ok(bytes) => return Some(self.bump.alloc_slice_copy(&bytes)),
                Err(err) if err.kind() == io::ErrorKind::NotFound => {}
                Err(err) => {
                    self.unread = Some(self.bump.alloc_str(&format!("read offline record {}: {err}", path.display())));
                    return None;
                }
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
    places: Buffer<'a, (String, SourcePlace<'a>)>,
    generated: Buffer<'a, Option<(String, Generated<'a>)>>,
    envs: Buffer<'a, CrateEnv<'a>>,
    // Item expansion still asks for Option. Keep the original I/O error for the driver.
    unread: Cell<Option<Unread<'a>>>,
    bump: Bump<'a>,
}

impl<'a> OfflineTexts<'a> {
    fn disk_data(&self, dir: &Path, name: &str, path: &str) -> Found<&'a [u8], Unread<'a>> {
        if !blaze_expand::is_root_relative(name) {
            return Found::Unknown(self.unread(path, String::from("invalid offline source path")));
        }
        let file = dir.join(name);
        // A directory can supply children but has no module body. Only
        // the non-following metadata probe can establish absence.
        #[cfg(mblaze)]
        match jit::stage_input(file.as_os_str()) {
            Ok(jit::StageInput::Missing) | Ok(jit::StageInput::Directory) => return Found::Absent,
            Ok(jit::StageInput::File) => {}
            Err(why) => return Found::Unknown(self.unread(path, why)),
        }
        #[cfg(not(mblaze))]
        if let Err(err) = require_stage_input(&file, false) {
            if matches!(err.kind(), io::ErrorKind::NotFound | io::ErrorKind::IsADirectory) {
                return Found::Absent;
            }
            return Found::Unknown(self.unread(path, format!("{err}")));
        }
        match fs::read(&file) {
            Ok(bytes) => Found::Known(self.bump.alloc_slice_copy(&bytes)),
            Err(err) => Found::Unknown(self.unread(path, format!("{err}"))),
        }
    }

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
    fn dir_modules(&self, krate: usize, root: &str) -> Result<Option<&'a [&'a str]>, Unread<'a>> {
        let Some((mount, place)) = self.places.get(krate) else {
            return Err(self.unread(root, format!("no offline source for crate {krate}")));
        };
        let Some(relative) = root.strip_prefix(mount.as_str()).filter(|p| blaze_expand::is_root_relative(p)) else {
            return Err(self.unread(root, String::from("invalid offline crate root")));
        };
        let (parent, entry) = relative.rsplit_once('/').unwrap_or(("", relative));
        let scratch = HeapArena::new();
        let mut files: Buffer<'_, &'a str> = Buffer::new_in(scratch.alloc());
        // Discovery strips one layout prefix. Preserve even a real nested src/ directory.
        let mut add = |path: &str| {
            if path != entry && path.ends_with(".rs") {
                files.push(self.bump.alloc_str(&format!("src/{path}")));
            }
        };
        match place {
            SourcePlace::Disk(dir) => {
                let folder = dir.join(parent);
                let tree = StageWorkspace { root: &folder, bump: scratch.bump() };
                let rows = tree_rows(&tree, &[]).map_err(|err| self.unread(root, format!("{err}")))?;
                for &(path, directory) in rows.iter() {
                    if !directory {
                        add(path);
                    }
                }
            }
            SourcePlace::Pack(view, dir) => {
                let prefix = if parent.is_empty() { dir.clone() } else { format!("{dir}{parent}/") };
                // A git pack can hold many crates. Seek to this directory in the
                // verified, path-ordered metadata without reading file bodies.
                let row = |at: usize| view.try_entry(at)
                    .map_err(|err| self.unread(root, format!("pack entry {at}: {err:?}")));
                let mut low = 0;
                let mut high = view.len();
                while low < high {
                    let mid = low + (high - low) / 2;
                    if row(mid)?.path < prefix.as_str() {
                        low = mid + 1;
                    } else {
                        high = mid;
                    }
                }
                for at in low..view.len() {
                    let entry = row(at)?;
                    let Some(path) = entry.path.strip_prefix(prefix.as_str()) else { break };
                    match entry.mode {
                        Mode::File | Mode::Exec => add(path),
                        Mode::Link | Mode::Submodule => {}
                    }
                }
            }
        }
        Ok(Some(self.bump.alloc_slice_copy(files.as_slice())))
    }

    // Captures were checked against this environment before insertion.
    // Keep build_script set so item OUT_DIR reads fail as BuildScriptOutputs.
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
        if let Some(Some((mount, files))) = self.generated.get(krate) {
            if let Some(name) = path.strip_prefix(mount.as_str()) {
                if !blaze_expand::is_root_relative(name) {
                    return Found::Unknown(self.unread(path, String::from("invalid generated source path")));
                }
                return match files.binary_search_by(|row| row.0.cmp(name)) {
                    Ok(i) => match files.get(i) {
                        Some(row) => Found::Known(row.1),
                        None => Found::Unknown(self.unread(path, String::from("invalid generated source index"))),
                    },
                    Err(_) => Found::Absent,
                };
            }
        }
        let Some((prefix, place)) = self.places.get(krate) else {
            return Found::Unknown(self.unread(path, format!("no offline source for crate {krate}")));
        };
        let Some(rest) = path.strip_prefix(prefix.as_str()) else {
            return Found::Absent;
        };
        match place {
            SourcePlace::Disk(dir) => self.disk_data(dir, rest, path),
            SourcePlace::Pack(view, dir) => {
                if !blaze_expand::is_root_relative(rest) {
                    return Found::Unknown(self.unread(path, String::from("invalid offline source path")));
                }
                let alloc = self.bump.alloc();
                let Some(capacity) = dir.len().checked_add(rest.len()) else {
                    return Found::Unknown(self.unread(path, String::from("offline source path too long")));
                };
                let storage = with alloc = alloc { cap::String::try_with_capacity(capacity) };
                let Ok(storage) = storage else {
                    return Found::Unknown(self.unread(path, String::from("cannot allocate offline source path")));
                };
                let mut full = LinearGuard::new(storage, move |s| s.drop_with(alloc));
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

#[cfg(test)]
#[track_caller]
pub(crate) fn must_ok<T, E: core::fmt::Debug>(result: Result<T, E>, msg: &str) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("{msg}: {error:?}"),
    }
}

#[cfg(all(test, not(mblaze)))]
#[track_caller]
pub(crate) fn must_some<T>(value: Option<T>, msg: &str) -> T {
    match value {
        Some(value) => value,
        None => panic!("{msg}"),
    }
}

#[cfg(all(test, not(mblaze)))]
mod run_tests {
    use super::{
        BootstrapError, CliAction, Heap, HeapArena, PathBuf, StageWorkspace, TargetSpec, capture_tree,
        drive, fs, jit, parse_args, read_capture,
    };

    #[test]
    fn run_rejects_cross_target_before_opening_the_manifest() {
        let heap = Heap::process();
        let arena = HeapArena::new();
        let host = TargetSpec::host_default();
        let other = match host {
            TargetSpec::MacosArm64 => TargetSpec::LinuxArm64,
            TargetSpec::LinuxArm64 | TargetSpec::LinuxX86_64 | TargetSpec::WindowsArm64 => TargetSpec::MacosArm64,
        };
        let args = [
            "run", "--manifest-path", "nonexistent/Cargo.toml", "--target", other.triple(),
        ];
        let CliAction::Run(command) = crate::must_ok(parse_args(&args, heap.alloc()), "parse cross-target run")
        else { panic!("expected run") };
        let result = drive(&command.build, Some(&command), &arena, heap);
        assert!(matches!(result, Err(BootstrapError::Target(msg)) if msg.contains(host.triple())));
    }

    struct Workspace(PathBuf);

    impl Drop for Workspace {
        fn drop(&mut self) {
            crate::must_ok(fs::remove_dir_all(&self.0), "remove the private JIT test workspace");
        }
    }

    #[test]
    fn disk_and_pack_modules_follow_the_virtual_root() -> std::io::Result<()> {
        use blaze_pack::pack::{Builder, Kind, Limits};
        use blaze_pack::{Mode, PackView};
        use super::{Buffer, Cell, Found, OfflineTexts, SourcePlace, SourceTexts};

        let path = std::env::temp_dir().join(format!("bootstrap-modules-{}", std::process::id()));
        fs::create_dir(&path)?;
        let workspace = Workspace(path);
        let arena = HeapArena::new();
        let limits = Limits { most_files: 8, most_bytes: 1024, most_path: 128 };
        let mut builder = crate::must_ok(Builder::new(Kind::Git, [7; 32], limits, 0, arena.alloc()), "builder");
        fs::create_dir_all(workspace.0.join("pkg/src/sub"))?;
        for file in [
            "pkg/src/sub/leaf.rs", "pkg/src/lib.rs", "pkg/src/helper.rs", "pkg/src/notes.txt",
            "before.rs", "pkg/src2.rs",
        ] {
            fs::write(workspace.0.join(file), "")?;
            let mode = if file == "pkg/src/helper.rs" { Mode::Exec } else { Mode::File };
            crate::must_ok(builder.file(file, mode, b""), "pack file");
        }
        crate::must_ok(builder.file("pkg/src/link.rs", Mode::Link, b"helper.rs"), "pack link");
        crate::must_ok(builder.file("pkg/src/git.rs", Mode::Submodule, &[7; 20]), "pack submodule");
        let pack = crate::must_ok(builder.finish(), "finish pack");
        let view = crate::must_ok(PackView::open_verified(pack.as_slice()), "verify pack");
        let mut places = Buffer::new_in(arena.alloc());
        places.push((String::from("/w/"), SourcePlace::Disk(workspace.0.clone())));
        places.push((String::from("/dep/"), SourcePlace::Pack(view, String::from("pkg/"))));
        let texts = OfflineTexts {
            places, generated: Buffer::new_in(arena.alloc()), envs: Buffer::new_in(arena.alloc()),
            unread: Cell::new(None), bump: arena.bump(),
        };
        let files = crate::must_ok(texts.dir_modules(0, "/w/pkg/src/lib.rs"), "list sources");
        assert_eq!(crate::must_some(files, "disk inventory"), &["src/helper.rs", "src/sub/leaf.rs"]);
        assert_eq!(crate::must_ok(texts.dir_modules(1, "/dep/src/lib.rs"), "list pack"), files);
        assert!(matches!(texts.source(0, "/w/pkg/src/sub"), Found::Absent));
        assert!(matches!(texts.source(1, "/dep/src/sub"), Found::Absent));
        assert!(matches!(texts.source(0, "/w/pkg/src/sub/leaf.rs"), Found::Known("")));
        assert!(matches!(texts.source(0, "/w/pkg/src/missing.rs"), Found::Absent));
        assert!(texts.check_reads().is_ok());
        assert!(texts.dir_modules(0, "/w/missing/lib.rs").is_err());
        assert!(texts.check_reads().is_err());
        #[cfg(unix)]
        {
            texts.unread.set(None);
            std::os::unix::fs::symlink("missing.rs", workspace.0.join("pkg/src/link.rs"))?;
            let link = "/w/pkg/src/link.rs";
            assert!(matches!(texts.source(0, link), Found::Unknown(err) if err.path == link));
            assert!(matches!(texts.unread.get(), Some(err) if err.path == link));
        }
        Ok(())
    }

    #[test]
    fn capture_excludes_driver_files_but_preserves_siblings_and_rejects_overlap() {
        let root = std::env::temp_dir().join(format!("bootstrap-inputs-{}", std::process::id()));
        crate::must_ok(fs::create_dir(&root), "create input workspace");
        let workspace = Workspace(root);
        let root = &workspace.0;
        let arena = HeapArena::new();
        let bump = arena.bump();
        let tree = StageWorkspace { root, bump };
        let outputs = [root.join("records"), root.join("bin/app"), root.join("cache")];
        let before = crate::must_ok(capture_tree(&tree, Some(&outputs)), "capture inputs").0;
        crate::must_ok(fs::create_dir_all(outputs[0].join("build/pkg")), "create build records");
        crate::must_ok(fs::create_dir(root.join("bin")), "create binary directory");
        crate::must_ok(fs::write(&outputs[1], b"image"), "write binary image");
        crate::must_ok(fs::create_dir(&outputs[2]), "create cache directory");
        crate::must_ok(fs::write(outputs[2].join("entry"), b"cached"), "write cache entry");
        for input in [".", "records/build", "bin", "./bin/app", "cache/entry"] {
            crate::must_ok(
                fs::write(outputs[0].join("build/pkg/output"), format!("cargo:rerun-if-changed={input}\n")),
                "write build output",
            );
            let result = read_capture(&outputs[0], "build/pkg", before, bump);
            assert!(matches!(result, Err(BootstrapError::Units(msg)) if msg.contains("overlaps")));
        }
        assert_eq!(
            before.digest,
            crate::must_ok(capture_tree(&tree, Some(&outputs)), "capture with outputs").0.digest,
        );
        crate::must_ok(fs::write(root.join("bin/app.rs"), b"source"), "write sibling source");
        assert_ne!(
            before.digest,
            crate::must_ok(capture_tree(&tree, Some(&outputs)), "capture with sibling").0.digest,
        );
    }

    #[cfg(unix)]
    #[test]
    fn capture_rejects_links_and_special_files() {
        // Keep the socket path within the platform's sockaddr_un limit.
        let root = PathBuf::from(format!("/tmp/bootstrap-special-{}", std::process::id()));
        crate::must_ok(fs::create_dir(&root), "create special file workspace");
        let workspace = Workspace(root);
        let arena = HeapArena::new();
        let tree = StageWorkspace { root: &workspace.0, bump: arena.bump() };
        let path = tree.root.join("entry");
        crate::must_ok(std::os::unix::fs::symlink(".", &path), "link workspace entry");
        assert!(matches!(capture_tree(&tree, None), Err(BootstrapError::Io(_))));
        crate::must_ok(fs::remove_file(&path), "remove workspace link");
        let _socket = crate::must_ok(
            std::os::unix::net::UnixListener::bind(&path),
            "bind workspace socket",
        );
        assert!(matches!(capture_tree(&tree, None), Err(BootstrapError::Io(_))));
    }

    #[cfg(not(target_os = "windows"))]
    #[test]
    fn lazy_run_reuses_disk_records_skips_cold_code_and_matches_native_status() {
        let root = std::env::temp_dir().join(format!("bootstrap-jit-{}", std::process::id()));
        crate::must_ok(fs::create_dir(&root), "create JIT workspace");
        let workspace = Workspace(root);
        let root = &workspace.0;
        let manifest = root.join("Cargo.toml");
        let cache = root.join("cache");
        crate::must_ok(fs::create_dir(root.join("src")), "create source directory");
        crate::must_ok(fs::write(&manifest, r#"[package]
name = "seed"
version = "0.1.0"
edition = "2021"
"#), "write manifest");
        crate::must_ok(fs::write(root.join("Cargo.lock"), r#"version = 3

[[package]]
name = "seed"
version = "0.1.0"
"#), "write lockfile");
        crate::must_ok(fs::write(root.join("src/main.rs"), r#"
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
"#), "write guest source");
        let heap = Heap::process();
        let manifest_path = crate::must_some(manifest.to_str(), "UTF-8 manifest path");
        let cache_path = crate::must_some(cache.to_str(), "UTF-8 cache path");
        let run_args = [
            "run", "--manifest-path", manifest_path, "-p", "seed",
            "--bin", "seed", "--cache-dir", cache_path, "--", "--guest",
        ];
        let CliAction::Run(command) = crate::must_ok(parse_args(&run_args, heap.alloc()), "parse run")
        else { panic!("expected run") };

        for hits in [0, 3] {
            let arena = HeapArena::new();
            let code = crate::must_ok(
                drive(&command.build, Some(&command), &arena, heap),
                "run cached guest",
            );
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

        // Reuse the selected target and cache. The sibling's missing import
        // must never enter scope verification. Foreign names must bind to
        // guest storage, even before the uncalled owner's body is lowered.
        crate::must_ok(fs::create_dir(root.join("src/bin")), "create sibling directory");
        crate::must_ok(
            fs::write(root.join("src/bin/unrelated.rs"), "use nonexistent::Thing; fn main() {}"),
            "write unrelated binary",
        );
        let static_guest = r#"
#![no_std]
#[no_mangle]
static SEED_BASE: i32 = 17;
#[export_name = "seed_count"]
static mut COUNT: i32 = 24;
extern "C" {
    #[link_name = "SEED_BASE"]
    static BASE_ALIAS: i32;
    #[link_name = "seed_count"]
    static mut COUNT_ALIAS: i32;
    #[link_name = "seed_local"]
    static LOCAL_ALIAS: i32;
}
static BASE_PTR: &i32 = unsafe { &BASE_ALIAS };
fn main() -> i32 {
    // SAFETY: single-threaded guest. The aliases name COUNT and LOCAL.
    unsafe {
        COUNT_ALIAS += 1;
        *BASE_PTR + COUNT + LOCAL_ALIAS
    }
}
fn uncalled() {
    #[export_name = "seed_local"]
    static LOCAL: i32 = 11;
}
"#;

        // Keep the JIT cases together because the resolver records process-wide
        // statistics. Rebuild the same target so stale entry shims are visible.
        let executable = root.join("native");
        let output_path = crate::must_some(executable.to_str(), "UTF-8 executable path");
        let build_args = [
            "build", "--manifest-path", manifest_path, "--bin", "seed",
            "--out", output_path, "--cache-dir", cache_path,
        ];
        let CliAction::Build(build) = crate::must_ok(parse_args(&build_args, heap.alloc()), "parse build")
        else { panic!("expected build") };
        let cases: &[(&str, i32)] = &[
            (static_guest, 53),
            (r#"#![no_std]
              extern "C" {
                  #[link_name = "seed_early"]
                  static EARLY_ALIAS: i32;
              }
              macro_rules! emit { () => {
                  #[export_name = "seed_early"]
                  static EARLY: i32 = 41;
              } }
              fn uncalled() { emit!(); }
              macro_rules! emit { () => {} }
              // SAFETY: the first emit! defines the immutable i32 named by the alias.
              fn main() -> i32 { unsafe { EARLY_ALIAS } }"#, 41),
            ("#![no_std]
              macro_rules! output { () => { i32 } }
              fn earlier() -> output!() { 29 }
              macro_rules! output { () => { bool } }
              fn later() -> output!() { true }
              fn main() -> i32 { if later() { earlier() } else { 0 } }", 29),
            ("fn main() -> () { () }", 0),
            ("fn main() -> i32 { 37 }", 37),
            ("fn main() -> std::process::ExitCode { std::process::ExitCode::from(23u8) }", 23),
            ("fn main() -> Result<(), u8> { Ok(()) }", 0),
            ("fn main() -> Result<(), u8> { Err(9) }", 1),
            ("fn main() -> impl std::process::Termination { std::process::ExitCode::from(63u8) }", 63),
            ("#![no_std]
              trait Output { type Value; }
              impl Output for () { type Value = i32; }
              fn main() -> <() as Output>::Value { 17 }", 17),
            ("#![no_std]
              trait Output { type Value; }
              impl Output for () { type Value = (); }
              fn main() -> <() as Output>::Value { () }", 0),
        ];
        for &(source, expected) in cases {
            crate::must_ok(fs::write(root.join("src/main.rs"), source), "write guest source");
            {
                let arena = HeapArena::new();
                let code = crate::must_ok(
                    drive(&command.build, Some(&command), &arena, heap),
                    "run guest",
                );
                assert_eq!(code, expected, "JIT: {source}");
            }
            {
                let arena = HeapArena::new();
                assert_eq!(crate::must_ok(drive(&build, None, &arena, heap), "build guest"), 0, "build: {source}");
            }
            let status = crate::must_ok(
                std::process::Command::new(&executable).status(),
                "run native executable",
            );
            assert_eq!(status.code(), Some(expected), "AOT: {source}");
        }

        crate::must_ok(fs::write(root.join("src/main.rs"), r#"
#![no_std]
#[export_name = "seed_collision"]
pub extern "C" fn function() {}
fn uncalled() {
    #[export_name = "seed_collision"]
    static DATA: i32 = 3;
}
fn main() {}
"#), "write conflicting exports");
        let arena = HeapArena::new();
        let result = drive(&build, None, &arena, heap);
        assert!(matches!(result, Err(BootstrapError::Front(msg))
            if msg.contains("duplicate native export") && msg.contains("seed_collision")));
    }
}
