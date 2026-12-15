//! Offline workspace unit-graph assembly, deterministic Kahn topological sorting, binary target
//! selection, and `--print-closure` formatting.

use core::fmt::Write as _;

use blaze_build::compiled_world::{DagBuilder, NodeId, PriorityMode, SchedulerError};
use blaze_manifest::layout::Units;
use blaze_manifest::lock::{Lock, LockId, LockSource};
use blaze_own::{Alloc, Bump, DropWith, LinearGuard, Vec, cap};
use crate::guarded::{Buffer, Text};
use blaze_scope::units::{Member, Origin, UnitCrates, unit_crates};
use blaze_toolchain::{Role, ToolchainView};
use blaze_toolchain::record::{self, CrateIn, TargetIn, UnitIn};
use blaze_unit_graph::{Ask, Scratch, Unit, UnitGraph, UnitId, UnitKind, implicit};
use edition::{BlazeEdition, PackageEdition};

use crate::error::{BootstrapError, fmt_msg};

fn syntax_year(edition: edition::Edition) -> &'static str {
    match edition {
        edition::Edition::Edition2015 => "2015",
        edition::Edition::Edition2018 => "2018",
        edition::Edition::Edition2021 => "2021",
        edition::Edition::Edition2024 => "2024",
    }
}

/// Scope's toolchain reader takes only Rust syntax years, even for a Blaze package.
/// Give it the syntax of each verified row, then attach the package's actual prelude
/// and language defaults before resolution. Keep the pinned view for all pack reads.
pub fn bootstrap_crates<'a>(
    graph: &'a UnitGraph<'_>,
    lock: &'a Lock<'_>,
    members: &[Member<'a>],
    pinned: ToolchainView<'a>,
    triple: &'a str,
    bump: Bump<'a>,
) -> Result<UnitCrates<'a>, BootstrapError<'a>> {
    let alloc = bump.alloc();
    let syntax = with alloc = alloc { syntax_view(pinned, triple, bump) }?;
    let mut result = unit_crates(graph, lock, members, syntax, triple, alloc)
        .map_err(|err| BootstrapError::Units(fmt_msg(format_args!("{err}"), alloc)))?;
    // Macro-side toolchain dependencies always receive Rust std, as do proc macros.
    for c in &mut result.crates[..result.toolchain] {
        if let Origin::Toolchain { krate, .. } = c.origin {
            let row = pinned.krate(krate);
            // The shelf records the target default. Compile library sources
            // with the binary's actual panic strategy (TargetSpec and Adts).
            for (name, value) in c.cfg.iter_mut() {
                if *name == "panic" && *value != Some("abort") {
                    *value = Some("abort");
                    let mut key = blaze_ids::Hasher::new("blaze-bootstrap panic abort 1");
                    key.update(&c.key.0.0);
                    key.update(triple.as_bytes());
                    c.key = blaze_id::CrateItemKey(key.finish());
                }
            }
            if row.role == Role::Std {
                // library/std/build.rs emits this unconditionally. On the supported
                // macOS and Linux targets it is the only build-script cfg; without
                // it the embedded backtrace sources try to import std from itself.
                c.cfg.push(("backtrace_in_libstd", None));
                let mut key = blaze_ids::Hasher::new("blaze-bootstrap std backtrace_in_libstd 1");
                key.update(&c.key.0.0);
                key.update(triple.as_bytes());
                c.key = blaze_id::CrateItemKey(key.finish());
            }
            let edition = PackageEdition::of_manifest(row.edition).map_err(|err| {
                BootstrapError::Toolchain(fmt_msg(
                    format_args!("crate `{}` edition `{}`: {err}", row.lib, row.edition),
                    alloc,
                ))
            })?;
            if edition.is_blaze() && !c.implicit.proc_macro {
                c.implicit = implicit(edition, &UnitKind::Lib);
            }
        }
    }
    Ok(result)
}

/// Re-encode with the typed record API so indices, cfgs, implicit edges and pack
/// identities stay intact. This in-memory view is never published to the shelf.
fn syntax_view<'a>(
    pinned: ToolchainView<'a>,
    target: &str,
    bump: Bump<'a>,
) -> Result<ToolchainView<'a>, BootstrapError<'a>> using alloc: Alloc<'a> {
    if !pinned.crates().any(|c| matches!(BlazeEdition::of_manifest(c.edition), Ok(Some(_)))) {
        return Ok(pinned);
    }
    let mut crates = LinearGuard::new(cap::Vec::new(), move |v| v.drop_with(alloc));
    for c in pinned.crates() {
        // Preserve unknown spellings so scope rejects them exactly when reached.
        // The shelf may also contain crates exclusive to unrelated targets.
        let edition = match BlazeEdition::of_manifest(c.edition) {
            Ok(Some(blaze)) => syntax_year(blaze.rust()),
            Ok(None) | Err(_) => c.edition,
        };
        crates.push(CrateIn {
            name: c.name, version: c.version, edition,
            lib: c.lib, root: c.root,
            dir: c.dir, role: c.role, pack_kind: c.pack_kind, pack_len: c.pack_len, pack: c.pack,
        });
    }
    let mut targets = LinearGuard::new(cap::Vec::new(), move |v| v.drop_with(alloc));
    for triple in pinned.triples() {
        if triple != target && triple != blaze_toolchain::MACRO_TRIPLE {
            continue;
        }
        let mut units: Vec<UnitIn<'_>, Bump<'_>> = Vec::new_in(bump);
        for row in pinned.units(triple).expect("verified target has a unit range") {
            let mut features: Vec<&str, Bump<'_>> = Vec::new_in(bump);
            features.extend(row.features());
            let mut deps: Vec<(&str, u32), Bump<'_>> = Vec::new_in(bump);
            deps.extend(row.deps());
            units.push(UnitIn {
                krate: row.krate, kind: row.kind, for_host: row.for_host, root: row.root,
                features: features.into_bump_slice(), deps: deps.into_bump_slice(), sysroot: row.sysroot,
            });
        }
        let mut cfg: Vec<(&str, Option<&str>), Bump<'_>> = Vec::new_in(bump);
        cfg.extend(pinned.cfg(triple).expect("verified target has a cfg range"));
        targets.push(TargetIn { triple, units: units.into_bump_slice(), cfg: cfg.into_bump_slice() });
    }
    let refused = |err: record::RecordRefused| BootstrapError::Toolchain(fmt_msg(
        format_args!("toolchain syntax view: {err}"), alloc,
    ));
    // The record and its owner live in the same bump as the returned view.
    let encoded = record::write(crates.as_slice(), targets.as_slice(), bump.alloc()).map_err(refused)?;
    let bytes = bump.alloc_val(Buffer::from_cap(encoded, bump.alloc())).as_slice();
    ToolchainView::open(bytes, ToolchainView::id_of_bytes(bytes)).map_err(refused)
}

/// Builds the [`Ask`] selecting root packages for `blaze-unit-graph::Resolution`.
///
/// When `package` is `Some(name)`, only that workspace member is rooted; otherwise every path
/// member present in `lock` is rooted so default binary selection can discover workspace binaries.
pub fn build_ask<'a>(
    ws: &Units<'_>,
    lock: &Lock<'_>,
    package: Option<&str>,
    alloc: Alloc<'a>,
) -> Result<Ask<'a>, BootstrapError<'a>> {
    let mut roots = with alloc = alloc { Scratch::from_iter(core::iter::empty()) };
    for m in ws.members.iter() {
        if package.is_some_and(|wanted| m.name.as_str() != wanted) {
            continue;
        }
        let Some(id) = lock
            .named(m.name.as_str())
            .find(|id| matches!(lock.package(*id).source, LockSource::Path))
        else {
            return Err(BootstrapError::Lock(fmt_msg(
                format_args!(
                    "workspace member `{}` is not listed as a path package in Cargo.lock",
                    m.name.as_str()
                ),
                alloc,
            )));
        };
        roots.push(id);
    }
    if roots.is_empty() {
        return Err(match package {
            Some(wanted) => BootstrapError::NoBinary(fmt_msg(
                format_args!("package `{wanted}` not found among workspace members"),
                alloc,
            )),
            None => BootstrapError::NoBinary(fmt_msg(
                format_args!("workspace contains no member packages"),
                alloc,
            )),
        });
    }
    Ok(Ask {
        roots,
        features: with alloc = alloc { Scratch::from_iter(core::iter::empty()) },
        all_features: false,
        no_default_features: false,
        tests: false,
    })
}

/// Returns the deterministic topological order of `graph.units` (dependencies before dependents),
/// breaking ties by ascending [`UnitId`]. Refuses cycles with [`BootstrapError::Cycle`].
pub fn topo_sort<'a>(
    graph: &UnitGraph<'_>,
    alloc: Alloc<'a>,
) -> Result<Buffer<'a, UnitId>, BootstrapError<'a>> {
    let n = graph.units.len();
    if n > u32::MAX as usize {
        return Err(BootstrapError::UnitGraph(fmt_msg(
            format_args!("unit count {n} exceeds the scheduler's u32 limit"),
            alloc,
        )));
    }

    // Equal weights leave the scheduler's ascending node ID as the only tie-breaker.
    let mut builder = DagBuilder::new_in(alloc);
    for i in 0..n {
        let node = builder.add_node(0);
        assert!(node.0 as usize == i, "DAG node IDs must match unit ordinals");
    }
    let refused = |err: SchedulerError| {
        BootstrapError::UnitGraph(fmt_msg(format_args!("unit scheduling: {err}"), alloc))
    };
    for (i, unit) in graph.units.iter().enumerate() {
        let dependent = NodeId(i as u32);
        for dep in unit.deps.iter() {
            builder.add_edge(NodeId(dep.unit.0), dependent).map_err(refused)?;
        }
        if let Some(script) = unit.build_script {
            builder.add_edge(NodeId(script.0), dependent).map_err(refused)?;
        }
    }

    let mut sched = match builder.build_scheduler(PriorityMode::Lpt) {
        Ok(sched) => sched,
        Err(SchedulerError::CycleDetected) => return Err(with alloc = alloc { cycle_error(graph) }),
        Err(err) => return Err(refused(err)),
    };
    let mut order = Buffer::with_capacity_in(n, alloc);
    while let Some(node) = sched.poll_ready() {
        order.push(UnitId(node.0));
        sched.complete(node).map_err(refused)?;
    }
    if !sched.is_finished() {
        return Err(BootstrapError::UnitGraph(fmt_msg(
            format_args!("unit scheduler stopped after {} of {n} units", order.len()),
            alloc,
        )));
    }
    Ok(order)
}

// The scheduler validates all endpoints but returns no partial order on a cycle.
// Recover the blocked units, including dependents of cycles, only for the diagnostic.
#[cold]
fn cycle_error<'a>(graph: &UnitGraph<'_>) -> BootstrapError<'a> using alloc: Alloc<'a> {
    // Visit each dependency once. An unfinished unit is either on the current
    // path or already blocked. Reaching either blocks the entire active path.
    let mut resolved = LinearGuard::new(
        cap::Vec::<Option<bool>>::from_elem(None, graph.units.len()),
        move |v| v.drop_with(alloc),
    );
    let mut path = LinearGuard::new(cap::Vec::<(usize, usize)>::new(), move |v| v.drop_with(alloc));
    for root in 0..graph.units.len() {
        if resolved[root].is_some() {
            continue;
        }
        resolved[root] = Some(false);
        path.push((root, 0));
        while let Some((i, next)) = path.pop() {
            let unit = &graph.units[i];
            let dependency = if next == unit.deps.len() {
                unit.build_script
            } else {
                unit.deps.get(next).map(|dep| dep.unit)
            };
            let Some(dep) = dependency else {
                resolved[i] = Some(true);
                continue;
            };
            match resolved[dep.index()] {
                Some(false) => path.clear(),
                Some(true) => path.push((i, next + 1)),
                None => {
                    path.push((i, next + 1));
                    resolved[dep.index()] = Some(false);
                    path.push((dep.index(), 0));
                }
            }
        }
    }

    let mut stuck = Text::new_in(alloc);
    for (i, unit) in graph.units.iter().enumerate() {
        if resolved[i] == Some(false) {
            if !stuck.is_empty() {
                stuck.push_str(", ");
            }
            write!(stuck, "{} ({})", unit.crate_name.as_str(), unit.name.as_str())
                .expect("formatting into Text cannot fail");
        }
    }
    BootstrapError::Cycle(fmt_msg(format_args!("cycle involving units: {stuck}"), alloc))
}

/// Selects the target binary [`UnitId`] to compile and link given optional `-p` and `--bin`.
pub fn select_target_bin<'a>(
    graph: &UnitGraph<'_>,
    package: Option<&str>,
    bin: Option<&str>,
    alloc: Alloc<'a>,
) -> Result<UnitId, BootstrapError<'a>> {
    let mut matches = LinearGuard::new(cap::Vec::new(), move |v| v.drop_with(alloc));
    for (idx, unit) in graph.units.iter().enumerate() {
        if unit.for_host {
            continue;
        }
        let UnitKind::Bin(ref bin_name) = unit.kind else {
            continue;
        };
        if package.is_some_and(|pkg| unit.name.as_str() != pkg) {
            continue;
        }
        if bin.is_some_and(|wanted_bin| bin_name.as_str() != wanted_bin) {
            continue;
        }
        let id = u32::try_from(idx).map_err(|_| {
            BootstrapError::UnitGraph(fmt_msg(format_args!("binary unit index {idx} exceeds u32"), alloc))
        })?;
        with alloc = alloc { matches.push((UnitId(id), unit.name.as_str(), bin_name.as_str())); }
    }

    match matches.len() {
        0 => Err(BootstrapError::NoBinary(fmt_msg(
            format_args!(
                "no binary target matched (package={package:?}, bin={bin:?}) among {} graph units",
                graph.units.len()
            ),
            alloc,
        ))),
        1 => Ok(matches[0].0),
        _ => {
            let mut list = Text::new_in(alloc);
            for (i, &(_, pkg, name)) in matches.iter().enumerate() {
                if i > 0 {
                    list.push_str(", ");
                }
                write!(list, "{pkg}:{name}").expect("formatting into Text cannot fail");
            }
            Err(BootstrapError::NoBinary(fmt_msg(
                format_args!("multiple binary targets match ({list}); pass -p <package> and/or --bin <name>"),
                alloc,
            )))
        }
    }
}

/// Returns the binary name of a selected `UnitKind::Bin` unit.
pub fn bin_name_of<'g>(graph: &'g UnitGraph<'_>, unit: UnitId) -> Option<&'g str> {
    match graph.units.get(unit.index())?.kind {
        UnitKind::Bin(ref name) => Some(name.as_str()),
        UnitKind::Lib
        | UnitKind::ProcMacro
        | UnitKind::BuildScript
        | UnitKind::Test { .. }
        | UnitKind::IntegrationTest(_)
        | UnitKind::Example(_)
        | UnitKind::Bench(_) => None,
    }
}

/// Formats the topological unit closure for `--print-closure`.
pub fn format_closure<'a>(
    graph: &UnitGraph<'_>,
    topo: &[UnitId],
    selected_bin: Option<UnitId>,
    triple: &str,
    alloc: Alloc<'a>,
) -> Text<'a> {
    let mut out = Text::new_in(alloc);
    writeln!(
        out,
        "blaze-bootstrap closure: {} units (target={triple}, resolver={:?})",
        topo.len(),
        graph.resolver
    )
    .expect("formatting into Text cannot fail");
    for (pos, &id) in topo.iter().enumerate() {
        let unit = &graph.units[id.index()];
        let marker = if selected_bin == Some(id) { "*" } else { " " };
        let side = if unit.for_host { "host" } else { "target" };
        let kind = unit_kind_label(unit);
        let edition = match unit.edition.blaze {
            Some(blaze) => blaze.manifest(),
            None => syntax_year(unit.edition.syntax),
        };
        write!(
            out,
            "{marker} [{pos:>3}] u{:03} {kind:<12} {side:<6} {} {} (crate={}, edition={}, root={})",
            id.0,
            unit.name.as_str(),
            unit.version.as_str(),
            unit.crate_name.as_str(),
            edition,
            unit.root.as_str(),
        )
        .expect("formatting into Text cannot fail");
        if !unit.deps.is_empty() {
            out.push_str(" -> [");
            for (di, dep) in unit.deps.iter().enumerate() {
                if di > 0 {
                    out.push_str(", ");
                }
                write!(out, "{}=u{:03}", dep.name.as_str(), dep.unit.0)
                    .expect("formatting into Text cannot fail");
            }
            out.push(']');
        }
        out.push('\n');
    }
    out
}

/// Formats a missing-manifest list from `blaze_unit_graph::PartialGraph` for error reporting.
pub fn format_missing_packages<'a>(
    lock: &Lock<'_>,
    missing: &[LockId],
    alloc: Alloc<'a>,
) -> Text<'a> {
    let mut out = Text::new_in(alloc);
    for (i, &id) in missing.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let pkg = lock.package(id);
        write!(out, "{} {}", pkg.name.as_str(), pkg.version)
            .expect("formatting into Text cannot fail");
    }
    out
}

fn unit_kind_label(unit: &Unit<'_>) -> &'static str {
    match unit.kind {
        UnitKind::Lib => "lib",
        UnitKind::ProcMacro => "proc-macro",
        UnitKind::Bin(_) => "bin",
        UnitKind::BuildScript => "build-script",
        UnitKind::Test { .. } => "test",
        UnitKind::IntegrationTest(_) => "integ-test",
        UnitKind::Example(_) => "example",
        UnitKind::Bench(_) => "bench",
    }
}
