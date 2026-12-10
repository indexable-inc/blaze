//! Offline workspace unit-graph assembly, deterministic Kahn topological sorting, binary target
//! selection, and `--print-closure` formatting.

use core::fmt::Write as _;

use blaze_manifest::layout::Units;
use blaze_manifest::lock::{Lock, LockId, LockSource};
use blaze_own::{AString, AVec, Alloc};
use blaze_unit_graph::{Ask, Unit, UnitGraph, UnitId, UnitKind};

use crate::error::{BootstrapError, fmt_msg};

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
    let mut roots = AVec::new_in(alloc);
    for m in ws.members.iter() {
        if let Some(wanted) = package
            && m.name.as_str() != wanted
        {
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
        features: AVec::new_in(alloc),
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
) -> Result<AVec<'a, UnitId>, BootstrapError<'a>> {
    let n = graph.units.len();
    let mut indegree = AVec::with_capacity_in(n, alloc);
    indegree.resize(n, 0u32);

    // Reverse adjacency: dep -> list of units that depend on `dep`.
    let mut rev_counts = AVec::with_capacity_in(n, alloc);
    rev_counts.resize(n, 0usize);
    for (u_idx, unit) in graph.units.iter().enumerate() {
        for dep in unit.deps.iter() {
            let d = dep.unit.index();
            if d < n {
                indegree[u_idx] += 1;
                rev_counts[d] += 1;
            }
        }
        if let Some(bs) = unit.build_script {
            let b = bs.index();
            if b < n {
                indegree[u_idx] += 1;
                rev_counts[b] += 1;
            }
        }
    }

    // Prefix offsets for flat CSR reverse-dependency array (zero per-node Vecs).
    let mut rev_off = AVec::with_capacity_in(n + 1, alloc);
    let mut total_edges = 0usize;
    for &c in rev_counts.iter() {
        rev_off.push(total_edges);
        total_edges += c;
    }
    rev_off.push(total_edges);

    let mut rev_cursor = AVec::with_capacity_in(n, alloc);
    rev_cursor.extend_from_slice(&rev_off[..n]);
    let mut rev_adj = AVec::with_capacity_in(total_edges, alloc);
    rev_adj.resize(total_edges, 0usize);

    for (u_idx, unit) in graph.units.iter().enumerate() {
        for dep in unit.deps.iter() {
            let d = dep.unit.index();
            if d < n {
                let slot = rev_cursor[d];
                rev_adj[slot] = u_idx;
                rev_cursor[d] = slot + 1;
            }
        }
        if let Some(bs) = unit.build_script {
            let b = bs.index();
            if b < n {
                let slot = rev_cursor[b];
                rev_adj[slot] = u_idx;
                rev_cursor[b] = slot + 1;
            }
        }
    }

    // Ready set maintained in descending order so `pop()` always yields the smallest UnitId.
    let mut ready = AVec::with_capacity_in(n, alloc);
    for (idx, &deg) in indegree.iter().enumerate() {
        if deg == 0 {
            ready.push(idx);
        }
    }
    ready.sort_unstable_by_key(|&idx| core::cmp::Reverse(idx));

    let mut order = AVec::with_capacity_in(n, alloc);
    while let Some(u_idx) = ready.pop() {
        order.push(UnitId(u32::try_from(u_idx).unwrap_or(u32::MAX)));
        let start = rev_off[u_idx];
        let end = rev_off[u_idx + 1];
        for &dependent in &rev_adj[start..end] {
            indegree[dependent] -= 1;
            if indegree[dependent] == 0 {
                // Insert keeping descending order so pop() returns minimum UnitId.
                let pos = ready.partition_point(|&existing| existing > dependent);
                ready.insert_shift(pos, dependent);
            }
        }
    }

    if order.len() != n {
        let mut stuck = AString::new_in(alloc);
        let mut first = true;
        for (idx, &deg) in indegree.iter().enumerate() {
            if deg > 0 {
                if !first {
                    stuck.push_str(", ");
                }
                first = false;
                let u = &graph.units[idx];
                write!(stuck, "{} ({})", u.crate_name.as_str(), u.name.as_str())
                    .expect("formatting into AString cannot fail");
            }
        }
        return Err(BootstrapError::Cycle(fmt_msg(
            format_args!("cycle involving units: {stuck}"),
            alloc,
        )));
    }

    Ok(order)
}

/// Selects the target binary [`UnitId`] to compile and link given optional `-p` and `--bin`.
pub fn select_target_bin<'a>(
    graph: &UnitGraph<'_>,
    package: Option<&str>,
    bin: Option<&str>,
    alloc: Alloc<'a>,
) -> Result<UnitId, BootstrapError<'a>> {
    let mut matches = AVec::new_in(alloc);
    for (idx, unit) in graph.units.iter().enumerate() {
        if unit.for_host {
            continue;
        }
        let UnitKind::Bin(ref bin_name) = unit.kind else {
            continue;
        };
        if let Some(pkg) = package
            && unit.name.as_str() != pkg
        {
            continue;
        }
        if let Some(wanted_bin) = bin
            && bin_name.as_str() != wanted_bin
        {
            continue;
        }
        matches.push((UnitId(u32::try_from(idx).unwrap_or(u32::MAX)), unit.name.as_str(), bin_name.as_str()));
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
            let mut list = AString::new_in(alloc);
            for (i, &(_, pkg, name)) in matches.iter().enumerate() {
                if i > 0 {
                    list.push_str(", ");
                }
                write!(list, "{pkg}:{name}").expect("formatting into AString cannot fail");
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
) -> AString<'a> {
    let mut out = AString::new_in(alloc);
    writeln!(
        out,
        "blaze-bootstrap closure: {} units (target={triple}, resolver={:?})",
        topo.len(),
        graph.resolver
    )
    .expect("formatting into AString cannot fail");
    for (pos, &id) in topo.iter().enumerate() {
        let unit = &graph.units[id.index()];
        let marker = if selected_bin == Some(id) { "*" } else { " " };
        let side = if unit.for_host { "host" } else { "target" };
        let kind = unit_kind_label(unit);
        write!(
            out,
            "{marker} [{pos:>3}] u{:03} {kind:<12} {side:<6} {} {} (crate={}, edition={:?}, root={})",
            id.0,
            unit.name.as_str(),
            unit.version.as_str(),
            unit.crate_name.as_str(),
            unit.edition.syntax,
            unit.root.as_str(),
        )
        .expect("formatting into AString cannot fail");
        if !unit.deps.is_empty() {
            out.push_str(" -> [");
            for (di, dep) in unit.deps.iter().enumerate() {
                if di > 0 {
                    out.push_str(", ");
                }
                write!(out, "{}=u{:03}", dep.name.as_str(), dep.unit.0)
                    .expect("formatting into AString cannot fail");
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
) -> AString<'a> {
    let mut out = AString::new_in(alloc);
    for (i, &id) in missing.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let pkg = lock.package(id);
        write!(out, "{} {}", pkg.name.as_str(), pkg.version.as_str())
            .expect("formatting into AString cannot fail");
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
