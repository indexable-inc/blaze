//! Offline workspace unit-graph assembly, deterministic Kahn topological sorting, binary target
//! selection, and `--print-closure` formatting.

use core::fmt::Write as _;

use blaze_build::compiled_world::{DagBuilder, NodeId, PriorityMode, SchedulerError};
use blaze_manifest::layout::Units;
use blaze_manifest::lock::{Lock, LockId, LockSource};
use blaze_own::{Alloc, Bump, DropWith, LinearGuard, cap};
use crate::guarded::{Buffer, Text};
use blaze_scope::units::{Member, Origin, UnitCrates, unit_crates};
use blaze_toolchain::{Role, ToolchainView};
use blaze_unit_graph::{Ask, Scratch, Unit, UnitGraph, UnitId, UnitKind};

use crate::error::{BootstrapError, fmt_msg};

/// Scope derives syntax and implicit dependencies from the full pinned package edition.
/// Validate script dependencies before joining captures and adjust library cfgs and keys.
pub fn bootstrap_crates<'a>(
    graph: &'a UnitGraph<'_>,
    lock: &'a Lock<'_>,
    members: &[Member<'a>],
    pinned: ToolchainView<'a>,
    triple: &'a str,
    bump: Bump<'a>,
) -> Result<UnitCrates<'a>, BootstrapError<'a>> {
    let alloc = bump.alloc();
    // DEP_* comes from the consumer's active normal dependencies, absent
    // from the build-script unit's own build-dependency edges. Check the
    // resolved graph before scope drops build-only units. Until the capture
    // binds each producer's links name and target-specific output digest,
    // accepting even a previously empty metadata set could hide a new key.
    for consumer in graph.units.iter() {
        if consumer.build_script.is_none() {
            continue;
        }
        for dep in consumer.deps.iter() {
            let producer = graph.units.get(dep.unit.index()).ok_or_else(|| BootstrapError::UnitGraph(fmt_msg(
                format_args!("{}: invalid dependency u{}", consumer.name.as_str(), dep.unit.0), alloc,
            )))?;
            // A binary's edge to its own library supplies no DEP_*.
            if producer.package == consumer.package {
                continue;
            }
            if let Some(links) = producer.links.as_ref() {
                return Err(BootstrapError::Units(fmt_msg(
                    format_args!(
                        "{} build.rs: bootstrap cannot verify DEP_* metadata from {} (links = \"{}\")",
                        consumer.name.as_str(), producer.name.as_str(), links.as_str(),
                    ),
                    alloc,
                )));
            }
        }
    }
    let mut result = unit_crates(graph, lock, members, pinned, triple, alloc)
        .map_err(|err| BootstrapError::Units(fmt_msg(format_args!("{err}"), alloc)))?;
    if result.toolchain > result.crates.len() {
        return Err(BootstrapError::Units(fmt_msg(format_args!("invalid toolchain crate range"), alloc)));
    }
    for c in result.crates.iter_mut().take(result.toolchain) {
        if let Origin::Toolchain { krate, .. } = c.origin {
            if krate >= pinned.crate_count() {
                return Err(BootstrapError::Units(fmt_msg(format_args!("invalid toolchain crate {krate}"), alloc)));
            }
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
        }
    }
    Ok(result)
}

/// A manifest without a version can identify a path package only by a unique name.
pub fn find_path_lock_id<'a>(
    lock: &Lock<'_>,
    name: &str,
    version: Option<&str>,
    alloc: Alloc<'a>,
) -> Result<LockId, BootstrapError<'a>> {
    let mut matched: Option<LockId> = None;
    for id in lock.named(name) {
        let package = lock.package(id);
        if !matches!(package.source, LockSource::Path) {
            continue;
        }
        if let Some(want) = version {
            let written = fmt_msg(format_args!("{}", package.version), alloc);
            if written.as_str() != want {
                continue;
            }
        }
        if let Some(first) = matched {
            return Err(BootstrapError::Lock(fmt_msg(
                format_args!(
                    "ambiguous path package `{name}` in Cargo.lock at lines {} and {}",
                    lock.package(first).line, package.line,
                ),
                alloc,
            )));
        }
        matched = Some(id);
    }
    matched.ok_or_else(|| BootstrapError::Lock(match version {
        Some(want) => fmt_msg(format_args!("no path package `{name} {want}` in Cargo.lock"), alloc),
        None => fmt_msg(format_args!("no path package `{name}` in Cargo.lock"), alloc),
    }))
}

/// Resolve an unqualified --bin before unrelated members can unify features.
pub fn unique_bin_owner<'w, 'a>(
    ws: &'w Units<'_>, bin: &str, alloc: Alloc<'a>,
) -> Result<&'w str, BootstrapError<'a>> {
    let mut owner: Option<&'w str> = None;
    for member in ws.members.iter() {
        for target in member.bins.iter() {
            if target.name.as_str() == bin {
                if let Some(first) = owner {
                    return Err(BootstrapError::NoBinary(fmt_msg(
                        format_args!("binary `{bin}` belongs to both `{first}` and `{}`, pass -p <package>",
                            member.name.as_str()), alloc,
                    )));
                }
                owner = Some(member.name.as_str());
            }
        }
    }
    owner.ok_or_else(|| BootstrapError::NoBinary(fmt_msg(
        format_args!("no workspace member owns binary `{bin}`"), alloc,
    )))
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
        if package.map_or(false, |wanted| m.name.as_str() != wanted) {
            continue;
        }
        roots.push(find_path_lock_id(
            lock, m.name.as_str(), m.version.as_ref().map(|v| v.as_str()), alloc,
        )?);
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
    if u32::try_from(n).is_err() {
        return Err(BootstrapError::UnitGraph(fmt_msg(
            format_args!("unit count {n} exceeds the scheduler's u32 limit"),
            alloc,
        )));
    }

    // Equal weights leave the scheduler's ascending node ID as the only tie-breaker.
    let mut builder = DagBuilder::new_in(alloc);
    for i in 0..n {
        let node = builder.add_node(0);
        if usize::try_from(node.0) != Ok(i) {
            return Err(BootstrapError::UnitGraph(fmt_msg(
                format_args!("scheduler assigned node {} to unit {i}", node.0), alloc,
            )));
        }
    }
    let refused = |err: SchedulerError| {
        BootstrapError::UnitGraph(fmt_msg(format_args!("unit scheduling: {err}"), alloc))
    };
    for (i, unit) in graph.units.iter().enumerate() {
        let dependent = NodeId(u32::try_from(i).map_err(|_| BootstrapError::UnitGraph(fmt_msg(
            format_args!("unit index {i} exceeds u32"), alloc,
        )))?);
        for dep in unit.deps.iter() {
            builder.add_edge(NodeId(dep.unit.0), dependent).map_err(refused)?;
        }
        if let Some(script) = unit.build_script {
            builder.add_edge(NodeId(script.0), dependent).map_err(refused)?;
        }
    }

    let mut sched = match builder.build_scheduler(PriorityMode::Lpt) {
        Ok(sched) => sched,
        Err(err) => return Err(match err {
            SchedulerError::CycleDetected => with alloc = alloc { cycle_error(graph) },
            SchedulerError::UnknownNode(_) | SchedulerError::NodeLimit
            | SchedulerError::NotInFlight(_) | SchedulerError::CriticalPathOverflow(_) => refused(err),
        }),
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
    let invalid = |i: usize| BootstrapError::UnitGraph(fmt_msg(
        format_args!("unknown unit u{i} while identifying a cycle"), alloc,
    ));
    for root in 0..graph.units.len() {
        let Some(state) = resolved.get_mut(root) else { return invalid(root) };
        if state.is_some() {
            continue;
        }
        *state = Some(false);
        path.push((root, 0));
        while let Some((i, next)) = path.pop() {
            let Some(unit) = graph.units.get(i) else { return invalid(i) };
            let dependency = if next == unit.deps.len() {
                unit.build_script
            } else {
                unit.deps.get(next).map(|dep| dep.unit)
            };
            let Some(dep) = dependency else {
                let Some(state) = resolved.get_mut(i) else { return invalid(i) };
                *state = Some(true);
                continue;
            };
            let Some(state) = resolved.get_mut(dep.index()) else { return invalid(dep.index()) };
            match *state {
                Some(false) => path.clear(),
                Some(true) => path.push((i, next + 1)),
                None => {
                    path.push((i, next + 1));
                    *state = Some(false);
                    path.push((dep.index(), 0));
                }
            }
        }
    }

    let mut stuck = Text::new_in(alloc);
    for (state, unit) in resolved.iter().zip(graph.units.iter()) {
        if *state == Some(false) {
            if !stuck.is_empty() {
                stuck.push_str(", ");
            }
            stuck.push_str(unit.crate_name.as_str());
            stuck.push_str(" (");
            stuck.push_str(unit.name.as_str());
            stuck.push(')');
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
        if package.map_or(false, |pkg| unit.name.as_str() != pkg) {
            continue;
        }
        if bin.map_or(false, |wanted_bin| bin_name.as_str() != wanted_bin) {
            continue;
        }
        let id = u32::try_from(idx).map_err(|_| {
            BootstrapError::UnitGraph(fmt_msg(format_args!("binary unit index {idx} exceeds u32"), alloc))
        })?;
        with alloc = alloc { matches.push((UnitId(id), unit.name.as_str(), bin_name.as_str())); }
    }

    match matches.as_slice() {
        [] => Err(BootstrapError::NoBinary(fmt_msg(
            format_args!(
                "no binary target matched (package={package:?}, bin={bin:?}) among {} graph units",
                graph.units.len()
            ),
            alloc,
        ))),
        [only] => Ok(only.0),
        [..] => {
            let mut list = Text::new_in(alloc);
            for (i, &(_, pkg, name)) in matches.iter().enumerate() {
                if i > 0 {
                    list.push_str(", ");
                }
                list.push_str(pkg);
                list.push(':');
                list.push_str(name);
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
    lock: &Lock<'_>,
    topo: &[UnitId],
    selected_bin: Option<UnitId>,
    triple: &str,
    alloc: Alloc<'a>,
) -> Result<Text<'a>, BootstrapError<'a>> {
    let mut out = Text::new_in(alloc);
    let failed = |_: core::fmt::Error| BootstrapError::UnitGraph(fmt_msg(
        format_args!("cannot format unit graph"), alloc,
    ));
    writeln!(
        out,
        "blaze-bootstrap closure: {} units (target={triple}, resolver={:?})",
        topo.len(),
        graph.resolver
    )
    .map_err(failed)?;
    for (pos, &id) in topo.iter().enumerate() {
        let unit = graph.units.get(id.index()).ok_or_else(|| BootstrapError::UnitGraph(fmt_msg(
            format_args!("unknown closure unit u{}", id.0), alloc,
        )))?;
        let marker = if selected_bin == Some(id) { "*" } else { " " };
        let side = if unit.for_host { "host" } else { "target" };
        let kind = unit_kind_label(unit);
        write!(
            out,
            "{marker} [{pos:>3}] u{:03} {kind:<12} {side:<6} {} {} (crate={}, edition=",
            id.0,
            unit.name.as_str(),
            unit.version.as_str(),
            unit.crate_name.as_str(),
        )
        .map_err(failed)?;
        match unit.edition.blaze {
            Some(blaze) => out.push_str(blaze.manifest()),
            None => write!(out, "{}", unit.edition.syntax).map_err(failed)?,
        }
        write!(out, ", root={})", unit.root.as_str()).map_err(failed)?;
        if let Some(script) = unit.build_script {
            let effective = if unit.for_host { crate::target::TargetSpec::host_default().triple() } else { triple };
            let producer = graph.units.get(script.index()).ok_or_else(|| BootstrapError::UnitGraph(fmt_msg(
                format_args!("unknown build script u{}", script.0), alloc,
            )))?;
            let path = script_directory(unit, producer, lock, effective, alloc)?;
            write!(out, " build-script={path}/output").map_err(failed)?;
            // The closure probe precedes toolchain loading. A member macro's
            // dependency can also be instantiated on the WASI side.
            if unit.for_host {
                let wasm = script_directory(unit, producer, lock, blaze_scope::units::MACRO_TARGET, alloc)?;
                write!(out, " macro-build-script={wasm}/output").map_err(failed)?;
            }
        }
        if !unit.deps.is_empty() {
            out.push_str(" -> [");
            for (di, dep) in unit.deps.iter().enumerate() {
                if di > 0 {
                    out.push_str(", ");
                }
                write!(out, "{}=u{:03}", dep.name.as_str(), dep.unit.0)
                    .map_err(failed)?;
            }
            out.push(']');
        }
        out.push('\n');
    }
    Ok(out)
}

/// Formats a missing-manifest list from `blaze_unit_graph::PartialGraph` for error reporting.
pub fn format_missing_packages<'a>(
    lock: &Lock<'_>,
    missing: &[LockId],
    alloc: Alloc<'a>,
) -> Result<Text<'a>, BootstrapError<'a>> {
    let mut out = Text::new_in(alloc);
    let failed = |_: core::fmt::Error| BootstrapError::UnitGraph(fmt_msg(
        format_args!("cannot format unit graph"), alloc,
    ));
    for (i, &id) in missing.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let pkg = lock.packages.get(id.index()).ok_or_else(|| BootstrapError::UnitGraph(fmt_msg(
            format_args!("unknown lock package {}", id.index()), alloc,
        )))?;
        write!(out, "{} {}", pkg.name.as_str(), pkg.version)
            .map_err(failed)?;
    }
    Ok(out)
}

/// Stable unit category shared by closure diagnostics and script input keys.
pub fn unit_kind_label(unit: &Unit<'_>) -> &'static str {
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

/// Workspace paths are relative to the root and use forward slashes. Source
/// bytes are dropped after each hash update. Only manifest text must survive.
pub trait WorkspaceFs<'a> {
    type Bytes: core::ops::Deref<Target = [u8]>;
    fn read_file(&self, path: &str) -> Result<Self::Bytes, BootstrapError<'a>>;
    fn file_exists(&self, path: &str) -> Result<bool, BootstrapError<'a>>;
    /// Each entry is a single file name and a directory flag, in any order.
    fn list_dir(&self, path: &str) -> Result<&'a [(&'a str, bool)], BootstrapError<'a>>;
}

/// The stage table is shared by all compiled units of the workspace CLI.
pub struct StageEnvTable<'a> {
    pub vars: &'a [(&'a str, &'a str)],
}

pub struct ExtraCrateEnvs<'a> {
    pub by_crate: &'a [&'a [(&'a str, &'a str)]],
}

impl<'a> ExtraCrateEnvs<'a> {
    pub fn lookup(&self, krate: usize, name: &str) -> Option<&'a str> {
        for &(key, value) in self.vars_of(krate)?.iter().rev() {
            if key == name {
                return Some(value);
            }
        }
        None
    }

    pub fn vars_of(&self, krate: usize) -> Option<&'a [(&'a str, &'a str)]> {
        self.by_crate.get(krate).copied()
    }
}

/// Locator only. The required digest beside output binds the actual contents.
/// Library and binaries share the same capture, independent of UnitId numbering.
pub fn script_directory<'a>(
    unit: &Unit<'_>, script: &Unit<'_>, lock: &Lock<'_>, triple: &str, alloc: Alloc<'a>,
) -> Result<Text<'a>, BootstrapError<'a>> {
    let package = lock.packages.get(unit.package.index()).ok_or_else(|| BootstrapError::UnitGraph(fmt_msg(
        format_args!("{}: invalid script package {}", unit.name.as_str(), unit.package.index()), alloc,
    )))?;
    let mut key = blaze_ids::Hasher::new("blaze-bootstrap script locator 2");
    key.part(triple.as_bytes()).part(crate::target::TargetSpec::host_default().triple().as_bytes());
    key.part(&[u8::from(unit.for_host)]);
    key.part(unit.name.as_bytes()).part(unit.version.as_bytes());
    key.part(package.source_text.as_bytes()).part(script.root.as_bytes());
    for feature in script.features.iter() {
        key.part(feature.as_bytes());
    }
    Ok(fmt_msg(format_args!("build/{}", blaze_hex::Hex(&key.finish().0)), alloc))
}

/// Virtual child of each package, visible through scope's normal include resolver.
pub const OUT_MOUNT: &str = ".blaze-out";

/// Stage 0 has no build-script runner or native archive linker. Consume
/// precomputed Cargo instructions, refusing anything we cannot apply.
pub fn join_script<'a>(
    krate: &mut blaze_scope::units::UnitCrate<'a>, output: &'a str,
    capture: blaze_ids::ContentId, target: Option<crate::target::TargetSpec>, bump: Bump<'a>,
) -> Result<&'a [(&'a str, &'a str)], BootstrapError<'a>> {
    use crate::target::TargetSpec;
    let alloc = bump.alloc();
    let mut vars: Buffer<'a, (&'a str, &'a str)> = Buffer::new_in(alloc);
    let out = fmt_msg(format_args!("{}/{OUT_MOUNT}", krate.seen), alloc);
    // Match CrateEnv::joined. Later rustc-env pairs can override OUT_DIR,
    // but the verified generated files stay mounted under the package root.
    vars.push(("OUT_DIR", bump.alloc_str(out.as_str())));
    for (i, line) in output.lines().enumerate() {
        let Some(directive) = line.strip_prefix("cargo::").or_else(|| line.strip_prefix("cargo:")) else {
            continue;
        };
        let invalid = |why: &str| BootstrapError::Units(fmt_msg(
            format_args!("{} build.rs output line {}: {why}: {directive}", krate.name, i + 1), alloc,
        ));
        let (kind, value) = directive.split_once('=').ok_or_else(|| invalid("missing '='"))?;
        match kind {
            "rustc-env" => {
                let (name, val) = value.split_once('=').ok_or_else(|| invalid("expected NAME=value"))?;
                if name.is_empty() || value.contains('\0') {
                    return Err(invalid("invalid environment assignment"));
                }
                vars.push((name, val));
            }
            "rustc-cfg" => {
                let (name, val) = blaze_manifest::rustflags::cfg_spec(value, alloc)
                    .map_err(|err| BootstrapError::Units(fmt_msg(
                        format_args!("{} build.rs output line {}: invalid cfg atom {value}: {err:?}", krate.name, i + 1), alloc,
                    )))?;
                let value: Option<&'a str> = match val {
                    Some(v) => Some(bump.alloc_str(v.as_str())),
                    None => None,
                };
                let atom: (&'a str, Option<&'a str>) = (bump.alloc_str(name.as_str()), value);
                if !krate.cfg.contains(&atom) {
                    krate.cfg.push(atom);
                }
            }
            // Capture validation covers reruns. bootstrap_crates rejects
            // consumers of links metadata before any outputs are joined.
            "rerun-if-changed" | "rerun-if-env-changed" | "metadata" | "rustc-check-cfg" => {}
            "rustc-link-lib" => {
                // The native exporter already loads these libraries for every
                // image. Other libraries need native inputs unavailable here.
                let lib = value.strip_prefix("dylib=").unwrap_or(value);
                let loaded = match target {
                    Some(TargetSpec::MacosArm64) => matches!(lib, "System" | "c" | "m" | "pthread"),
                    // blaze-native/src/libraries.rs LINUX, restricted to the
                    // three base sonames loaded by blaze-export without native.
                    Some(TargetSpec::LinuxArm64 | TargetSpec::LinuxX86_64) => {
                        matches!(lib, "c" | "pthread" | "dl" | "rt" | "util" | "m" | "gcc_s")
                    }
                    None => false,
                };
                if !loaded {
                    return Err(invalid("native library unavailable to bootstrap"));
                }
            }
            _unsupported => return Err(invalid("unsupported build directive")),
        }
    }
    krate.cfg.sort_unstable();
    let mut key = blaze_ids::Hasher::new("blaze-bootstrap script outputs 2");
    key.id(&krate.key.0).part(out.as_bytes()).id(&capture);
    krate.key = blaze_id::CrateItemKey(key.finish());
    Ok(bump.alloc_slice_copy(vars.as_slice()))
}

// The CLI's dependency-free build script and the offline bootstrap have
// disjoint dependency graphs. producers.rs checks this table against
// build_id_graph.rs. Keep the domain tags, roots and driver order identical.
pub struct StageSpec {
    pub name: &'static str,
    pub env_var: &'static str,
    pub domain_tag: &'static str,
    pub root_crates: &'static [&'static str],
    pub cli_driver_files: &'static [&'static str],
}

const SCRIPT_FILES: &[&str] = &[
    "crates/blaze-cli/src/build_id_graph.rs",
    "crates/blaze-cli/src/engine_scripts.rs",
    "crates/blaze-cli/src/engine_script_reads.rs",
    "crates/blaze-cli/src/scripts.rs",
    "crates/blaze-cli/src/script_modules.rs",
    "crates/blaze-cli/src/macros.rs",
    "crates/blaze-cli/src/macro_files.rs",
    "crates/blaze-cli/src/proc_runner.rs",
    "crates/blaze-cli-core/src/proc_env.rs",
    "crates/blaze-cli-core/src/proc_callers.rs",
    "crates/blaze-cli/src/probe_checker.rs",
    "crates/blaze-cli/src/native_module_compile.rs",
    "crates/blaze-cli/src/sdk.rs",
    "crates/blaze-cli-source/src/sdk.rs",
    "crates/blaze-driver/src/edition.rs",
];

pub const SPECS: &[StageSpec] = &[
    StageSpec {
        name: "units",
        env_var: "BLAZE_STAGE_UNITS_DIGEST",
        domain_tag: "blaze-cli stage units",
        root_crates: &["blaze-manifest", "blaze-unit-graph", "blaze-fetch", "blaze-run", "blaze-drive", "blaze-paths", "blaze-toolchain", "blaze-world"],
        cli_driver_files: &[
            "crates/blaze-cli/src/units.rs",
            "crates/blaze-cli/src/engine_units.rs",
            "crates/blaze-cli/src/graph.rs",
            "crates/blaze-cli-inputs/src/graph_payload.rs",
            "crates/blaze-cli/src/fetch.rs",
            "crates/blaze-cli/src/engine_plan_cfg.rs",
            "crates/blaze-driver/src/edition.rs",
            "crates/blaze-driver/src/plan_cfg.rs",
            "crates/blaze-cli/src/engine_script_reads.rs",
            "crates/blaze-cli/src/test_args.rs",
            "crates/blaze-cli/src/test_drive.rs",
            "crates/blaze-cli/src/test_loop.rs",
            "crates/blaze-cli/src/test_cache.rs",
            "crates/blaze-cli/src/test_run.rs",
            "crates/blaze-cli/src/test_suite_cache.rs",
        ],
    },
    StageSpec {
        name: "lowering",
        env_var: "BLAZE_STAGE_LOWERING_DIGEST",
        domain_tag: "blaze-cli stage lowering",
        root_crates: &["blaze-zir", "parser", "blaze-lex", "blaze-surface", "edition"],
        cli_driver_files: &[],
    },
    StageSpec {
        name: "expander",
        env_var: "BLAZE_STAGE_EXPANDER_DIGEST",
        domain_tag: "blaze-cli stage expander",
        root_crates: &["blaze-expand", "blaze-scope", "blaze-drive"],
        cli_driver_files: &[
            "crates/blaze-cli/src/macros.rs",
            "crates/blaze-cli/src/names.rs",
            "crates/blaze-cli/src/names/scope.rs",
            "crates/blaze-cli/src/proc_runner.rs",
            "crates/blaze-cli-core/src/proc_env.rs",
            "crates/blaze-cli-core/src/proc_callers.rs",
            "crates/blaze-cli/src/macro_files.rs",
        ],
    },
    StageSpec {
        name: "file-items",
        env_var: "BLAZE_STAGE_FILE_ITEMS_DIGEST",
        domain_tag: "blaze-cli stage file-items",
        root_crates: &["blaze-zir", "blaze-lex", "blaze-surface", "blaze-scope", "blaze-drive", "blaze-lint"],
        cli_driver_files: &[
            "crates/blaze-cli/src/front_load.rs",
            "crates/blaze-cli-inputs/src/data_include.rs",
            "crates/blaze-cli/src/lints.rs",
            "crates/blaze-cli-lint/src/lints.rs",
            "crates/blaze-cli/src/engine_tasks.rs",
            "crates/blaze-cli/src/engine_outlines.rs",
            "crates/blaze-cli/src/sweep.rs",
            "crates/blaze-cli/src/multi_target.rs",
            "crates/blaze-driver/src/edition.rs",
        ],
    },
    StageSpec {
        name: "lint",
        env_var: "BLAZE_STAGE_LINT_DIGEST",
        domain_tag: "blaze-cli stage lint",
        root_crates: &["blaze-lint", "blaze-drive"],
        cli_driver_files: &[
            "crates/blaze-cli/src/engine_lints.rs",
            "crates/blaze-cli/src/lints.rs",
            "crates/blaze-cli-lint/src/lints.rs",
            "crates/blaze-driver/src/edition.rs",
        ],
    },
    // The narrow native_links::scope_table root is reflected in producers.rs.
    StageSpec {
        name: "names",
        env_var: "BLAZE_STAGE_NAMES_DIGEST",
        domain_tag: "blaze-cli stage names",
        root_crates: &["blaze-scope", "blaze-world", "blaze-expand", "blaze-drive", "blaze-native", "blaze-build-script"],
        cli_driver_files: &[
            "crates/blaze-cli/src/names.rs",
            "crates/blaze-cli/src/names/scope.rs",
            "crates/blaze-cli-records/src/sections.rs",
            "crates/blaze-cli-records/src/expansion_texts.rs",
            "crates/blaze-cli/src/names/failed_call.rs",
            "crates/blaze-cli/src/names/include_outside.rs",
            "crates/blaze-cli/src/names/module_missing.rs",
            "crates/blaze-cli/src/names/test_marks.rs",
            "crates/blaze-cli/src/engine_names.rs",
            "crates/blaze-cli/src/engine_scope_reads.rs",
            "crates/blaze-cli/src/run_names.rs",
            "crates/blaze-driver/src/edition.rs",
        ],
    },
    StageSpec {
        name: "heads",
        env_var: "BLAZE_STAGE_HEADS_DIGEST",
        domain_tag: "blaze-cli stage heads",
        root_crates: &["blaze-ladder", "blaze-surface", "blaze-impls", "blaze-ty", "blaze-effects", "blaze-drive"],
        cli_driver_files: &[
            "crates/blaze-cli/src/engine_heads.rs",
            "crates/blaze-cli/src/engine_heads_once.rs",
            "crates/blaze-cli/src/engine_head_consts.rs",
            "crates/blaze-cli/src/engine_head_notes.rs",
            "crates/blaze-cli/src/front_load.rs",
            "crates/blaze-cli-inputs/src/signature.rs",
            "crates/blaze-cli/src/engine_seeds.rs",
            "crates/blaze-cli/src/engine_check/global.rs",
            "crates/blaze-lazy-demand/src/lib.rs",
        ],
    },
    StageSpec {
        name: "body-checker",
        env_var: "BLAZE_STAGE_BODY_CHECKER_DIGEST",
        domain_tag: "blaze-cli stage body-checker",
        root_crates: &["blaze-ladder", "blaze-typeck", "blaze-borrow", "blaze-flow", "blaze-solve", "blaze-consteval", "blaze-effects", "blaze-drive"],
        cli_driver_files: &[
            "crates/blaze-cli/src/engine_bodies.rs",
            "crates/blaze-cli/src/engine_body_plan.rs",
            "crates/blaze-cli-records/src/unit.rs",
            "crates/blaze-cli/src/engine_body_facts.rs",
            "crates/blaze-cli/src/engine_body_record.rs",
            "crates/blaze-cli/src/engine_ready_check.rs",
            "crates/blaze-cli/src/front_load.rs",
            "crates/blaze-cli/src/body_types.rs",
            "crates/blaze-cli/src/body_types/covered.rs",
            "crates/blaze-cli-records/src/covered.rs",
            "crates/blaze-cli/src/job_texts.rs",
            "crates/blaze-cli/src/engine_shelf_pages.rs",
            "crates/blaze-cli/src/engine_listing_record.rs",
            "crates/blaze-cli-records/src/engine_listing_record.rs",
            "crates/blaze-cli/src/engine_member_rows.rs",
            "crates/blaze-cli-records/src/engine_member_rows.rs",
            "crates/blaze-cli/src/engine_members_record.rs",
            "crates/blaze-cli-records/src/engine_members_record.rs",
            "crates/blaze-cli/src/engine_check/demand.rs",
        ],
    },
    StageSpec {
        name: "code-builder",
        env_var: "BLAZE_STAGE_CODE_BUILDER_DIGEST",
        domain_tag: "blaze-cli stage code-builder",
        root_crates: &["blaze-ladder", "blaze-build", "blaze-lir", "blaze-emit", "blaze-tier", "blaze-code", "blaze-drive"],
        cli_driver_files: &[
            "crates/blaze-cli/src/build/mod.rs",
            "crates/blaze-cli/src/build/jit.rs",
            "crates/blaze-cli/src/build/lto.rs",
            "crates/blaze-cli/src/build/walk.rs",
            "crates/blaze-cli/src/build/walk_cache.rs",
            "crates/blaze-cli/src/code_pool/mod.rs",
            "crates/blaze-cli/src/code_pool/worker.rs",
            "crates/blaze-cli/src/code_pool/sched.rs",
            "crates/blaze-cli/src/code_pool/body_cache.rs",
            "crates/blaze-cli-store-ops/src/code_store.rs",
            "crates/blaze-cli/src/pgo_store.rs",
            "crates/blaze-cli-pgo/src/store.rs",
            "crates/blaze-cli-pgo/src/bundle_hot.rs",
            "crates/blaze-cli/src/program.rs",
            "crates/blaze-cli/src/code_pool/tile_worker.rs",
            "crates/blaze-cli/src/code_pool/reachable_wave.rs",
            "crates/blaze-cli/src/code_pool/procs.rs",
        ],
    },
    StageSpec {
        name: "native",
        env_var: "BLAZE_STAGE_NATIVE_DIGEST",
        domain_tag: "blaze-cli stage native",
        root_crates: &["blaze-native", "blaze-export", "blaze-build-script", "blaze-apple-sdk", "blaze-drive"],
        cli_driver_files: &[
            "crates/blaze-cli/src/engine_native.rs",
            "crates/blaze-cli/src/native_module_compile.rs",
            "crates/blaze-cli/src/native_runner_c.rs",
            "crates/blaze-cli-core/src/native_cc_cache.rs",
            "crates/blaze-cli/src/native_image.rs",
            "crates/blaze-cli/src/native_sysroot.rs",
            "crates/blaze-cli/src/sdk.rs",
            "crates/blaze-cli-source/src/sdk.rs",
            "crates/blaze-cli/src/build/link.rs",
            "crates/blaze-cli/src/build/assemble.rs",
            "crates/blaze-driver/src/edition.rs",
        ],
    },
    StageSpec {
        name: "scripts",
        env_var: "BLAZE_STAGE_SCRIPTS_DIGEST",
        domain_tag: "blaze-cli stage scripts",
        root_crates: &["blaze-proc-macro", "blaze-build-script", "blaze-apple-sdk", "blaze-drive"],
        cli_driver_files: SCRIPT_FILES,
    },
    StageSpec {
        name: "pack-file-items",
        env_var: "BLAZE_STAGE_PACK_FILE_ITEMS_DIGEST",
        domain_tag: "blaze-cli stage pack-file-items",
        root_crates: &["blaze-zir", "blaze-lex", "blaze-surface", "blaze-scope", "blaze-drive"],
        cli_driver_files: &[
            "crates/blaze-cli/src/front_load.rs",
            "crates/blaze-cli/src/engine_bodies.rs",
            "crates/blaze-cli/src/sweep.rs",
            "crates/blaze-driver/src/edition.rs",
            "crates/blaze-driver/src/plan_cfg.rs",
            "crates/blaze-driver/src/diag_witness.rs",
        ],
    },
    StageSpec {
        name: "lto-driver",
        env_var: "BLAZE_STAGE_LTO_DRIVER_DIGEST",
        domain_tag: "blaze-cli stage lto-driver",
        root_crates: &["blaze-ladder", "blaze-build", "blaze-lir", "blaze-emit", "blaze-tier", "blaze-code"],
        cli_driver_files: &[
            "crates/blaze-cli/src/build/mod.rs",
            "crates/blaze-cli/src/build/lto.rs",
            "crates/blaze-cli/src/build/walk.rs",
            "crates/blaze-cli/src/build/walk_cache.rs",
            "crates/blaze-cli/src/code_pool/mod.rs",
            "crates/blaze-cli/src/code_pool/worker.rs",
            "crates/blaze-cli/src/code_pool/sched.rs",
            "crates/blaze-cli/src/code_pool/body_cache.rs",
            "crates/blaze-cli-store-ops/src/code_store.rs",
            "crates/blaze-cli/src/pgo_store.rs",
            "crates/blaze-cli-pgo/src/store.rs",
        ],
    },
    StageSpec {
        name: "scripts-driver",
        env_var: "BLAZE_STAGE_SCRIPTS_DRIVER_DIGEST",
        domain_tag: "blaze-cli stage scripts-driver",
        root_crates: &["blaze-proc-macro", "blaze-build-script", "blaze-apple-sdk"],
        cli_driver_files: SCRIPT_FILES,
    },
];

#[derive(Clone, Copy)]
struct Digest([u8; 32]);
type StageMap<'a, K, V> = blaze_own::BTreeMap<K, V, Bump<'a>>;

/// Tokenize a logical assignment or header. Preserve quoted keys (especially
/// target predicates) as single tokens and join multiline tables and arrays.
/// Return the value offset for assignments, or zero for a header or end of input.
fn statement<'a>(input: &mut &'a str, tokens: &mut cap::Vec<&'a str>)
    -> Option<usize> using alloc: Alloc<'_>
{
    tokens.clear();
    let mut value_start: usize = 0;
    let mut depth = 0usize;
    while !input.is_empty() {
        let source = *input;
        let first = *source.as_bytes().first()?;
        let len = match first {
            b'#' => source.find('\n').unwrap_or(source.len()),
            b'\n' if depth == 0 && !tokens.is_empty() => break,
            b' ' | b'\r' | b'\t' | b'\n' => 1,
            b'\'' | b'"' => {
                let mut end: usize = 1;
                loop {
                    let byte = *source.as_bytes().get(end)?;
                    if byte == first { break; }
                    if first == b'"' && byte == b'\\' {
                        end += 1;
                    }
                    end += 1;
                }
                end + 1
            }
            b'[' | b'{' => {
                depth += 1;
                1
            }
            b']' | b'}' => {
                depth = depth.checked_sub(1)?;
                1
            }
            b'.' | b'=' | b',' => 1,
            other => {
                if other.is_ascii_control() {
                    return None;
                }
                let mut end: usize = 1;
                while let Some(byte) = source.as_bytes().get(end) {
                    if b" \r\t\n#[]{}.=,".contains(byte) { break; }
                    end += 1;
                }
                end
            }
        };
        if first != b'#' && !first.is_ascii_whitespace() {
            tokens.push(source.get(..len)?);
            if first == b'=' && value_start == 0 {
                value_start = tokens.len();
            }
        }
        *input = source.get(len..)?;
    }
    (depth == 0).then_some(value_start)
}

fn bare(token: &str) -> &str {
    let mut text = token;
    while let Some(rest) = text.strip_prefix('"').or_else(|| text.strip_prefix('\'')) {
        text = rest;
    }
    while let Some(rest) = text.strip_suffix('"').or_else(|| text.strip_suffix('\'')) {
        text = rest;
    }
    text
}

struct Manifest<'a> {
    name: Option<&'a str>,
    // Target-specific declarations may reuse an alias for different packages.
    packages: StageMap<'a, (usize, &'a str), &'a str>,
    paths: StageMap<'a, (usize, &'a str), &'a str>,
}

fn manifest<'a>(
    mut input: &'a str,
    inherited: &StageMap<'a, &'a str, &'a str>,
    bump: Bump<'a>,
) -> Option<Manifest<'a>> {
    let mut result = Manifest {
        name: None,
        packages: StageMap::new_in(bump),
        paths: StageMap::new_in(bump),
    };
    let alloc = bump.alloc();
    let mut section = LinearGuard::new(cap::Vec::<&'a str>::new(), |v| v.drop_in_bump());
    let mut line = LinearGuard::new(cap::Vec::<&'a str>::new(), |v| v.drop_in_bump());
    let mut table: usize = 0;
    while !input.is_empty() {
        let value_start = with alloc = alloc { statement(&mut input, &mut line) }?;
        if line.is_empty() {
            break;
        }
        if let ["[", keys @ .., "]"] = line.as_slice() {
            table += 1;
            section.clear();
            with alloc = alloc {
                for &key in keys {
                    section.push(bare(key));
                }
            }
            continue;
        }
        if value_start == 0 {
            return None;
        }
        let key = bare(*line.first()?);
        let value = line.get(value_start..)?;
        let (alias, fields) = match section.as_slice() {
            ["package"] if key == "name" => {
                result.name = Some(bare(*value.first()?));
                continue;
            }
            ["dependencies" | "build-dependencies"]
            | ["target", ".", _, ".", "dependencies" | "build-dependencies"]
            | ["workspace", ".", "dependencies"] => (key, line.get(1..)?),
            ["dependencies" | "build-dependencies", ".", name]
            | ["target", ".", _, ".", "dependencies" | "build-dependencies", ".", name]
            | ["workspace", ".", "dependencies", ".", name] => (*name, line.as_slice()),
            [..] => continue,
        };
        let mut explicit_package = None;
        let mut from_workspace = false;
        for field in fields.windows(3) {
            if let [name, "=", value] = field {
                let name = bare(*name);
                if name == "package" {
                    explicit_package = Some(bare(*value));
                } else if name == "path" {
                    result.paths.insert((table, alias), bare(*value));
                } else if name == "workspace" && *value == "true" {
                    from_workspace = true;
                }
            }
        }
        let package = result.packages.entry((table, alias)).or_insert(alias);
        if let Some(real) = explicit_package {
            *package = real;
        } else if from_workspace {
            *package = *inherited.get(alias)?;
        }
    }
    Some(result)
}

fn invalid_manifest<'a>(path: &str, bump: Bump<'a>) -> BootstrapError<'a> {
    BootstrapError::Layout(fmt_msg(format_args!("invalid CLI stage manifest {path}"), bump.alloc()))
}

fn read_manifest<'a>(
    bytes: &[u8],
    path: &str,
    inherited: &StageMap<'a, &'a str, &'a str>,
    bump: Bump<'a>,
) -> Result<Manifest<'a>, BootstrapError<'a>> {
    let text = core::str::from_utf8(bytes).map_err(|err| BootstrapError::Layout(fmt_msg(
        format_args!("invalid CLI stage manifest {path}: {err:?}"), bump.alloc(),
    )))?;
    manifest(bump.alloc_str(text), inherited, bump).ok_or_else(|| invalid_manifest(path, bump))
}

fn joined<'a>(dir: &str, name: &str, bump: Bump<'a>) -> &'a str {
    let mut text = blaze_own::String::new_in(bump);
    text.push_str(dir);
    if !dir.is_empty() && !dir.ends_with('/') {
        text.push('/');
    }
    text.push_str(name);
    text.into_bump_str()
}

// Compare like Path::components, but keep the original spelling for hashing.
fn stage_components(path: &str) -> impl Iterator<Item = &str> {
    path.split('/').enumerate().filter_map(|(index, part)| {
        (!part.is_empty() && (index == 0 || part != ".")).then_some(part)
    })
}

fn stage_components_cmp(a: &str, b: &str) -> core::cmp::Ordering {
    use core::cmp::Ordering;
    let mut a = stage_components(a);
    let mut b = stage_components(b);
    loop {
        match (a.next(), b.next()) {
            (Some(x), Some(y)) => {
                if x < y {
                    return Ordering::Less;
                }
                if x > y {
                    return Ordering::Greater;
                }
            }
            (Some(_), None) => return Ordering::Greater,
            (None, Some(_)) => return Ordering::Less,
            (None, None) => return Ordering::Equal,
        }
    }
}

fn stage_components_eq(a: &str, b: &str) -> bool {
    stage_components_cmp(a, b) == core::cmp::Ordering::Equal
}

fn trim_dir(mut path: &str) -> &str {
    loop {
        path = path.trim_end_matches('/');
        match path.strip_suffix("/.") {
            Some(prefix) => path = prefix,
            None => return path,
        }
    }
}

/// Resolve a member-relative path lexically. No path can escape the workspace.
fn member_dir<'a>(base: &'a str, local: &'a str, bump: Bump<'a>) -> Option<&'a str> {
    if local.starts_with('/') {
        return None;
    }
    let mut dir = blaze_own::String::from_str_in(base, bump);
    for part in local.split('/') {
        if part.is_empty() || part == "." {
            continue;
        }
        if part == ".." {
            let path = trim_dir(dir.as_str());
            if path.is_empty() {
                return None;
            }
            let end = trim_dir(path.get(..path.rfind('/').unwrap_or(0))?).len();
            dir.truncate(end);
        } else {
            if !dir.is_empty() && !dir.ends_with('/') {
                dir.push('/');
            }
            dir.push_str(part);
        }
    }
    Some(dir.into_bump_str())
}

fn crate_digest<'a>(
    fs: &impl WorkspaceFs<'a>,
    name: &str,
    dir: &str,
    manifest_bytes: &[u8],
    bump: Bump<'a>,
) -> Result<Digest, BootstrapError<'a>> {
    let mut hash = StageHasher::new();
    hash.part(b"blaze-cli crate sources").part(name.as_bytes()).part(manifest_bytes);
    let alloc = bump.alloc();
    let mut files = LinearGuard::new(cap::Vec::<&'a str>::new(), |v| v.drop_in_bump());
    let mut pending = LinearGuard::new(cap::Vec::<&'a str>::new(), |v| v.drop_in_bump());
    let build = joined(dir, "build.rs", bump);
    if fs.file_exists(build)? {
        with alloc = alloc { files.push(build); }
    }
    with alloc = alloc { pending.push(joined(dir, "src", bump)); }
    if name == "blaze-fetch" {
        with alloc = alloc { files.push(joined(dir, "corrections.json", bump)); }
    } else if name == "blaze-toolchain" {
        with alloc = alloc { files.push(joined(dir, "PINNED", bump)); }
    } else if name == "blaze-pins" {
        with alloc = alloc {
            files.extend_from_slice(&[
                "pins/toolchain", "pins/rust.txt", "pins/llvm.json", "pins/clang.json",
                "pins/answers/clang.json", "pins/base-tools.json", "pins/answers/rustc.json",
            ]);
        }
    } else if name == "blaze-proc-macro" {
        with alloc = alloc { pending.push("library/proc_macro/src/bridge"); }
    }
    while let Some(folder) = pending.pop() {
        for &(entry, directory) in fs.list_dir(folder)? {
            let path = joined(folder, entry, bump);
            if directory {
                with alloc = alloc { pending.push(path); }
            } else {
                with alloc = alloc { files.push(path); }
            }
        }
    }
    // PathBuf compares components: foo/bar sorts before foo.rs.
    files.sort_unstable_by(|a, b| stage_components_cmp(a, b));
    files.dedup();
    for &file in files.iter() {
        if file.contains('\\') {
            let mut text = LinearGuard::new(cap::String::new(), |s| s.drop_in_bump());
            with alloc = alloc {
                for ch in file.chars() {
                    text.push(if ch == '\\' { '/' } else { ch });
                }
            }
            hash.part(text.as_bytes());
        } else {
            hash.part(file.as_bytes());
        }
        let source = fs.read_file(file)?;
        hash.part(&source);
    }
    Ok(hash.finalize())
}

struct StageCrate<'a> {
    dir: &'a str,
    digest: Digest,
    edges: &'a [(&'a str, &'a str)],
}

/// Resolve only the union of the stage closures. Parse and hash every crate
/// once, including optional, build and target-specific local dependencies.
fn stage_crates<'a>(
    fs: &impl WorkspaceFs<'a>,
    workspace: Manifest<'a>,
    bump: Bump<'a>,
) -> Result<StageMap<'a, &'a str, StageCrate<'a>>, BootstrapError<'a>> {
    let mut indexed: StageMap<'a, &'a str, &'a str> = StageMap::new_in(bump);
    let mut inherited: StageMap<'a, &'a str, &'a str> = StageMap::new_in(bump);
    for (key, &local) in workspace.paths.iter() {
        let name = *workspace.packages.get(key).ok_or_else(|| invalid_manifest("Cargo.toml", bump))?;
        // Path::join preserves the workspace path verbatim, including a leading "./".
        if local.starts_with('/') || local.split('/').any(|part| part == "..") {
            return Err(invalid_manifest("Cargo.toml", bump));
        }
        if indexed.insert(name, local)
            .map_or(false, |other| !stage_components_eq(other, local))
        {
            return Err(invalid_manifest("Cargo.toml", bump));
        }
    }
    for (&(_, key), &value) in workspace.packages.iter() {
        inherited.insert(key, value);
    }
    let alloc = bump.alloc();
    let mut pending = LinearGuard::new(cap::Vec::<(&'a str, &'a str)>::new(), |v| v.drop_in_bump());
    let mut edges = LinearGuard::new(cap::Vec::<(&'a str, &'a str)>::new(), |v| v.drop_in_bump());
    for spec in SPECS {
        for &name in spec.root_crates {
            let &dir = indexed.get(name).ok_or_else(|| BootstrapError::Layout(fmt_msg(
                format_args!("missing CLI stage crate {name} in Cargo.toml"), bump.alloc(),
            )))?;
            with alloc = alloc { pending.push((name, dir)); }
        }
    }
    let mut crates: StageMap<'a, &'a str, StageCrate<'a>> = StageMap::new_in(bump);
    while let Some((name, dir)) = pending.pop() {
        if let Some(previous) = crates.get(name) {
            if !stage_components_eq(previous.dir, dir) {
                return Err(invalid_manifest(joined(dir, "Cargo.toml", bump), bump));
            }
            continue;
        }
        let path = joined(dir, "Cargo.toml", bump);
        let bytes = fs.read_file(path)?;
        let member = read_manifest(&bytes, path, &inherited, bump)?;
        if member.name != Some(name) {
            return Err(invalid_manifest(path, bump));
        }
        edges.clear();
        for (key, &dependency) in member.packages.iter() {
            let next = if let Some(&local) = member.paths.get(key) {
                member_dir(dir, local, bump).ok_or_else(|| invalid_manifest(path, bump))?
            } else if let Some(&local) = indexed.get(dependency) {
                local
            } else {
                continue;
            };
            with alloc = alloc { edges.push((dependency, next)); }
        }
        let stored = bump.alloc_slice_copy(edges.as_slice());
        with alloc = alloc { pending.extend_from_slice(stored); }
        let digest = crate_digest(fs, name, dir, &bytes, bump)?;
        crates.insert(name, StageCrate { dir, digest, edges: stored });
    }
    Ok(crates)
}

/// Compute the compile-time environment in build-script order. Each section
/// of the hash is length framed, including nested binary digests.
pub fn compute_cli_stage_envs<'a>(
    fs: &impl WorkspaceFs<'a>,
    bump: Bump<'a>,
) -> Result<StageEnvTable<'a>, BootstrapError<'a>> {
    let root = fs.read_file("Cargo.toml")?;
    let inherited: StageMap<'a, &'a str, &'a str> = StageMap::new_in(bump);
    let workspace = read_manifest(&root, "Cargo.toml", &inherited, bump)?;
    let mut manifests = StageHasher::new();
    let cli = fs.read_file("crates/blaze-cli/Cargo.toml")?;
    manifests.part(&root).part(&cli);
    let manifest_digest = manifests.finalize();
    let crates = stage_crates(fs, workspace, bump)?;
    let mut drivers: StageMap<'a, &'a str, Digest> = StageMap::new_in(bump);
    let alloc = bump.alloc();
    let mut vars = LinearGuard::new(cap::Vec::<(&'a str, &'a str)>::new(), |v| v.drop_in_bump());
    let mut pending = LinearGuard::new(cap::Vec::<&'a str>::new(), |v| v.drop_in_bump());
    with alloc = alloc { vars.push(("BLAZE_STAGE_SCHEMA", "1")); }
    for spec in SPECS {
        let mut hash = StageHasher::new();
        hash.part(spec.domain_tag.as_bytes()).part(spec.name.as_bytes()).part(&manifest_digest.0);
        let mut closure: StageMap<'a, &'a str, Digest> = StageMap::new_in(bump);
        with alloc = alloc { pending.extend_from_slice(spec.root_crates); }
        while let Some(name) = pending.pop() {
            let krate = crates.get(name).ok_or_else(|| BootstrapError::Layout(fmt_msg(
                format_args!("missing CLI stage dependency {name}"), bump.alloc(),
            )))?;
            if closure.insert(name, krate.digest).is_none() {
                for &(edge, _) in krate.edges {
                    with alloc = alloc { pending.push(edge); }
                }
            }
        }
        for (&name, digest) in closure.iter() {
            hash.part(b"crate").part(name.as_bytes()).part(&digest.0);
        }
        for &file in spec.cli_driver_files {
            let digest = if let Some(&stored) = drivers.get(file) {
                stored
            } else {
                let mut driver = StageHasher::new();
                let source = fs.read_file(file)?;
                driver.part(b"blaze-cli driver source").part(&source);
                let digest = driver.finalize();
                drivers.insert(file, digest);
                digest
            };
            hash.part(b"driver").part(file.as_bytes()).part(&digest.0);
        }
        let mut hex = [0u8; 64];
        let value = blaze_hex::encode_array_str(&hash.finalize().0, &mut hex);
        with alloc = alloc { vars.push((spec.env_var, bump.alloc_str(value))); }
    }
    Ok(StageEnvTable { vars: bump.alloc_slice_copy(vars.as_slice()) })
}

// FIPS 180-4 SHA-256, identical to the dependency-free build script.
const H0: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

const RC: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

struct StageHasher {
    iv: [u32; 8],
    buf: [u8; 64],
    used: usize,
    total_bytes: u64,
}

fn len_u64(len: usize) -> u64 {
    let raw = len.to_le_bytes();
    let mut padded = [0u8; 8];
    for (dst, &byte) in padded.iter_mut().zip(raw.iter()) {
        *dst = byte;
    }
    u64::from_le_bytes(padded)
}

impl StageHasher {
    fn new() -> Self {
        Self { iv: H0, buf: [0u8; 64], used: 0, total_bytes: 0 }
    }

    fn part(&mut self, bytes: &[u8]) -> &mut Self {
        let len_prefix = len_u64(bytes.len()).to_be_bytes();
        self.push_bytes(&len_prefix);
        self.push_bytes(bytes);
        self
    }

    fn push_bytes(&mut self, mut slice: &[u8]) {
        self.total_bytes = self.total_bytes.wrapping_add(len_u64(slice.len()));
        while !slice.is_empty() {
            // Each full block resets used to zero. Both splits are bounded by
            // the smaller of the remaining block space and remaining input.
            let (_, room) = self.buf.split_at_mut(self.used);
            let n = room.len().min(slice.len());
            let (input, rest) = slice.split_at(n);
            room.split_at_mut(n).0.copy_from_slice(input);
            self.used += n;
            slice = rest;
            if self.used == 64 {
                let block = self.buf;
                self.absorb_block(&block);
                self.used = 0;
            }
        }
    }

    fn absorb_block(&mut self, block: &[u8; 64]) {
        let mut words = [0u32; 64];
        for (word, chunk) in words.iter_mut().zip(block.chunks_exact(4)) {
            let mut bytes = [0u8; 4];
            bytes.copy_from_slice(chunk);
            *word = u32::from_be_bytes(bytes);
        }
        // Each window holds the preceding 16 schedule words and one output.
        let mut window: &mut [u32] = &mut words;
        while let [w0, w1, _, _, _, _, _, _, _, w9, _, _, _, _, w14, _, next, ..] = window {
            let s0 = w1.rotate_right(7) ^ w1.rotate_right(18) ^ (*w1 >> 3);
            let s1 = w14.rotate_right(17) ^ w14.rotate_right(19) ^ (*w14 >> 10);
            *next = w0.wrapping_add(s0).wrapping_add(*w9).wrapping_add(s1);
            window = window.split_at_mut(1).1;
        }
        let mut v = self.iv;
        for (&word, &constant) in words.iter().zip(RC.iter()) {
            let [a, b, c, d, e, f, g, h] = v;
            let sigma1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ (!e & g);
            let temp1 = h
                .wrapping_add(sigma1)
                .wrapping_add(ch)
                .wrapping_add(constant)
                .wrapping_add(word);
            let sigma0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = sigma0.wrapping_add(maj);
            v = [temp1.wrapping_add(temp2), a, b, c, d.wrapping_add(temp1), e, f, g];
        }
        for (lane, &value) in self.iv.iter_mut().zip(v.iter()) {
            *lane = lane.wrapping_add(value);
        }
    }

    fn finalize(mut self) -> Digest {
        let bit_len = self.total_bytes.wrapping_mul(8).to_be_bytes();
        let zero_pad = [0u8; 64];
        self.push_bytes(&[0x80]);
        let pad_len = if self.used <= 56 { 56 - self.used } else { 120 - self.used };
        self.push_bytes(zero_pad.split_at(pad_len).0);
        self.push_bytes(&bit_len);
        let mut digest = [0u8; 32];
        for (chunk, &word) in digest.chunks_exact_mut(4).zip(self.iv.iter()) {
            chunk.copy_from_slice(&word.to_be_bytes());
        }
        Digest(digest)
    }
}

#[cfg(test)]
#[test]
fn path_lock_selection_requires_one_matching_version() {
    let arena = blaze_own::HeapArena::new();
    let alloc = arena.alloc();
    let lock = Lock::read(br#"
version = 4
[[package]]
name = "demo"
version = "1.0.0"
[[package]]
name = "demo"
version = "2.0.0"
source = "registry+https://example.com/index"
[[package]]
name = "demo"
version = "2.0.0"
[[package]]
name = "only"
version = "1.0.0"
"#, alloc).unwrap_or_else(|why| panic!("lock fixture: {why:?}"));
    assert!(matches!(find_path_lock_id(&lock, "demo", Some("2.0.0"), alloc), Ok(LockId(2))));
    assert!(matches!(find_path_lock_id(&lock, "only", None, alloc), Ok(LockId(3))));
    assert!(find_path_lock_id(&lock, "demo", None, alloc).is_err());
    assert!(find_path_lock_id(&lock, "only", Some("2.0.0"), alloc).is_err());
    assert!(find_path_lock_id(&lock, "missing", None, alloc).is_err());

    // Identical path identities are rejected before the selector sees a lock.
    assert!(Lock::read(br#"
version = 4
[[package]]
name = "duplicate"
version = "1.0.0"
[[package]]
name = "duplicate"
version = "1.0.0"
"#, alloc).is_err());
}

#[cfg(test)]
#[test]
fn sha256_two_block_padding() {
    // FIPS 180-4's 448-bit test message, split across updates.
    let mut hash = StageHasher::new();
    hash.push_bytes(b"abcdbcdecdefdefgefghfghighij");
    hash.push_bytes(b"hijkijkljklmklmnlmnomnopnopq");
    assert_eq!(hash.finalize().0, [
        0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8,
        0xe5, 0xc0, 0x26, 0x93, 0x0c, 0x3e, 0x60, 0x39,
        0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67,
        0xf6, 0xec, 0xed, 0xd4, 0x19, 0xdb, 0x06, 0xc1,
    ]);
}
