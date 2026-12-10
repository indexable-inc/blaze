//! Offline crate name resolution and macro expansion over `blaze-scope` (`Serial`, zero network,
//! zero CAS store).

use core::fmt::Write as _;

use blaze_own::{AString, Alloc, Bump};
use blaze_scope::resolve::{CrateNames, Names, SourceTexts, resolve_crates};
use blaze_scope::task::{Loc, Serial};
use blaze_scope::units::{Origin, UnitCrates};
use blaze_surface::{PathKind, ScopeError};
use blaze_unit_graph::UnitId;

use crate::error::{BootstrapError, fmt_msg};

/// Summary counts from a verified offline workspace name-resolution pass.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScopeSummary {
    pub crates: usize,
    pub toolchain_crates: usize,
    pub workspace_crates: usize,
    pub modules: usize,
    pub items: usize,
}

/// Runs deterministic single-threaded offline name resolution over `crates` and `sources`.
pub fn resolve_workspace<'a, S: SourceTexts<'a>>(
    crates: &'a UnitCrates<'a>,
    sources: &S,
    bump: Bump<'a>,
) -> Result<Names<'a>, BootstrapError<'a>> {
    let alloc = bump.alloc();
    let inputs = crates.checked_inputs().map_err(|refused| {
        BootstrapError::Units(fmt_msg(format_args!("{}", refused.why), alloc))
    })?;
    resolve_crates(&inputs, crates.sysroot, sources, &Serial, bump).map_err(|err| {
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
    let mut modules = 0usize;
    let mut items = 0usize;
    let mut err_count = 0usize;
    let mut report = AString::new_in(alloc);

    const MAX_REPORTED: usize = 32;

    for (k, c) in names.crates().iter().enumerate() {
        modules += names.modules(k).count();
        items += names.items(k).count();

        if k < crates.toolchain || c.implicit.proc_macro {
            continue;
        }
        for done in c.done.values() {
            let mpath = c.path_of(done.scope.module).unwrap_or("<root>");
            for error in done.scope.errors.iter() {
                err_count += 1;
                if err_count <= MAX_REPORTED {
                    format_scope_error(&mut report, c, done.scope.module, mpath, error);
                }
            }
        }
    }

    if err_count > 0 {
        if err_count > MAX_REPORTED {
            writeln!(report, "  ... and {} more scope error(s)", err_count - MAX_REPORTED)
                .expect("formatting into AString cannot fail");
        }
        return Err(BootstrapError::ScopeErrors(report));
    }

    Ok(ScopeSummary {
        crates: names.crates().len(),
        toolchain_crates: crates.toolchain,
        workspace_crates: names.crates().len().saturating_sub(crates.toolchain),
        modules,
        items,
    })
}

fn format_scope_error(
    out: &mut AString<'_>,
    c: &CrateNames<'_>,
    module: blaze_id::ItemKey,
    mpath: &str,
    error: &ScopeError<&str, blaze_surface::Path<'_, &str>>,
) {
    match error {
        ScopeError::Import { site, path, segment, why } => {
            let fragment = site.expansion.unwrap_or(module);
            let loc = c
                .tables
                .use_locs
                .get(&fragment)
                .and_then(|locs| locs.get(site.index as usize).copied());
            write!(out, "  {}: ", c.name).expect("formatting into AString cannot fail");
            write_loc(out, c, mpath, loc);
            out.push_str(": unresolved import `");
            write_path(out, path.kind, &path.segments);
            writeln!(out, "` at segment {segment} ({why:?})")
                .expect("formatting into AString cannot fail");
        }
        ScopeError::Macro { call, path, segment, why } => {
            let loc = c.tables.calls.get(call).map(|src| src.loc);
            write!(out, "  {}: ", c.name).expect("formatting into AString cannot fail");
            write_loc(out, c, mpath, loc);
            out.push_str(": unresolved macro `");
            write_path(out, path.kind, &path.segments);
            writeln!(out, "!` at segment {segment} ({why:?})")
                .expect("formatting into AString cannot fail");
        }
        ScopeError::ExternCrate { name } => {
            writeln!(out, "  {}: {mpath}: extern crate `{name}` not found", c.name)
                .expect("formatting into AString cannot fail");
        }
        ScopeError::RestrictedNotAncestor { path } => {
            write!(out, "  {}: {mpath}: visibility path `", c.name)
                .expect("formatting into AString cannot fail");
            write_path(out, path.kind, &path.segments);
            out.push_str("` is not an ancestor module\n");
        }
        ScopeError::Duplicate { ns, name, .. } => {
            writeln!(out, "  {}: {mpath}: duplicate {ns:?} definition `{name}`", c.name)
                .expect("formatting into AString cannot fail");
        }
        ScopeError::WiderReexport { ns, name, .. } => {
            writeln!(out, "  {}: {mpath}: re-export of private {ns:?} item `{name}`", c.name)
                .expect("formatting into AString cannot fail");
        }
        ScopeError::Ambiguous { ns, name, kind, .. } => {
            writeln!(out, "  {}: {mpath}: ambiguous {ns:?} `{name}` ({kind:?})", c.name)
                .expect("formatting into AString cannot fail");
        }
        ScopeError::Inconsistent { ns, name, .. } => {
            writeln!(out, "  {}: {mpath}: inconsistent {ns:?} resolution for `{name}`", c.name)
                .expect("formatting into AString cannot fail");
        }
        ScopeError::RecursionLimit { call } => {
            let loc = c.tables.calls.get(call).map(|src| src.loc);
            write!(out, "  {}: ", c.name).expect("formatting into AString cannot fail");
            write_loc(out, c, mpath, loc);
            out.push_str(": macro recursion limit exceeded\n");
        }
        ScopeError::Refused { call, name, why } => {
            let loc = c.tables.calls.get(call).map(|src| src.loc);
            write!(out, "  {}: ", c.name).expect("formatting into AString cannot fail");
            write_loc(out, c, mpath, loc);
            writeln!(out, ": macro `{name}` refused ({why:?})")
                .expect("formatting into AString cannot fail");
        }
    }
}

fn write_loc(out: &mut AString<'_>, c: &CrateNames<'_>, mpath: &str, loc: Option<Loc>) {
    match loc.and_then(|l| c.line_of(l)) {
        Some((file, line)) => {
            write!(out, "{}:{line}", file.shown).expect("formatting into AString cannot fail");
        }
        None => out.push_str(mpath),
    }
}

fn write_path(out: &mut AString<'_>, kind: PathKind, segments: &[&str]) {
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
