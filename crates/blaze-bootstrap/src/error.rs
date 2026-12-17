//! Typed, lossless error reporting across every Stage-1 bootstrap compiler phase.

use core::fmt;

use crate::guarded::Text;

/// Stage-1 bootstrap failure naming the exact phase and underlying diagnostic.
#[derive(Debug)]
pub enum BootstrapError<'a> {
    /// Invalid or missing CLI argument.
    Cli(Text<'a>),
    /// Unsupported or unknown target triple.
    Target(Text<'a>),
    /// Workspace manifest layout error (`blaze-manifest::layout`).
    Layout(Text<'a>),
    /// `Cargo.lock` parsing or missing-lockfile error (`blaze-manifest::lock`).
    Lock(Text<'a>),
    /// Unit graph resolution error (`blaze-unit-graph`).
    UnitGraph(Text<'a>),
    /// One or more locked packages lacked offline source packs.
    MissingManifests(Text<'a>),
    /// Dependency cycle detected during topological unit sorting.
    Cycle(Text<'a>),
    /// Requested `-p`/`--bin` target was missing or ambiguous.
    NoBinary(Text<'a>),
    /// Sysroot toolchain shelf or manifest error (`blaze-toolchain`).
    Toolchain(Text<'a>),
    /// Crate graph assembly error (`blaze-scope::units`).
    Units(Text<'a>),
    /// Name resolution engine error (`blaze-scope::resolve`).
    Scope(Text<'a>),
    /// Unresolved imports, macros, or extern crates in workspace units.
    ScopeErrors(Text<'a>),
    /// Front-end item indexing, signature lowering, or body lowering error.
    Front(Text<'a>),
    /// Per-body type checker error or type diagnostics (`blaze-typeck`).
    Typeck(Text<'a>),
    /// Checked body -> AIR -> LIR lowering error (`blaze-build`).
    Build(Text<'a>),
    /// Compiled-world column construction or validation failed.
    World(blaze_build::compiled_world::WorldFormatError),
    /// Native machine-code emission error (`blaze-emit`).
    Emit(Text<'a>),
    /// `bzcode10` record declaration, sealing, or read-back error (`blaze-tier`).
    Record(Text<'a>),
    /// Standalone executable linking error (`blaze-export`).
    Export(Text<'a>),
    /// Post-link Mach-O/ELF structural verification error (`blaze-export::check`).
    Check(Text<'a>),
    /// Host filesystem or process IO error (from the thin OS driver).
    Io(Text<'a>),
}

impl fmt::Display for BootstrapError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Cli(msg) => write!(f, "cli error: {msg}"),
            Self::Target(msg) => write!(f, "target error: {msg}"),
            Self::Layout(msg) => write!(f, "workspace layout error: {msg}"),
            Self::Lock(msg) => write!(f, "lockfile error: {msg}"),
            Self::UnitGraph(msg) => write!(f, "unit graph error: {msg}"),
            Self::MissingManifests(msg) => write!(f, "missing offline manifests: {msg}"),
            Self::Cycle(msg) => write!(f, "unit graph cycle: {msg}"),
            Self::NoBinary(msg) => write!(f, "binary target error: {msg}"),
            Self::Toolchain(msg) => write!(f, "sysroot toolchain error: {msg}"),
            Self::Units(msg) => write!(f, "crate list error: {msg}"),
            Self::Scope(msg) => write!(f, "scope resolution error: {msg}"),
            Self::ScopeErrors(msg) => write!(f, "unresolved names in workspace:\n{msg}"),
            Self::Front(msg) => write!(f, "front-end error: {msg}"),
            Self::Typeck(msg) => write!(f, "type-check error: {msg}"),
            Self::Build(msg) => write!(f, "AIR/LIR build error: {msg}"),
            Self::World(err) => write!(f, "compiled world error: {err}"),
            Self::Emit(msg) => write!(f, "machine-code emit error: {msg}"),
            Self::Record(msg) => write!(f, "code record error: {msg}"),
            Self::Export(msg) => write!(f, "executable link error: {msg}"),
            Self::Check(msg) => write!(f, "binary verification error: {msg}"),
            Self::Io(msg) => write!(f, "io error: {msg}"),
        }
    }
}

impl core::error::Error for BootstrapError<'_> {}

/// Formats an arbitrary `core::fmt::Arguments` into a caller-allocated `Text`.
pub fn fmt_msg<'a>(args: fmt::Arguments<'_>, alloc: blaze_own::Alloc<'a>) -> Text<'a> {
    let mut out = Text::new_in(alloc);
    append_msg(&mut out, args);
    out
}

/// Text accepts every string, but a diagnostic's Display implementation can fail.
pub fn append_msg(out: &mut Text<'_>, args: fmt::Arguments<'_>) {
    if fmt::Write::write_fmt(out, args).is_err() {
        out.push_str(" [diagnostic formatting failed]");
    }
}
