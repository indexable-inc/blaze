//! Typed, lossless error reporting across every Stage-1 bootstrap compiler phase.

use core::fmt;

use blaze_own::AString;

/// Stage-1 bootstrap failure naming the exact phase and underlying diagnostic.
#[derive(Debug)]
pub enum BootstrapError<'a> {
    /// Invalid or missing CLI argument.
    Cli(AString<'a>),
    /// Unsupported or unknown target triple.
    Target(AString<'a>),
    /// Workspace manifest layout error (`blaze-manifest::layout`).
    Layout(AString<'a>),
    /// `Cargo.lock` parsing or missing-lockfile error (`blaze-manifest::lock`).
    Lock(AString<'a>),
    /// Unit graph resolution error (`blaze-unit-graph`).
    UnitGraph(AString<'a>),
    /// One or more locked packages lacked offline source packs.
    MissingManifests(AString<'a>),
    /// Dependency cycle detected during topological unit sorting.
    Cycle(AString<'a>),
    /// Requested `-p`/`--bin` target was missing or ambiguous.
    NoBinary(AString<'a>),
    /// Sysroot toolchain shelf or manifest error (`blaze-toolchain`).
    Toolchain(AString<'a>),
    /// Crate graph assembly error (`blaze-scope::units`).
    Units(AString<'a>),
    /// Name resolution engine error (`blaze-scope::resolve`).
    Scope(AString<'a>),
    /// Unresolved imports, macros, or extern crates in workspace units.
    ScopeErrors(AString<'a>),
    /// Front-end item indexing, signature lowering, or body lowering error.
    Front(AString<'a>),
    /// Per-body type checker error or type diagnostics (`blaze-typeck`).
    Typeck(AString<'a>),
    /// Checked body -> AIR -> LIR lowering error (`blaze-build`).
    Build(AString<'a>),
    /// Compiled-world column construction or validation failed.
    World(blaze_build::compiled_world::WorldFormatError),
    /// Native machine-code emission error (`blaze-emit`).
    Emit(AString<'a>),
    /// `bzcode10` record declaration, sealing, or read-back error (`blaze-tier`).
    Record(AString<'a>),
    /// Standalone executable linking error (`blaze-export`).
    Export(AString<'a>),
    /// Post-link Mach-O/ELF structural verification error (`blaze-export::check`).
    Check(AString<'a>),
    /// Host filesystem or process IO error (from the thin OS driver).
    Io(AString<'a>),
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

/// Formats an arbitrary `core::fmt::Arguments` into a caller-allocated `AString`.
pub fn fmt_msg<'a>(args: fmt::Arguments<'_>, alloc: blaze_own::Alloc<'a>) -> AString<'a> {
    let mut out = AString::new_in(alloc);
    fmt::Write::write_fmt(&mut out, args).expect("formatting into AString cannot fail");
    out
}
