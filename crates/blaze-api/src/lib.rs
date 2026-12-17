//! Canonical LLM/REPL-first Typed Request/Response ADT and strict JSON/TAB codecs for `blaze`.
//!
//! Design principles:
//! - **Zero aliases**: every command (`"check"`, `"build"`, `"run"`, `"test"`, `"why"`), target
//!   (`"workspace"`, `"package"`, `"bin"`, `"test"`), compile mode (`"jit"`, `"experimental_aot"`),
//!   and why query (`"summary"`, `"top"`, `"wasted"`, `"target"`) has one canonical spelling.
//! - **Illegal combinations unrepresentable**: `opt_all` exists only on
//!   [`CompileMode::ExperimentalAot`], `eager` exists only on [`CompileMode::Jit`], `mode` is
//!   required on [`Request::Build`] (no implicit default), and `limit` exists only on ranked
//!   [`WhyQuery`] variants while `target` exists only on [`WhyQuery::Target`].
//! - **Strict decoding with dotted paths**: built on [`blaze_json`] and [`blaze_data::Cursor`],
//!   refusing unknown keys (with typo suggestions), missing required fields, duplicate keys, wrong
//!   JSON types, out-of-range integers, and unknown variant tags with exact dotted paths (e.g.
//!   `mode`, `mode.kind`, `query.limit`).
//! - **Deterministic canonical encoding**: compact UTF-8 JSON with sorted keys
//!   ([`blaze_json::WriteOptions::COMPACT`]), shared directly by `blaze repl`, `blaze rpc`, and
//!   `blaze mcp`, plus LLM-dense [`blaze_tab`] codecs.
//! - **Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`**: explicit allocator
//!   parameters everywhere, zero third-party dependencies.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::fmt;

use blaze_data::{Cursor, Fields, FromValue, Map, Shape, ShapeError, ToValue, Value};
use blaze_json::{
    FromJsonError, Limits as JsonLimits, WriteOptions as JsonWriteOptions, from_slice_in,
    to_string_of_in,
};
use blaze_own::{Alloc, String, Vec, cap};
use blaze_tab::{FromTabError, Limits as TabLimits, read_typed, write_typed};

mod build_spec;

#[cfg(test)]
mod tests;

pub use build_spec::{
    ABuildSpec, ACheckSpec, ARunSpec, ATestSpec, BuildSpec, CfgMatrixMode, CheckSpec, EmitMode,
    LinkMode, LtoMode, Profile, RunSpec, TestSpec, decode_build_spec_json, decode_build_spec_tab,
    decode_check_spec_json, decode_check_spec_tab, decode_emit_mode_json, decode_run_spec_json,
    decode_test_spec_json, decode_test_spec_tab, encode_build_spec_json, encode_build_spec_tab,
    encode_check_spec_json, encode_check_spec_tab, encode_emit_mode_json, encode_run_spec_json,
    encode_test_spec_json, encode_test_spec_tab, validate_target_entry,
};

/// Default row/root limit for [`WhyQuery::Summary`], [`WhyQuery::Top`], and [`WhyQuery::Wasted`]
/// when `"limit"` is omitted in wire input.
pub const DEFAULT_WHY_LIMIT: u32 = 20;

// Limit eager allocation only. Larger lists grow as their elements are copied.
const MAX_INITIAL_ITEMS: usize = 4096;

/// Type alias for [`Target`] over an erased [`Alloc`] handle.
pub type ATarget<'a> = Target<Alloc<'a>>;
/// Type alias for [`SafetyPolicy`] over an erased [`Alloc`] handle.
pub type ASafetyPolicy<'a> = SafetyPolicy<Alloc<'a>>;
/// Type alias for [`WhyQuery`] over an erased [`Alloc`] handle.
pub type AWhyQuery<'a> = WhyQuery<Alloc<'a>>;
/// Type alias for [`Request`] over an erased [`Alloc`] handle.
pub type ARequest<'a> = Request<Alloc<'a>>;
/// Type alias for [`Diagnostic`] over an erased [`Alloc`] handle.
pub type ADiagnostic<'a> = Diagnostic<Alloc<'a>>;
/// Type alias for [`ResponseError`] over an erased [`Alloc`] handle.
pub type AResponseError<'a> = ResponseError<Alloc<'a>>;
/// Type alias for [`Response`] over an erased [`Alloc`] handle.
pub type AResponse<'a> = Response<Alloc<'a>>;

/// What a command operates on.
///
/// Internally tagged with `"kind"`:
/// - `{"kind":"workspace"}`
/// - `{"kind":"package","name":"<pkg>"}`
/// - `{"kind":"packages","names":["<pkg1>","<pkg2>"]}`
/// - `{"kind":"bin","name":"<bin>"}` or `{"kind":"bin","name":"<bin>","package":"<pkg>"}`
/// - `{"kind":"test"}` with optional `"package"` and `"filter"`
pub enum Target<A: Allocator> {
    Workspace,
    Package(String<A>),
    Packages(Vec<String<A>, A>),
    Bin {
        package: Option<String<A>>,
        name: String<A>,
    },
    Test {
        package: Option<String<A>>,
        filter: Option<String<A>>,
    },
}

impl<A: Allocator> Target<A> {
    /// Construct [`Target::Workspace`].
    pub const fn workspace() -> Self {
        Self::Workspace
    }

    /// Construct [`Target::Package`] in `alloc`.
    pub fn package(name: &str, alloc: A) -> Self {
        Self::Package(String::from_str_in(name, alloc))
    }

    /// Construct [`Target::Packages`] from a slice of package names in `alloc`.
    pub fn packages(names: &[&str], alloc: A) -> Self
    where
        A: Clone,
    {
        let mut out = Vec::with_capacity_in(names.len().min(MAX_INITIAL_ITEMS), alloc.clone());
        for &name in names {
            out.push(String::from_str_in(name, alloc.clone()));
        }
        Self::Packages(out)
    }

    /// Construct [`Target::Bin`] in `alloc`.
    pub fn bin(package: Option<&str>, name: &str, alloc: A) -> Self
    where
        A: Clone,
    {
        Self::Bin {
            package: package.map(|p| String::from_str_in(p, alloc.clone())),
            name: String::from_str_in(name, alloc),
        }
    }

    /// Construct [`Target::Test`] in `alloc`.
    pub fn test(package: Option<&str>, filter: Option<&str>, alloc: A) -> Self
    where
        A: Clone,
    {
        Self::Test {
            package: package.map(|p| String::from_str_in(p, alloc.clone())),
            filter: filter.map(|f| String::from_str_in(f, alloc)),
        }
    }

    /// Deep-clone into another allocator `alloc`.
    pub fn clone_in<B: Allocator + Clone>(&self, alloc: B) -> Target<B> {
        match self {
            Self::Workspace => Target::Workspace,
            Self::Package(name) => Target::Package(String::from_str_in(name.as_str(), alloc)),
            Self::Packages(names) => {
                let mut out = Vec::with_capacity_in(names.len().min(MAX_INITIAL_ITEMS), alloc.clone());
                for name in names.iter() {
                    out.push(String::from_str_in(name.as_str(), alloc.clone()));
                }
                Target::Packages(out)
            }
            Self::Bin { package, name } => Target::Bin {
                package: package.as_ref().map(|p| String::from_str_in(p.as_str(), alloc.clone())),
                name: String::from_str_in(name.as_str(), alloc),
            },
            Self::Test { package, filter } => Target::Test {
                package: package.as_ref().map(|p| String::from_str_in(p.as_str(), alloc.clone())),
                filter: filter.as_ref().map(|f| String::from_str_in(f.as_str(), alloc)),
            },
        }
    }
}

impl<A: Allocator + Clone> Clone for Target<A> {
    fn clone(&self) -> Self {
        match self {
            Self::Workspace => Self::Workspace,
            Self::Package(name) => Self::Package(name.clone()),
            Self::Packages(names) => Self::Packages(names.clone()),
            Self::Bin { package, name } => Self::Bin { package: package.clone(), name: name.clone() },
            Self::Test { package, filter } => Self::Test { package: package.clone(), filter: filter.clone() },
        }
    }
}

impl<A: Allocator, B: Allocator> PartialEq<Target<B>> for Target<A> {
    fn eq(&self, other: &Target<B>) -> bool {
        match (self, other) {
            (Self::Workspace, Target::Workspace) => true,
            (Self::Package(a), Target::Package(b)) => a.as_str() == b.as_str(),
            (Self::Packages(a), Target::Packages(b)) => {
                a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x.as_str() == y.as_str())
            }
            (Self::Bin { package: pa, name: na }, Target::Bin { package: pb, name: nb }) => {
                opt_str_eq(pa, pb) && na.as_str() == nb.as_str()
            }
            (Self::Test { package: pa, filter: fa }, Target::Test { package: pb, filter: fb }) => {
                opt_str_eq(pa, pb) && opt_str_eq(fa, fb)
            }
            (Self::Workspace, Target::Package(_) | Target::Packages(_) | Target::Bin { .. } | Target::Test { .. })
            | (Self::Package(_), Target::Workspace | Target::Packages(_) | Target::Bin { .. } | Target::Test { .. })
            | (Self::Packages(_), Target::Workspace | Target::Package(_) | Target::Bin { .. } | Target::Test { .. })
            | (Self::Bin { .. }, Target::Workspace | Target::Package(_) | Target::Packages(_) | Target::Test { .. })
            | (Self::Test { .. }, Target::Workspace | Target::Package(_) | Target::Packages(_) | Target::Bin { .. }) => false,
        }
    }
}

impl<A: Allocator> Eq for Target<A> {}

impl<A: Allocator> fmt::Debug for Target<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Workspace => f.write_str("Workspace"),
            Self::Package(name) => f.debug_tuple("Package").field(name).finish(),
            Self::Packages(names) => f.debug_tuple("Packages").field(names).finish(),
            Self::Bin { package, name } => {
                f.debug_struct("Bin").field("package", package).field("name", name).finish()
            }
            Self::Test { package, filter } => {
                f.debug_struct("Test").field("package", package).field("filter", filter).finish()
            }
        }
    }
}

/// Compilation execution mode for [`Request::Build`].
///
/// Internally tagged with `"kind"`:
/// - `{"kind":"jit","eager":false}` (primary path: lazy JIT + PGO warm-up; `eager: true` compiles
///   all reachable `CodeRecord`s in parallel with zero AOT linking; stubs always refused)
/// - `{"kind":"experimental_aot","opt_all":false}` (standalone Mach-O/ELF export via ThinLTO +
///   native link; stubs always refused)
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CompileMode {
    /// Primary path: `eager: false` = lazy JIT + PGO warm-up; `eager: true` = compile all
    /// reachable `CodeRecord`s in parallel, zero AOT linking; stubs always refused.
    Jit { eager: bool },
    /// Standalone Mach-O/ELF export via ThinLTO + native link; stubs always refused.
    ExperimentalAot { opt_all: bool },
}

impl CompileMode {
    /// Canonical wire tag (`"jit"` or `"experimental_aot"`).
    pub const fn kind_str(self) -> &'static str {
        match self {
            Self::Jit { .. } => "jit",
            Self::ExperimentalAot { .. } => "experimental_aot",
        }
    }
}

/// Unsafe code policy (for remote checkouts / user crates).
///
/// Default is strict: zero `unsafe` allowed unless explicitly opted in.
pub struct SafetyPolicy<A: Allocator> {
    pub allow_all_unsafe: bool,
    _alloc: core::marker::PhantomData<A>,
}

impl<A: Allocator> SafetyPolicy<A> {
    /// Strict default policy: zero `unsafe` allowed.
    pub fn strict_in(_alloc: A) -> Self {
        Self { allow_all_unsafe: false, _alloc: core::marker::PhantomData }
    }

    /// Deep-clone into another allocator `alloc`.
    pub fn clone_in<B: Allocator + Clone>(&self, _alloc: B) -> SafetyPolicy<B> {
        SafetyPolicy { allow_all_unsafe: self.allow_all_unsafe, _alloc: core::marker::PhantomData }
    }
}

impl<A: Allocator + Clone> Clone for SafetyPolicy<A> {
    fn clone(&self) -> Self {
        Self {
            allow_all_unsafe: self.allow_all_unsafe,
            _alloc: core::marker::PhantomData,
        }
    }
}

impl<A: Allocator, B: Allocator> PartialEq<SafetyPolicy<B>> for SafetyPolicy<A> {
    fn eq(&self, other: &SafetyPolicy<B>) -> bool {
        self.allow_all_unsafe == other.allow_all_unsafe
    }
}

impl<A: Allocator> Eq for SafetyPolicy<A> {}

impl<A: Allocator> fmt::Debug for SafetyPolicy<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SafetyPolicy")
            .field("allow_all_unsafe", &self.allow_all_unsafe)
            .finish()
    }
}

/// Diagnostic and instrumentation switches for a command.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct DebugOpts {
    pub stats: bool,
    pub causal_parquet: bool,
    pub plain: bool,
}

impl DebugOpts {
    /// All debug switches off.
    pub const NONE: Self = Self { stats: false, causal_parquet: false, plain: false };
}

/// Causal provenance query for [`Request::Why`].
///
/// Internally tagged with `"kind"`:
/// - `{"kind":"summary","limit":20}`
/// - `{"kind":"top","limit":20}`
/// - `{"kind":"wasted","limit":20}`
/// - `{"kind":"target","target":"src/main.rs::main"}`
pub enum WhyQuery<A: Allocator> {
    Summary { limit: u32 },
    Top { limit: u32 },
    Wasted { limit: u32 },
    Target { target: String<A> },
}

impl<A: Allocator> WhyQuery<A> {
    /// Construct [`WhyQuery::Target`] in `alloc`.
    pub fn target(target: &str, alloc: A) -> Self {
        Self::Target { target: String::from_str_in(target, alloc) }
    }

    /// Deep-clone into another allocator `alloc`.
    pub fn clone_in<B: Allocator>(&self, alloc: B) -> WhyQuery<B> {
        match self {
            Self::Summary { limit } => WhyQuery::Summary { limit: *limit },
            Self::Top { limit } => WhyQuery::Top { limit: *limit },
            Self::Wasted { limit } => WhyQuery::Wasted { limit: *limit },
            Self::Target { target } => {
                WhyQuery::Target { target: String::from_str_in(target.as_str(), alloc) }
            }
        }
    }
}

impl<A: Allocator + Clone> Clone for WhyQuery<A> {
    fn clone(&self) -> Self {
        match self {
            Self::Summary { limit } => Self::Summary { limit: *limit },
            Self::Top { limit } => Self::Top { limit: *limit },
            Self::Wasted { limit } => Self::Wasted { limit: *limit },
            Self::Target { target } => Self::Target { target: target.clone() },
        }
    }
}

impl<A: Allocator, B: Allocator> PartialEq<WhyQuery<B>> for WhyQuery<A> {
    fn eq(&self, other: &WhyQuery<B>) -> bool {
        match (self, other) {
            (Self::Summary { limit: a }, WhyQuery::Summary { limit: b }) => a == b,
            (Self::Top { limit: a }, WhyQuery::Top { limit: b }) => a == b,
            (Self::Wasted { limit: a }, WhyQuery::Wasted { limit: b }) => a == b,
            (Self::Target { target: a }, WhyQuery::Target { target: b }) => a.as_str() == b.as_str(),
            (Self::Summary { .. }, WhyQuery::Top { .. } | WhyQuery::Wasted { .. } | WhyQuery::Target { .. })
            | (Self::Top { .. }, WhyQuery::Summary { .. } | WhyQuery::Wasted { .. } | WhyQuery::Target { .. })
            | (Self::Wasted { .. }, WhyQuery::Summary { .. } | WhyQuery::Top { .. } | WhyQuery::Target { .. })
            | (Self::Target { .. }, WhyQuery::Summary { .. } | WhyQuery::Top { .. } | WhyQuery::Wasted { .. }) => {
                false
            }
        }
    }
}

impl<A: Allocator> Eq for WhyQuery<A> {}

impl<A: Allocator> fmt::Debug for WhyQuery<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Summary { limit } => f.debug_struct("Summary").field("limit", limit).finish(),
            Self::Top { limit } => f.debug_struct("Top").field("limit", limit).finish(),
            Self::Wasted { limit } => f.debug_struct("Wasted").field("limit", limit).finish(),
            Self::Target { target } => f.debug_struct("Target").field("target", target).finish(),
        }
    }
}

/// Canonical typed request ADT accepted by `blaze rpc`.
///
/// Internally tagged with `"cmd"`: `"check"`, `"build"`, `"run"`, `"test"`, `"why"`.
/// Note: on [`Request::Build`], `mode` is REQUIRED (no implicit default).
pub enum Request<A: Allocator> {
    Check {
        target: Target<A>,
        safety: SafetyPolicy<A>,
        debug: DebugOpts,
    },
    Build {
        target: Target<A>,
        mode: CompileMode,
        out: Option<String<A>>,
        safety: SafetyPolicy<A>,
        debug: DebugOpts,
    },
    Run {
        target: Target<A>,
        args: Vec<String<A>, A>,
        safety: SafetyPolicy<A>,
        debug: DebugOpts,
    },
    Test {
        target: Target<A>,
        safety: SafetyPolicy<A>,
        debug: DebugOpts,
    },
    Why {
        query: WhyQuery<A>,
    },
}

impl<A: Allocator> Request<A> {
    /// Canonical wire command tag (`"check"`, `"build"`, `"run"`, `"test"`, or `"why"`).
    pub const fn cmd_str(&self) -> &'static str {
        match self {
            Self::Check { .. } => "check",
            Self::Build { .. } => "build",
            Self::Run { .. } => "run",
            Self::Test { .. } => "test",
            Self::Why { .. } => "why",
        }
    }

    /// Deep-clone into another allocator `alloc`.
    pub fn clone_in<B: Allocator + Clone>(&self, alloc: B) -> Request<B> {
        match self {
            Self::Check { target, safety, debug } => Request::Check {
                target: target.clone_in(alloc.clone()),
                safety: safety.clone_in(alloc),
                debug: *debug,
            },
            Self::Build { target, mode, out, safety, debug } => Request::Build {
                target: target.clone_in(alloc.clone()),
                mode: *mode,
                out: out.as_ref().map(|o| String::from_str_in(o.as_str(), alloc.clone())),
                safety: safety.clone_in(alloc),
                debug: *debug,
            },
            Self::Run { target, args, safety, debug } => {
                let mut cloned_args = Vec::with_capacity_in(args.len().min(MAX_INITIAL_ITEMS), alloc.clone());
                for arg in args.iter() {
                    cloned_args.push(String::from_str_in(arg.as_str(), alloc.clone()));
                }
                Request::Run {
                    target: target.clone_in(alloc.clone()),
                    args: cloned_args,
                    safety: safety.clone_in(alloc),
                    debug: *debug,
                }
            }
            Self::Test { target, safety, debug } => Request::Test {
                target: target.clone_in(alloc.clone()),
                safety: safety.clone_in(alloc),
                debug: *debug,
            },
            Self::Why { query } => Request::Why { query: query.clone_in(alloc) },
        }
    }
}

impl<A: Allocator + Clone> Clone for Request<A> {
    fn clone(&self) -> Self {
        match self {
            Self::Check { target, safety, debug } => Self::Check {
                target: target.clone(),
                safety: safety.clone(),
                debug: *debug,
            },
            Self::Build { target, mode, out, safety, debug } => Self::Build {
                target: target.clone(),
                mode: *mode,
                out: out.clone(),
                safety: safety.clone(),
                debug: *debug,
            },
            Self::Run { target, args, safety, debug } => Self::Run {
                target: target.clone(),
                args: args.clone(),
                safety: safety.clone(),
                debug: *debug,
            },
            Self::Test { target, safety, debug } => Self::Test {
                target: target.clone(),
                safety: safety.clone(),
                debug: *debug,
            },
            Self::Why { query } => Self::Why { query: query.clone() },
        }
    }
}

impl<A: Allocator, B: Allocator> PartialEq<Request<B>> for Request<A> {
    fn eq(&self, other: &Request<B>) -> bool {
        match (self, other) {
            (
                Self::Check { target: ta, safety: sa, debug: da },
                Request::Check { target: tb, safety: sb, debug: db },
            ) => ta == tb && sa == sb && da == db,
            (
                Self::Build { target: ta, mode: ma, out: oa, safety: sa, debug: da },
                Request::Build { target: tb, mode: mb, out: ob, safety: sb, debug: db },
            ) => ta == tb && ma == mb && opt_str_eq(oa, ob) && sa == sb && da == db,
            (
                Self::Run { target: ta, args: aa, safety: sa, debug: da },
                Request::Run { target: tb, args: ab, safety: sb, debug: db },
            ) => ta == tb && aa == ab && sa == sb && da == db,
            (
                Self::Test { target: ta, safety: sa, debug: da },
                Request::Test { target: tb, safety: sb, debug: db },
            ) => ta == tb && sa == sb && da == db,
            (Self::Why { query: qa }, Request::Why { query: qb }) => qa == qb,
            (
                Self::Check { .. },
                Request::Build { .. } | Request::Run { .. } | Request::Test { .. } | Request::Why { .. },
            )
            | (
                Self::Build { .. },
                Request::Check { .. } | Request::Run { .. } | Request::Test { .. } | Request::Why { .. },
            )
            | (
                Self::Run { .. },
                Request::Check { .. } | Request::Build { .. } | Request::Test { .. } | Request::Why { .. },
            )
            | (
                Self::Test { .. },
                Request::Check { .. } | Request::Build { .. } | Request::Run { .. } | Request::Why { .. },
            )
            | (
                Self::Why { .. },
                Request::Check { .. } | Request::Build { .. } | Request::Run { .. } | Request::Test { .. },
            ) => false,
        }
    }
}

impl<A: Allocator> Eq for Request<A> {}

impl<A: Allocator> fmt::Debug for Request<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Check { target, safety, debug } => f
                .debug_struct("Check")
                .field("target", target)
                .field("safety", safety)
                .field("debug", debug)
                .finish(),
            Self::Build { target, mode, out, safety, debug } => f
                .debug_struct("Build")
                .field("target", target)
                .field("mode", mode)
                .field("out", out)
                .field("safety", safety)
                .field("debug", debug)
                .finish(),
            Self::Run { target, args, safety, debug } => f
                .debug_struct("Run")
                .field("target", target)
                .field("args", args)
                .field("safety", safety)
                .field("debug", debug)
                .finish(),
            Self::Test { target, safety, debug } => f
                .debug_struct("Test")
                .field("target", target)
                .field("safety", safety)
                .field("debug", debug)
                .finish(),
            Self::Why { query } => f.debug_struct("Why").field("query", query).finish(),
        }
    }
}

/// Severity of a structured compiler or runtime diagnostic.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DiagnosticSeverity {
    Error,
    Warning,
    Note,
    Help,
}

impl DiagnosticSeverity {
    /// Canonical lowercase wire tag (`"error"`, `"warning"`, `"note"`, `"help"`).
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Error => "error",
            Self::Warning => "warning",
            Self::Note => "note",
            Self::Help => "help",
        }
    }
}

/// One structured diagnostic item returned in a [`Response`].
pub struct Diagnostic<A: Allocator> {
    pub severity: DiagnosticSeverity,
    pub message: String<A>,
    pub code: Option<String<A>>,
    pub file: Option<String<A>>,
    pub line: Option<u32>,
    pub column: Option<u32>,
}

impl<A: Allocator + Clone> Clone for Diagnostic<A> {
    fn clone(&self) -> Self {
        Self {
            severity: self.severity,
            message: self.message.clone(),
            code: self.code.clone(),
            file: self.file.clone(),
            line: self.line,
            column: self.column,
        }
    }
}

impl<A: Allocator, B: Allocator> PartialEq<Diagnostic<B>> for Diagnostic<A> {
    fn eq(&self, other: &Diagnostic<B>) -> bool {
        self.severity == other.severity
            && self.message.as_str() == other.message.as_str()
            && opt_str_eq(&self.code, &other.code)
            && opt_str_eq(&self.file, &other.file)
            && self.line == other.line
            && self.column == other.column
    }
}

impl<A: Allocator> Eq for Diagnostic<A> {}

impl<A: Allocator> fmt::Debug for Diagnostic<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Diagnostic")
            .field("severity", &self.severity)
            .field("message", &self.message)
            .field("code", &self.code)
            .field("file", &self.file)
            .field("line", &self.line)
            .field("column", &self.column)
            .finish()
    }
}

/// Execution telemetry returned when `debug.stats` is enabled.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CommandStats {
    pub wall_ms: u64,
    pub tasks_total: u64,
    pub tasks_cached: u64,
    pub tasks_executed: u64,
    pub peak_rss_bytes: Option<u64>,
}

/// Machine-readable error payload inside [`Response::Err`].
pub struct ResponseError<A: Allocator> {
    pub code: String<A>,
    pub message: String<A>,
    pub path: Option<String<A>>,
}

impl<A: Allocator + Clone> Clone for ResponseError<A> {
    fn clone(&self) -> Self {
        Self {
            code: self.code.clone(),
            message: self.message.clone(),
            path: self.path.clone(),
        }
    }
}

impl<A: Allocator, B: Allocator> PartialEq<ResponseError<B>> for ResponseError<A> {
    fn eq(&self, other: &ResponseError<B>) -> bool {
        self.code.as_str() == other.code.as_str()
            && self.message.as_str() == other.message.as_str()
            && opt_str_eq(&self.path, &other.path)
    }
}

impl<A: Allocator> Eq for ResponseError<A> {}

impl<A: Allocator> fmt::Debug for ResponseError<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ResponseError")
            .field("code", &self.code)
            .field("message", &self.message)
            .field("path", &self.path)
            .finish()
    }
}

/// Canonical typed response ADT returned by `blaze rpc`.
///
/// Internally tagged with `"status"`: `"ok"` or `"error"`.
pub enum Response<A: Allocator> {
    Ok {
        exit_code: i32,
        diagnostics: Vec<Diagnostic<A>, A>,
        artifact: Option<String<A>>,
        stdout: Option<String<A>>,
        stderr: Option<String<A>>,
        tab: Option<String<A>>,
        stats: Option<CommandStats>,
    },
    Err {
        error: ResponseError<A>,
        diagnostics: Vec<Diagnostic<A>, A>,
    },
}

impl<A: Allocator + Clone> Clone for Response<A> {
    fn clone(&self) -> Self {
        match self {
            Self::Ok { exit_code, diagnostics, artifact, stdout, stderr, tab, stats } => Self::Ok {
                exit_code: *exit_code,
                diagnostics: diagnostics.clone(),
                artifact: artifact.clone(),
                stdout: stdout.clone(),
                stderr: stderr.clone(),
                tab: tab.clone(),
                stats: *stats,
            },
            Self::Err { error, diagnostics } => {
                Self::Err { error: error.clone(), diagnostics: diagnostics.clone() }
            }
        }
    }
}

impl<A: Allocator, B: Allocator> PartialEq<Response<B>> for Response<A> {
    fn eq(&self, other: &Response<B>) -> bool {
        match (self, other) {
            (
                Self::Ok {
                    exit_code: ea,
                    diagnostics: da,
                    artifact: aa,
                    stdout: oa,
                    stderr: ra,
                    tab: ta,
                    stats: sa,
                },
                Response::Ok {
                    exit_code: eb,
                    diagnostics: db,
                    artifact: ab,
                    stdout: ob,
                    stderr: rb,
                    tab: tb,
                    stats: sb,
                },
            ) => {
                ea == eb
                    && da == db
                    && opt_str_eq(aa, ab)
                    && opt_str_eq(oa, ob)
                    && opt_str_eq(ra, rb)
                    && opt_str_eq(ta, tb)
                    && sa == sb
            }
            (
                Self::Err { error: ea, diagnostics: da },
                Response::Err { error: eb, diagnostics: db },
            ) => ea == eb && da == db,
            (Self::Ok { .. }, Response::Err { .. }) | (Self::Err { .. }, Response::Ok { .. }) => false,
        }
    }
}

impl<A: Allocator> Eq for Response<A> {}

impl<A: Allocator> fmt::Debug for Response<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Ok { exit_code, diagnostics, artifact, stdout, stderr, tab, stats } => f
                .debug_struct("Ok")
                .field("exit_code", exit_code)
                .field("diagnostics", diagnostics)
                .field("artifact", artifact)
                .field("stdout", stdout)
                .field("stderr", stderr)
                .field("tab", tab)
                .field("stats", stats)
                .finish(),
            Self::Err { error, diagnostics } => f
                .debug_struct("Err")
                .field("error", error)
                .field("diagnostics", diagnostics)
                .finish(),
        }
    }
}

/// Typed refusal from JSON decoding ([`decode_request_json`], [`decode_compile_mode_json`],
/// [`decode_response_json`]).
pub enum ApiDecodeError<A: Allocator> {
    /// Text was not valid RFC 8259 JSON or exceeded parser limits (e.g. duplicate key, depth,
    /// size, trailing bytes).
    Syntax(blaze_json::Error),
    /// Parsed JSON violated the canonical ADT schema: missing required field, unknown key, invalid
    /// variant tag, wrong type, or out-of-range integer, with its exact dotted path.
    Schema(ShapeError<A>),
}

impl<A: Allocator> ApiDecodeError<A> {
    /// Dotted structural path (e.g. `"mode"`, `"mode.kind"`, `"args[0]"`)
    /// when this is a [`ApiDecodeError::Schema`] error (empty string for root-level map errors),
    /// or `None` for syntax errors.
    pub fn path(&self) -> Option<&str> {
        match self {
            Self::Syntax(_) => None,
            Self::Schema(err) => Some(err.path.as_str()),
        }
    }

    /// Underlying [`Shape`] when this is a [`ApiDecodeError::Schema`] error.
    pub fn shape(&self) -> Option<Shape> {
        match self {
            Self::Syntax(_) => None,
            Self::Schema(err) => Some(err.shape),
        }
    }

    /// Whether the failure occurred during JSON lexing/parsing.
    pub const fn is_syntax(&self) -> bool {
        matches!(self, Self::Syntax(_))
    }

    /// Whether the failure occurred during strict ADT schema validation.
    pub const fn is_schema(&self) -> bool {
        matches!(self, Self::Schema(_))
    }
}

impl<A: Allocator> fmt::Display for ApiDecodeError<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Syntax(err) => fmt::Display::fmt(err, f),
            Self::Schema(err) => fmt::Display::fmt(err, f),
        }
    }
}

impl<A: Allocator> fmt::Debug for ApiDecodeError<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Syntax(err) => write!(f, "ApiDecodeError::Syntax({err:?})"),
            Self::Schema(err) => write!(f, "ApiDecodeError::Schema({err:?})"),
        }
    }
}

impl<A: Allocator> core::error::Error for ApiDecodeError<A> {}

impl<A: Allocator> From<FromJsonError<A>> for ApiDecodeError<A> {
    fn from(err: FromJsonError<A>) -> Self {
        match err {
            FromJsonError::Syntax(e) => Self::Syntax(e),
            FromJsonError::Shape(e) => Self::Schema(e),
        }
    }
}

impl<A: Allocator> From<blaze_json::Error> for ApiDecodeError<A> {
    fn from(err: blaze_json::Error) -> Self {
        Self::Syntax(err)
    }
}

impl<A: Allocator> From<ShapeError<A>> for ApiDecodeError<A> {
    fn from(err: ShapeError<A>) -> Self {
        Self::Schema(err)
    }
}

/// Typed refusal from `blaze-tab` decoding ([`decode_request_tab`]).
pub enum ApiTabDecodeError<A: Allocator> {
    /// Text was not valid `blaze-tab` or exceeded limits.
    Syntax(blaze_tab::ReadError<A>),
    /// Parsed `Value` violated the canonical ADT schema.
    Schema(ShapeError<A>),
}

impl<A: Allocator> fmt::Display for ApiTabDecodeError<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Syntax(err) => fmt::Display::fmt(err, f),
            Self::Schema(err) => fmt::Display::fmt(err, f),
        }
    }
}

impl<A: Allocator> fmt::Debug for ApiTabDecodeError<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Syntax(err) => write!(f, "ApiTabDecodeError::Syntax({err:?})"),
            Self::Schema(err) => write!(f, "ApiTabDecodeError::Schema({err:?})"),
        }
    }
}

impl<A: Allocator> core::error::Error for ApiTabDecodeError<A> {}

impl<A: Allocator> From<FromTabError<A>> for ApiTabDecodeError<A> {
    fn from(err: FromTabError<A>) -> Self {
        match err {
            FromTabError::Syntax(e) => Self::Syntax(e),
            FromTabError::Shape(e) => Self::Schema(e),
        }
    }
}

// ---------------------------------------------------------------------------
// Strict FromValue / ToValue implementations
// ---------------------------------------------------------------------------

// Apply this after JSON/TAB unescaping. Diagnostic text and program output are
// free-form data, unlike request names, paths and selectors.
#[blaze::pure]
fn validate_wire_text(text: &str) -> Result<(), &'static str> {
    if text.chars().any(char::is_control) {
        return Err("control characters are not allowed");
    }
    Ok(())
}

fn wire_text<A: Allocator + Clone>(
    c: &Cursor<'_, '_, A>,
) -> Result<String<A>, ShapeError<A>> {
    let text = c.get::<String<A>>()?;
    validate_wire_text(text.as_str()).map_err(|msg| c.invalid("request text", &msg))?;
    Ok(text)
}

fn take_optional_text<A: Allocator + Clone>(
    f: &Fields<'_, '_, '_, A>,
    key: &'static str,
) -> Result<Option<String<A>>, ShapeError<A>> {
    match f.cursor_opt(key)? {
        Some(c) if !c.is_null() => wire_text(&c).map(Some),
        Some(_) | None => Ok(None),
    }
}

fn take_text_list<A: Allocator + Clone>(
    f: &Fields<'_, '_, '_, A>,
    key: &'static str,
    alloc: A,
    ty: &'static str,
    validate: impl Fn(&str) -> Result<(), &'static str>,
) -> Result<Vec<String<A>, A>, ShapeError<A>> {
    let values = take_vec_or_empty::<String<A>, A>(f, key, alloc)?;
    for (index, value) in values.iter().enumerate() {
        if let Err(msg) = validate(value.as_str()) {
            return Err(f.cursor(key)?.index(index)?.invalid(ty, &msg));
        }
    }
    Ok(values)
}

// Program arguments can legitimately include tabs and newlines, but argv
// cannot represent an embedded NUL.
fn take_args<A: Allocator + Clone>(
    f: &Fields<'_, '_, '_, A>,
    alloc: A,
) -> Result<Vec<String<A>, A>, ShapeError<A>> {
    take_text_list(f, "args", alloc, "argument", |arg| {
        if arg.contains('\0') { Err("embedded NUL") } else { Ok(()) }
    })
}

/// The test harness parses the words after `--` again. A leading dash there selects
/// a harness option (for example, `--list` skips execution) instead of a name filter.
#[blaze::pure]
pub fn validate_test_filter(filter: &str) -> Result<(), &'static str> {
    validate_wire_text(filter)?;
    if filter.starts_with('-') {
        return Err("test filter must not start with '-' (reserved for test harness options)");
    }
    Ok(())
}

fn take_test_filter<A: Allocator + Clone>(
    f: &Fields<'_, '_, '_, A>,
) -> Result<Option<String<A>>, ShapeError<A>> {
    let filter: Option<String<A>> = f.take_opt("filter")?;
    if let Some(text) = &filter {
        if let Err(msg) = validate_test_filter(text.as_str()) {
            return Err(f.cursor("filter")?.invalid("test filter", &msg));
        }
    }
    Ok(filter)
}

// An empty selection is valid for a build spec. Only the packages target requires names.
fn validate_package_names<A: Allocator>(names: &Vec<String<A>, A>) -> Result<(), &'static str> {
    for name in names.iter() {
        validate_wire_text(name.as_str())?;
        if name.as_str().is_empty() {
            return Err("package names must not be empty");
        }
    }
    if names.len() < 2 {
        return Ok(());
    }
    // Sort borrowed names so validation leaves the requested package order intact.
    let mut sorted = Vec::with_capacity_in(names.len().min(MAX_INITIAL_ITEMS), names.allocator());
    for name in names.iter() {
        sorted.push(name.as_str());
    }
    sorted.as_mut_slice().sort_unstable();
    if sorted.iter().zip(sorted.iter().skip(1)).any(|(left, right)| left == right) {
        return Err("package names must be distinct");
    }
    Ok(())
}

impl<A: Allocator + Clone> FromValue<A> for Target<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        c.fields(|f| match f.cursor("kind")?.one_of(&["workspace", "package", "packages", "bin", "test"])? {
            0 => Ok(Target::Workspace),
            1 => Ok(Target::Package(wire_text(&f.cursor("name")?)?)),
            2 => {
                let names_cur = f.cursor("names")?;
                let names: Vec<String<A>, A> = names_cur.get()?;
                if names.is_empty() {
                    return Err(names_cur.invalid(
                        "Target::Packages.names",
                        &"must contain at least one package name",
                    ));
                }
                validate_package_names(&names)
                    .map_err(|msg| names_cur.invalid("Target::Packages.names", &msg))?;
                Ok(Target::Packages(names))
            }
            3 => Ok(Target::Bin {
                package: take_optional_text(f, "package")?,
                name: wire_text(&f.cursor("name")?)?,
            }),
            4 => Ok(Target::Test {
                package: take_optional_text(f, "package")?,
                filter: take_test_filter(f)?,
            }),
            index => Err(c.invalid("Target variant index", &index)),
        })
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for Target<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut map = Map::new_in(alloc.clone());
        match self {
            Self::Workspace => {
                put(&mut map, "kind", "workspace", &alloc);
            }
            Self::Package(name) => {
                put(&mut map, "kind", "package", &alloc);
                put(&mut map, "name", name, &alloc);
            }
            Self::Packages(names) => {
                put(&mut map, "kind", "packages", &alloc);
                put(&mut map, "names", names, &alloc);
            }
            Self::Bin { package, name } => {
                put(&mut map, "kind", "bin", &alloc);
                if let Some(pkg) = package {
                    put(&mut map, "package", pkg, &alloc);
                }
                put(&mut map, "name", name, &alloc);
            }
            Self::Test { package, filter } => {
                put(&mut map, "kind", "test", &alloc);
                if let Some(pkg) = package {
                    put(&mut map, "package", pkg, &alloc);
                }
                if let Some(flt) = filter {
                    put(&mut map, "filter", flt, &alloc);
                }
            }
        }
        Value::Map(map)
    }
}

impl<A: Allocator + Clone> FromValue<A> for CompileMode {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        c.fields(|f| match f.cursor("kind")?.one_of(&["jit", "experimental_aot"])? {
            0 => Ok(CompileMode::Jit { eager: take_bool_or_false(f, "eager")? }),
            1 => Ok(CompileMode::ExperimentalAot { opt_all: take_bool_or_false(f, "opt_all")? }),
            index => Err(c.invalid("CompileMode variant index", &index)),
        })
    }
}

impl<B: Allocator + Clone> ToValue<B> for CompileMode {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut map = Map::new_in(alloc.clone());
        match *self {
            Self::Jit { eager } => {
                put(&mut map, "kind", "jit", &alloc);
                put(&mut map, "eager", &eager, &alloc);
            }
            Self::ExperimentalAot { opt_all } => {
                put(&mut map, "kind", "experimental_aot", &alloc);
                put(&mut map, "opt_all", &opt_all, &alloc);
            }
        }
        Value::Map(map)
    }
}

impl<A: Allocator + Clone> FromValue<A> for SafetyPolicy<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        c.fields(|f| {
            let allow_all_unsafe = take_bool_or_false(f, "allow_all_unsafe")?;
            Ok(SafetyPolicy { allow_all_unsafe, _alloc: core::marker::PhantomData })
        })
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for SafetyPolicy<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut map = Map::new_in(alloc.clone());
        put(&mut map, "allow_all_unsafe", &self.allow_all_unsafe, &alloc);
        Value::Map(map)
    }
}

impl<A: Allocator + Clone> FromValue<A> for DebugOpts {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        c.fields(|f| {
            Ok(DebugOpts {
                stats: take_bool_or_false(f, "stats")?,
                causal_parquet: take_bool_or_false(f, "causal_parquet")?,
                plain: take_bool_or_false(f, "plain")?,
            })
        })
    }
}

impl<B: Allocator + Clone> ToValue<B> for DebugOpts {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut map = Map::new_in(alloc.clone());
        put(&mut map, "stats", &self.stats, &alloc);
        put(&mut map, "causal_parquet", &self.causal_parquet, &alloc);
        put(&mut map, "plain", &self.plain, &alloc);
        Value::Map(map)
    }
}

impl<A: Allocator + Clone> FromValue<A> for WhyQuery<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        c.fields(|f| match f.cursor("kind")?.one_of(&["summary", "top", "wasted", "target"])? {
            0 => Ok(WhyQuery::Summary {
                limit: take_u32_or_default(f, "limit", DEFAULT_WHY_LIMIT)?,
            }),
            1 => Ok(WhyQuery::Top {
                limit: take_u32_or_default(f, "limit", DEFAULT_WHY_LIMIT)?,
            }),
            2 => Ok(WhyQuery::Wasted {
                limit: take_u32_or_default(f, "limit", DEFAULT_WHY_LIMIT)?,
            }),
            3 => Ok(WhyQuery::Target { target: wire_text(&f.cursor("target")?)? }),
            index => Err(c.invalid("WhyQuery variant index", &index)),
        })
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for WhyQuery<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut map = Map::new_in(alloc.clone());
        match self {
            Self::Summary { limit } => {
                put(&mut map, "kind", "summary", &alloc);
                put(&mut map, "limit", limit, &alloc);
            }
            Self::Top { limit } => {
                put(&mut map, "kind", "top", &alloc);
                put(&mut map, "limit", limit, &alloc);
            }
            Self::Wasted { limit } => {
                put(&mut map, "kind", "wasted", &alloc);
                put(&mut map, "limit", limit, &alloc);
            }
            Self::Target { target } => {
                put(&mut map, "kind", "target", &alloc);
                put(&mut map, "target", target, &alloc);
            }
        }
        Value::Map(map)
    }
}

impl<A: Allocator + Clone> FromValue<A> for Request<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        c.fields(|f| match f.cursor("cmd")?.one_of(&["check", "build", "run", "test", "why"])? {
            0 => Ok(Request::Check {
                target: take_target_or_workspace(f)?,
                safety: take_safety_or_strict(f, c.alloc().clone())?,
                debug: take_debug_or_none(f)?,
            }),
            1 => {
                // `mode` is strictly REQUIRED on `build` — no implicit default.
                let mode = f.take("mode")?;
                Ok(Request::Build {
                    target: take_target_or_workspace(f)?,
                    mode,
                    out: take_optional_text(f, "out")?,
                    safety: take_safety_or_strict(f, c.alloc().clone())?,
                    debug: take_debug_or_none(f)?,
                })
            }
            2 => Ok(Request::Run {
                target: take_target_or_workspace(f)?,
                args: take_args(f, c.alloc().clone())?,
                safety: take_safety_or_strict(f, c.alloc().clone())?,
                debug: take_debug_or_none(f)?,
            }),
            3 => Ok(Request::Test {
                target: take_target_or_workspace(f)?,
                safety: take_safety_or_strict(f, c.alloc().clone())?,
                debug: take_debug_or_none(f)?,
            }),
            4 => Ok(Request::Why { query: f.take("query")? }),
            index => Err(c.invalid("Request variant index", &index)),
        })
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for Request<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut map = Map::new_in(alloc.clone());
        match self {
            Self::Check { target, safety, debug } => {
                put(&mut map, "cmd", "check", &alloc);
                put(&mut map, "target", target, &alloc);
                put(&mut map, "safety", safety, &alloc);
                put(&mut map, "debug", debug, &alloc);
            }
            Self::Build { target, mode, out, safety, debug } => {
                put(&mut map, "cmd", "build", &alloc);
                put(&mut map, "target", target, &alloc);
                put(&mut map, "mode", mode, &alloc);
                if let Some(out_path) = out {
                    put(&mut map, "out", out_path, &alloc);
                }
                put(&mut map, "safety", safety, &alloc);
                put(&mut map, "debug", debug, &alloc);
            }
            Self::Run { target, args, safety, debug } => {
                put(&mut map, "cmd", "run", &alloc);
                put(&mut map, "target", target, &alloc);
                put(&mut map, "args", args, &alloc);
                put(&mut map, "safety", safety, &alloc);
                put(&mut map, "debug", debug, &alloc);
            }
            Self::Test { target, safety, debug } => {
                put(&mut map, "cmd", "test", &alloc);
                put(&mut map, "target", target, &alloc);
                put(&mut map, "safety", safety, &alloc);
                put(&mut map, "debug", debug, &alloc);
            }
            Self::Why { query } => {
                put(&mut map, "cmd", "why", &alloc);
                put(&mut map, "query", query, &alloc);
            }
        }
        Value::Map(map)
    }
}

impl<A: Allocator + Clone> FromValue<A> for DiagnosticSeverity {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        match c.one_of(&["error", "warning", "note", "help"])? {
            0 => Ok(Self::Error),
            1 => Ok(Self::Warning),
            2 => Ok(Self::Note),
            3 => Ok(Self::Help),
            index => Err(c.invalid("DiagnosticSeverity variant index", &index)),
        }
    }
}

impl<B: Allocator + Clone> ToValue<B> for DiagnosticSeverity {
    fn to_value(&self, alloc: B) -> Value<B> {
        self.as_str().to_value(alloc)
    }
}

impl<A: Allocator + Clone> FromValue<A> for Diagnostic<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        c.fields(|f| {
            Ok(Diagnostic {
                severity: f.take("severity")?,
                message: f.take("message")?,
                code: f.take_opt("code")?,
                file: f.take_opt("file")?,
                line: f.take_opt("line")?,
                column: f.take_opt("column")?,
            })
        })
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for Diagnostic<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut map = Map::new_in(alloc.clone());
        put(&mut map, "severity", &self.severity, &alloc);
        put(&mut map, "message", &self.message, &alloc);
        if let Some(code) = &self.code {
            put(&mut map, "code", code, &alloc);
        }
        if let Some(file) = &self.file {
            put(&mut map, "file", file, &alloc);
        }
        if let Some(line) = &self.line {
            put(&mut map, "line", line, &alloc);
        }
        if let Some(column) = &self.column {
            put(&mut map, "column", column, &alloc);
        }
        Value::Map(map)
    }
}

impl<A: Allocator + Clone> FromValue<A> for CommandStats {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        c.fields(|f| {
            Ok(CommandStats {
                wall_ms: f.take("wall_ms")?,
                tasks_total: f.take("tasks_total")?,
                tasks_cached: f.take("tasks_cached")?,
                tasks_executed: f.take("tasks_executed")?,
                peak_rss_bytes: f.take_opt("peak_rss_bytes")?,
            })
        })
    }
}

impl<B: Allocator + Clone> ToValue<B> for CommandStats {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut map = Map::new_in(alloc.clone());
        put(&mut map, "wall_ms", &self.wall_ms, &alloc);
        put(&mut map, "tasks_total", &self.tasks_total, &alloc);
        put(&mut map, "tasks_cached", &self.tasks_cached, &alloc);
        put(&mut map, "tasks_executed", &self.tasks_executed, &alloc);
        if let Some(rss) = &self.peak_rss_bytes {
            put(&mut map, "peak_rss_bytes", rss, &alloc);
        }
        Value::Map(map)
    }
}

impl<A: Allocator + Clone> FromValue<A> for ResponseError<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        c.fields(|f| {
            Ok(ResponseError {
                code: f.take("code")?,
                message: f.take("message")?,
                path: f.take_opt("path")?,
            })
        })
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for ResponseError<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut map = Map::new_in(alloc.clone());
        put(&mut map, "code", &self.code, &alloc);
        put(&mut map, "message", &self.message, &alloc);
        if let Some(path) = &self.path {
            put(&mut map, "path", path, &alloc);
        }
        Value::Map(map)
    }
}

impl<A: Allocator + Clone> FromValue<A> for Response<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        c.fields(|f| match f.cursor("status")?.one_of(&["ok", "error"])? {
            0 => Ok(Response::Ok {
                exit_code: f.take("exit_code")?,
                diagnostics: take_vec_or_empty(f, "diagnostics", c.alloc().clone())?,
                artifact: f.take_opt("artifact")?,
                stdout: f.take_opt("stdout")?,
                stderr: f.take_opt("stderr")?,
                tab: f.take_opt("tab")?,
                stats: f.take_opt("stats")?,
            }),
            1 => Ok(Response::Err {
                error: f.take("error")?,
                diagnostics: take_vec_or_empty(f, "diagnostics", c.alloc().clone())?,
            }),
            index => Err(c.invalid("Response variant index", &index)),
        })
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for Response<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut map = Map::new_in(alloc.clone());
        match self {
            Self::Ok { exit_code, diagnostics, artifact, stdout, stderr, tab, stats } => {
                put(&mut map, "status", "ok", &alloc);
                put(&mut map, "exit_code", exit_code, &alloc);
                put(&mut map, "diagnostics", diagnostics, &alloc);
                if let Some(artifact) = artifact {
                    put(&mut map, "artifact", artifact, &alloc);
                }
                if let Some(stdout) = stdout {
                    put(&mut map, "stdout", stdout, &alloc);
                }
                if let Some(stderr) = stderr {
                    put(&mut map, "stderr", stderr, &alloc);
                }
                if let Some(tab) = tab {
                    put(&mut map, "tab", tab, &alloc);
                }
                if let Some(stats) = stats {
                    put(&mut map, "stats", stats, &alloc);
                }
            }
            Self::Err { error, diagnostics } => {
                put(&mut map, "status", "error", &alloc);
                put(&mut map, "error", error, &alloc);
                put(&mut map, "diagnostics", diagnostics, &alloc);
            }
        }
        Value::Map(map)
    }
}

// ---------------------------------------------------------------------------
// Public JSON & TAB codecs
// ---------------------------------------------------------------------------

// Match the blaze-cli RPC stdin budget even when a caller supplies text directly.
const MAX_REQUEST_BYTES: usize = 1024 * 1024;

/// Strictly decode a canonical JSON [`Request`] of at most 1 MiB in `alloc`.
///
/// Refuses syntax errors, duplicate keys, unknown keys, missing required fields (such as `mode` on
/// `build`), invalid variant tags, and type mismatches with exact dotted-path error messages.
pub fn decode_request_json<A: Allocator + Clone>(
    json: &str,
    alloc: A,
) -> Result<Request<A>, ApiDecodeError<A>> {
    let limits = JsonLimits { most_bytes: MAX_REQUEST_BYTES, ..JsonLimits::SHIPPED };
    from_slice_in::<Request<A>, A>(json.as_bytes(), limits, alloc).map_err(Into::into)
}

// API values contain neither bytes nor non-finite floats. If that changes, return
// a diagnostic that cannot be mistaken for a valid request or response.
fn encode_json<B: Allocator + Clone, T: ToValue<B>>(value: &T, alloc: B) -> String<B> {
    match to_string_of_in(value, JsonWriteOptions::COMPACT, alloc.clone()) {
        Ok(text) => text,
        Err(error) => {
            let message = match error.what {
                blaze_json::Unwritable::Bytes => r#""API JSON encoding failed: raw bytes""#,
                blaze_json::Unwritable::NonFinite(_) => r#""API JSON encoding failed: non-finite float""#,
            };
            String::from_str_in(message, alloc)
        }
    }
}

/// Encode `request` as deterministic compact JSON (sorted keys) in `alloc`.
pub fn encode_request_json<A: Allocator, B: Allocator + Clone>(
    request: &Request<A>,
    alloc: B,
) -> String<B> {
    encode_json(request, alloc)
}

/// Strictly decode a [`CompileMode`] from JSON (used by `blaze build --opts '<json>'`).
///
/// Refuses unknown keys (e.g. `"opt_all"` on `"jit"`, `"eager"` on `"experimental_aot"`), invalid
/// `"kind"` variants, and wrong field types with exact dotted-path errors.
pub fn decode_compile_mode_json<A: Allocator + Clone>(
    json: &str,
    alloc: A,
) -> Result<CompileMode, ApiDecodeError<A>> {
    from_slice_in::<CompileMode, A>(json.as_bytes(), JsonLimits::SHIPPED, alloc).map_err(Into::into)
}

/// Encode `mode` as deterministic compact JSON (sorted keys) in `alloc`.
pub fn encode_compile_mode_json<B: Allocator + Clone>(mode: CompileMode, alloc: B) -> String<B> {
    encode_json(&mode, alloc)
}

/// Strictly decode a canonical JSON [`Response`] in `alloc`.
pub fn decode_response_json<A: Allocator + Clone>(
    json: &str,
    alloc: A,
) -> Result<Response<A>, ApiDecodeError<A>> {
    from_slice_in::<Response<A>, A>(json.as_bytes(), JsonLimits::SHIPPED, alloc).map_err(Into::into)
}

/// Encode `response` as deterministic compact JSON (sorted keys) in `alloc`.
pub fn encode_response_json<A: Allocator, B: Allocator + Clone>(
    response: &Response<A>,
    alloc: B,
) -> String<B> {
    encode_json(response, alloc)
}

/// Strictly decode a [`Request`] from at most 1 MiB of compact `blaze-tab` text in `alloc`.
pub fn decode_request_tab<'a>(
    tab: &str,
    alloc: Alloc<'a>,
) -> Result<Request<Alloc<'a>>, ApiTabDecodeError<Alloc<'a>>> {
    decode_tab(tab, MAX_REQUEST_BYTES, alloc)
}

fn decode_tab<'a, T: FromValue<Alloc<'a>>>(
    tab: &str,
    max_bytes: usize,
    alloc: Alloc<'a>,
) -> Result<T, ApiTabDecodeError<Alloc<'a>>> {
    // TAB expands repeated column names before schema validation can reject a table.
    // Base that budget on the message while retaining the absolute input limit.
    let limits = TabLimits {
        most_bytes: tab.len().min(max_bytes),
        ..TabLimits::SHIPPED
    };
    read_typed(tab.as_bytes(), limits, alloc).map_err(Into::into)
}

// The TAB writer owns its allocator-bound scratch string. Copy only the finished text.
fn encode_tab<'a, T: ToValue<Alloc<'a>>>(value: &T) -> cap::String using alloc: Alloc<'a> {
    match write_typed(value, alloc) {
        Ok(text) => cap::String::from_str(text.as_str()),
        Err(error) => match error.what {
            blaze_tab::WriteWhat::TooDeep { most } => {
                let message = blaze_own::format_in!(alloc, r#""API TAB encoding failed: depth exceeds {most}""#);
                cap::String::from_str(message.as_str())
            }
        },
    }
}

/// Encode `request` as deterministic LLM-first `blaze-tab` text in `alloc`.
pub fn encode_request_tab<A: Allocator>(request: &Request<A>) -> cap::String using alloc: Alloc<'_> {
    encode_tab(request)
}

/// Encode `response` as deterministic LLM-first `blaze-tab` text in `alloc` (automatically
/// compressing `diagnostics` into a sparse union-schema table).
pub fn encode_response_tab<A: Allocator>(response: &Response<A>) -> cap::String using alloc: Alloc<'_> {
    encode_tab(response)
}

// ---------------------------------------------------------------------------
// Internal helpers
// ---------------------------------------------------------------------------

pub(crate) fn opt_str_eq<A: Allocator, B: Allocator>(a: &Option<String<A>>, b: &Option<String<B>>) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => x.as_str() == y.as_str(),
        (None, None) => true,
        (Some(_), None) | (None, Some(_)) => false,
    }
}

pub(crate) fn put<B: Allocator + Clone, T: ToValue<B> + ?Sized>(
    map: &mut Map<B>,
    key: &str,
    value: &T,
    alloc: &B,
) {
    map.insert(String::from_str_in(key, alloc.clone()), value.to_value(alloc.clone()));
}

pub(crate) fn take_bool_or_false<A: Allocator + Clone>(
    f: &Fields<'_, '_, '_, A>,
    key: &'static str,
) -> Result<bool, ShapeError<A>> {
    match f.cursor_opt(key)? {
        Some(c) => c.bool(),
        None => Ok(false),
    }
}

fn take_u32_or_default<A: Allocator + Clone>(
    f: &Fields<'_, '_, '_, A>,
    key: &'static str,
    default: u32,
) -> Result<u32, ShapeError<A>> {
    match f.cursor_opt(key)? {
        Some(c) => c.get::<u32>(),
        None => Ok(default),
    }
}

pub(crate) fn take_vec_or_empty<T: FromValue<A>, A: Allocator + Clone>(
    f: &Fields<'_, '_, '_, A>,
    key: &'static str,
    alloc: A,
) -> Result<Vec<T, A>, ShapeError<A>> {
    match f.cursor_opt(key)? {
        Some(c) => c.get::<Vec<T, A>>(),
        None => Ok(Vec::new_in(alloc)),
    }
}

fn take_target_or_workspace<A: Allocator + Clone>(
    f: &Fields<'_, '_, '_, A>,
) -> Result<Target<A>, ShapeError<A>> {
    match f.cursor_opt("target")? {
        Some(c) => c.get::<Target<A>>(),
        None => Ok(Target::Workspace),
    }
}

fn take_safety_or_strict<A: Allocator + Clone>(
    f: &Fields<'_, '_, '_, A>,
    alloc: A,
) -> Result<SafetyPolicy<A>, ShapeError<A>> {
    match f.cursor_opt("safety")? {
        Some(c) => c.get::<SafetyPolicy<A>>(),
        None => Ok(SafetyPolicy::strict_in(alloc)),
    }
}

pub(crate) fn take_debug_or_none<A: Allocator + Clone>(
    f: &Fields<'_, '_, '_, A>,
) -> Result<DebugOpts, ShapeError<A>> {
    match f.cursor_opt("debug")? {
        Some(c) => c.get::<DebugOpts>(),
        None => Ok(DebugOpts::NONE),
    }
}
