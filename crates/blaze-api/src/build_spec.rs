//! Canonical `BuildSpec`, `EmitMode`, `LinkMode`, `LtoMode`, `Profile`, `TestSpec`, `CheckSpec`,
//! and `RunSpec` ADTs for `blaze` (ONE home — shared by `blaze repl`, `blaze eval`, `blaze mcp`,
//! `blaze rpc`, and the thin CLI wrapper `blaze build '{...}'` / `--emit=...` / `--lto=...`).
//!
//! Design invariants:
//! - **Illegal combinations unrepresentable or strictly refused**:
//!   - `EmitMode`: `Jit | Precompiled | Bundle | Standalone { link: LinkMode, lto: LtoMode }`.
//!   - `link` and `lto` exist ONLY on `EmitMode::Standalone`; passing `"link"` or `"lto"` on
//!     `"jit"`, `"precompiled"`, or `"bundle"` is refused with exact dotted path and known fields.
//!   - `opt_all` is valid ONLY on `EmitMode::Standalone`.
//!   - `out` and `out_dir` cannot both be set; `out` requires at most one target; `bundle`
//!     requires at most one (host) target; `workers` must be `>= 1`.
//!   - On `Standalone`, omitted `link` defaults cleanly to `LinkMode::Full` for `Profile::Release`
//!     and `LinkMode::Incremental` for `Profile::Dev`, and omitted `lto` defaults to
//!     [`LtoMode::Thin`] (item-incremental cached `CodeRecord` reuse).
//! - **Strict decoding via `blaze_data::decode_strict`**: unknown keys and invalid enum variants
//!   fail loudly with exact dotted paths, typo hints, and known valid variants.

use core::alloc::Allocator;
use core::fmt;

use blaze_data::{Cursor, Fields, FromValue, Kind, Map, ShapeError, ToValue, Value};
use blaze_json::{
    Limits as JsonLimits, WriteOptions as JsonWriteOptions, from_slice_in, to_string_of_in,
};
use blaze_own::{Alloc, String, Vec, cap};

use crate::{
    ApiDecodeError, ApiTabDecodeError, CompileMode, DebugOpts, Request, SafetyPolicy, Target,
    decode_tab, encode_tab, opt_str_eq, put, take_bool_or_false, take_debug_or_none,
    take_optional_text, take_vec_or_empty,
};

/// Type alias for [`BuildSpec`] over an erased [`Alloc`] handle.
pub type ABuildSpec<'a> = BuildSpec<Alloc<'a>>;
/// Type alias for [`TestSpec`] over an erased [`Alloc`] handle.
pub type ATestSpec<'a> = TestSpec<Alloc<'a>>;
/// Type alias for [`CheckSpec`] over an erased [`Alloc`] handle.
pub type ACheckSpec<'a> = CheckSpec<Alloc<'a>>;
/// Type alias for [`RunSpec`] over an erased [`Alloc`] handle.
pub type ARunSpec<'a> = RunSpec<Alloc<'a>>;

/// Native linking strategy for [`EmitMode::Standalone`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LinkMode {
    /// Clean whole-program link (default for [`Profile::Release`]).
    Full,
    /// Delta-patched incremental slot link when a compatible baseline exists (default for
    /// [`Profile::Dev`]).
    Incremental,
}

impl LinkMode {
    /// Canonical lowercase wire spelling (`"full"` or `"incremental"`).
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Full => "full",
            Self::Incremental => "incremental",
        }
    }

    /// Canonical default link strategy for `profile`:
    /// - [`Profile::Release`] -> [`LinkMode::Full`]
    /// - [`Profile::Dev`] -> [`LinkMode::Incremental`]
    pub const fn default_for_profile(profile: Profile) -> Self {
        match profile {
            Profile::Release => Self::Full,
            Profile::Dev => Self::Incremental,
        }
    }

    /// Strict parser accepting only `"full"` or `"incremental"`.
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "full" => Some(Self::Full),
            "incremental" => Some(Self::Incremental),
            _ => None,
        }
    }
}

impl fmt::Display for LinkMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Cross-function LTO strategy for [`EmitMode::Standalone`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum LtoMode {
    /// Item-incremental ThinLTO (default for `--release` standalone AOT): reuses cached optimized
    /// `CodeRecord`s for unchanged functions and re-optimizes only edited functions plus direct
    /// callers whose inline summaries changed.
    #[default]
    Thin,
    /// Whole-program LTO + ICF across all reachable functions (for explicit final releases and
    /// peak-throughput benchmarks).
    Full,
}

impl LtoMode {
    /// Canonical lowercase wire spelling (`"thin"` or `"full"`).
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Thin => "thin",
            Self::Full => "full",
        }
    }

    /// Strict parser accepting only `"thin"` or `"full"`.
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "thin" => Some(Self::Thin),
            "full" => Some(Self::Full),
            _ => None,
        }
    }
}

impl fmt::Display for LtoMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Optimization & release profile for [`BuildSpec`] and [`RunSpec`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Profile {
    /// Fast iteration dev profile (default).
    #[default]
    Dev,
    /// Release optimization profile (defaults standalone linking to [`LinkMode::Full`]).
    Release,
}

impl Profile {
    /// Canonical lowercase wire spelling (`"dev"` or `"release"`).
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Dev => "dev",
            Self::Release => "release",
        }
    }

    /// Strict parser accepting only `"dev"` or `"release"`.
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "dev" => Some(Self::Dev),
            "release" => Some(Self::Release),
            _ => None,
        }
    }
}

impl fmt::Display for Profile {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Canonical build output & execution strategy — replaces `--compile-all`, `--bundle`, and
/// `--aot-experimental` flag soup with ONE tagged ADT.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum EmitMode {
    /// Default: lazy JIT `CodeRecord`s in store + persisted PGO.
    #[default]
    Jit,
    /// Eager parallel `CodeRecord`s in store, zero AOT linking (canonical name for `--compile-all`).
    Precompiled,
    /// Self-contained portable `CodeRecord` bundle + PGO hot tier (canonical name for `--bundle`).
    Bundle,
    /// Standalone native Mach-O/ELF executable via LTO + native link (canonical name for
    /// `--aot-experimental`, with explicit [`LinkMode::Full`] or [`LinkMode::Incremental`] and
    /// [`LtoMode::Thin`] (default) or [`LtoMode::Full`]).
    Standalone { link: LinkMode, lto: LtoMode },
}

impl EmitMode {
    /// Canonical variant tag (`"jit"`, `"precompiled"`, `"bundle"`, or `"standalone"`).
    pub const fn kind_str(self) -> &'static str {
        match self {
            Self::Jit => "jit",
            Self::Precompiled => "precompiled",
            Self::Bundle => "bundle",
            Self::Standalone { .. } => "standalone",
        }
    }

    /// Canonical CLI `--emit=<val>` spelling.
    pub const fn cli_str(self) -> &'static str {
        match self {
            Self::Jit => "jit",
            Self::Precompiled => "precompiled",
            Self::Bundle => "bundle",
            Self::Standalone { link: LinkMode::Full, .. } => "standalone:full",
            Self::Standalone { link: LinkMode::Incremental, .. } => "standalone:incremental",
        }
    }

    /// Strict parser for `--emit=<MODE>` CLI shorthand.
    ///
    /// Accepts `"jit"`, `"precompiled"`, `"bundle"`, `"standalone"` (resolving `link` from
    /// `profile` and defaulting `lto` to [`LtoMode::Thin`]), `"standalone:full"`, and
    /// `"standalone:incremental"`.
    pub fn parse_cli_shorthand(s: &str, profile: Profile) -> Result<Self, &'static str> {
        match s {
            "jit" => Ok(Self::Jit),
            "precompiled" => Ok(Self::Precompiled),
            "bundle" => Ok(Self::Bundle),
            "standalone" => Ok(Self::Standalone {
                link: LinkMode::default_for_profile(profile),
                lto: LtoMode::Thin,
            }),
            "standalone:full" => Ok(Self::Standalone { link: LinkMode::Full, lto: LtoMode::Thin }),
            "standalone:incremental" => {
                Ok(Self::Standalone { link: LinkMode::Incremental, lto: LtoMode::Thin })
            }
            _ => Err(
                "invalid `--emit` mode (valid: `jit`, `precompiled`, `bundle`, `standalone`, `standalone:full`, `standalone:incremental`)",
            ),
        }
    }

    /// Convert to legacy [`CompileMode`] where representable (`Bundle` maps to eager JIT).
    pub const fn to_compile_mode(self, opt_all: bool) -> CompileMode {
        match self {
            Self::Jit => CompileMode::Jit { eager: false },
            Self::Precompiled | Self::Bundle => CompileMode::Jit { eager: true },
            Self::Standalone { .. } => CompileMode::ExperimentalAot { opt_all },
        }
    }

    /// Lift a [`CompileMode`] into canonical [`EmitMode`].
    pub const fn from_compile_mode(mode: CompileMode, profile: Profile) -> Self {
        match mode {
            CompileMode::Jit { eager: false } => Self::Jit,
            CompileMode::Jit { eager: true } => Self::Precompiled,
            CompileMode::ExperimentalAot { .. } => Self::Standalone {
                link: LinkMode::default_for_profile(profile),
                lto: LtoMode::Thin,
            },
        }
    }
}

impl fmt::Display for EmitMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Jit => f.write_str("jit"),
            Self::Precompiled => f.write_str("precompiled"),
            Self::Bundle => f.write_str("bundle"),
            Self::Standalone { link, lto } => write!(f, "standalone({link}, lto={lto})"),
        }
    }
}

/// Canonical typed build specification shared by `blaze repl`, `blaze eval`, `blaze mcp`,
/// `blaze rpc`, and `blaze build '{...}'`.
pub struct BuildSpec<A: Allocator> {
    /// Selected workspace packages to build in ONE parallel invocation (empty = default/workspace).
    pub packages: Vec<String<A>, A>,
    /// Optional binary target name (`--bin <name>`).
    pub bin: Option<String<A>>,
    /// Build optimization profile (`dev` or `release`).
    pub profile: Profile,
    /// Output emission mode (`jit`, `precompiled`, `bundle`, or `standalone { link }`).
    pub emit: EmitMode,
    /// Optional cross-compile target triples (empty = host target).
    pub targets: Vec<String<A>, A>,
    /// Optional single-binary destination path (`-o <path>`).
    pub out: Option<String<A>>,
    /// Optional multi-target destination directory (`--out-dir <dir>`).
    pub out_dir: Option<String<A>>,
    /// Optional portable `.blzpgo` profile path (`--pgo-profile <path>`).
    pub pgo_profile: Option<String<A>>,
    /// Optimize every reachable function (`Standalone` only).
    pub opt_all: bool,
    /// Allow `unsafe` code (`--allow-unsafe`).
    pub allow_unsafe: bool,
    /// Optional worker concurrency cap (`>= 1`).
    pub workers: Option<u32>,
    /// Diagnostic / telemetry switches.
    pub debug: DebugOpts,
}

impl<A: Allocator> BuildSpec<A> {
    /// Default build spec (`Profile::Dev`, `EmitMode::Jit`, workspace default).
    pub fn default_in(alloc: A) -> Self
    where
        A: Clone,
    {
        Self {
            packages: Vec::new_in(alloc.clone()),
            bin: None,
            profile: Profile::Dev,
            emit: EmitMode::Jit,
            targets: Vec::new_in(alloc),
            out: None,
            out_dir: None,
            pgo_profile: None,
            opt_all: false,
            allow_unsafe: false,
            workers: None,
            debug: DebugOpts::NONE,
        }
    }

    /// Deep-clone into another allocator `alloc`.
    pub fn clone_in<B: Allocator + Clone>(&self, alloc: B) -> BuildSpec<B> {
        BuildSpec {
            packages: clone_str_vec(&self.packages, alloc.clone()),
            bin: self.bin.as_ref().map(|s| String::from_str_in(s.as_str(), alloc.clone())),
            profile: self.profile,
            emit: self.emit,
            targets: clone_str_vec(&self.targets, alloc.clone()),
            out: self.out.as_ref().map(|s| String::from_str_in(s.as_str(), alloc.clone())),
            out_dir: self.out_dir.as_ref().map(|s| String::from_str_in(s.as_str(), alloc.clone())),
            pgo_profile: self
                .pgo_profile
                .as_ref()
                .map(|s| String::from_str_in(s.as_str(), alloc.clone())),
            opt_all: self.opt_all,
            allow_unsafe: self.allow_unsafe,
            workers: self.workers,
            debug: self.debug,
        }
    }

    /// Validate cross-field invariants shared by strict JSON/TAB decoding and REPL pipeline actions.
    pub fn validate(&self) -> Result<(), &'static str> {
        crate::validate_package_names(&self.packages)?;
        for target in self.targets.iter() {
            validate_target_entry(target.as_str())?;
        }
        self.validate_options().map_err(|(_, msg)| msg)
    }

    fn validate_options(&self) -> Result<(), (&'static str, &'static str)> {
        if self.bin.is_some() && self.packages.len() > 1 {
            return Err(("bin", "`bin` requires at most one package in `packages`"));
        }
        if self.opt_all && !matches!(self.emit, EmitMode::Standalone { .. }) {
            return Err(("opt_all", "`opt_all: true` requires `emit: \"standalone\"`"));
        }
        if self.out.is_some() && self.out_dir.is_some() {
            return Err(("out", "cannot set both `out` and `out_dir`; choose one"));
        }
        if self.out.is_some() && self.targets.len() > 1 {
            return Err(("out", "`out` requires at most one target; use `out_dir` for multiple targets"));
        }
        if self.emit == EmitMode::Bundle && self.targets.len() > 1 {
            return Err(("emit", "`emit: \"bundle\"` requires a single host target"));
        }
        if self.workers == Some(0) {
            return Err(("workers", "`workers` must be >= 1"));
        }
        Ok(())
    }

    /// Convert this [`BuildSpec`] into a canonical [`Request::Build`] (preserving multi-package
    /// batches via [`Target::Packages`]).
    ///
    /// Note: `Request::Build` is the lightweight RPC envelope (`target`, `mode`, `out`, `safety`,
    /// `debug`). Use [`Self::to_cli_argv_in`] or pass [`BuildSpec`] directly when preserving
    /// `profile`, multi-target `targets`, `out_dir`, `pgo_profile`, `workers`, or standalone
    /// [`LinkMode`] / [`LtoMode`].
    pub fn to_request_in<B: Allocator + Clone>(&self, alloc: B) -> Request<B> {
        let target = if let Some(bin) = &self.bin {
            let pkg = self.packages.first().map(|p| p.as_str());
            Target::bin(pkg, bin.as_str(), alloc.clone())
        } else if self.packages.is_empty() {
            Target::Workspace
        } else if let [package] = self.packages.as_slice() {
            Target::package(package.as_str(), alloc.clone())
        } else {
            Target::Packages(clone_str_vec(&self.packages, alloc.clone()))
        };
        let mut safety = SafetyPolicy::strict_in(alloc.clone());
        safety.allow_all_unsafe = self.allow_unsafe;
        Request::Build {
            target,
            mode: self.emit.to_compile_mode(self.opt_all),
            out: self.out.as_ref().map(|o| String::from_str_in(o.as_str(), alloc)),
            safety,
            debug: self.debug,
        }
    }

    /// Convert this [`BuildSpec`] into ONE canonical `blaze build` argv (all selected packages
    /// passed together in one parallel invocation).
    pub fn to_cli_argv_in<B: Allocator + Clone>(&self, alloc: B) -> Vec<String<B>, B> {
        let mut argv = Vec::new_in(alloc.clone());
        push_s(&mut argv, "blaze", &alloc);
        push_s(&mut argv, "build", &alloc);
        for pkg in self.packages.iter() {
            push_s(&mut argv, "-p", &alloc);
            push_s(&mut argv, pkg.as_str(), &alloc);
        }
        if let Some(bin) = &self.bin {
            push_s(&mut argv, "--bin", &alloc);
            push_s(&mut argv, bin.as_str(), &alloc);
        }
        push_s(&mut argv, "--emit", &alloc);
        push_s(&mut argv, self.emit.cli_str(), &alloc);
        if let EmitMode::Standalone { lto, .. } = self.emit {
            push_s(&mut argv, "--lto", &alloc);
            push_s(&mut argv, lto.as_str(), &alloc);
        }
        if self.profile == Profile::Release {
            push_s(&mut argv, "--release", &alloc);
        }
        for target in self.targets.iter() {
            push_s(&mut argv, "--target", &alloc);
            push_s(&mut argv, target.as_str(), &alloc);
        }
        if let Some(out) = &self.out {
            push_s(&mut argv, "--output", &alloc);
            push_s(&mut argv, out.as_str(), &alloc);
        }
        if let Some(out_dir) = &self.out_dir {
            push_s(&mut argv, "--out-dir", &alloc);
            push_s(&mut argv, out_dir.as_str(), &alloc);
        }
        if let Some(pgo) = &self.pgo_profile {
            push_s(&mut argv, "--pgo-profile", &alloc);
            push_s(&mut argv, pgo.as_str(), &alloc);
        }
        if self.opt_all {
            push_s(&mut argv, "--opt-all", &alloc);
        }
        if self.allow_unsafe {
            push_s(&mut argv, "--allow-unsafe", &alloc);
        }
        if let Some(workers) = self.workers {
            push_s(&mut argv, "--workers", &alloc);
            push_u32(&mut argv, workers, &alloc);
        }
        push_debug(&mut argv, self.debug, &alloc);
        argv
    }
}

impl<A: Allocator + Clone> Clone for BuildSpec<A> {
    fn clone(&self) -> Self {
        Self {
            packages: self.packages.clone(),
            bin: self.bin.clone(),
            profile: self.profile,
            emit: self.emit,
            targets: self.targets.clone(),
            out: self.out.clone(),
            out_dir: self.out_dir.clone(),
            pgo_profile: self.pgo_profile.clone(),
            opt_all: self.opt_all,
            allow_unsafe: self.allow_unsafe,
            workers: self.workers,
            debug: self.debug,
        }
    }
}

impl<A: Allocator, B: Allocator> PartialEq<BuildSpec<B>> for BuildSpec<A> {
    fn eq(&self, other: &BuildSpec<B>) -> bool {
        str_vec_eq(&self.packages, &other.packages)
            && opt_str_eq(&self.bin, &other.bin)
            && self.profile == other.profile
            && self.emit == other.emit
            && str_vec_eq(&self.targets, &other.targets)
            && opt_str_eq(&self.out, &other.out)
            && opt_str_eq(&self.out_dir, &other.out_dir)
            && opt_str_eq(&self.pgo_profile, &other.pgo_profile)
            && self.opt_all == other.opt_all
            && self.allow_unsafe == other.allow_unsafe
            && self.workers == other.workers
            && self.debug == other.debug
    }
}

impl<A: Allocator> Eq for BuildSpec<A> {}

impl<A: Allocator> fmt::Debug for BuildSpec<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BuildSpec")
            .field("packages", &self.packages)
            .field("bin", &self.bin)
            .field("profile", &self.profile)
            .field("emit", &self.emit)
            .field("targets", &self.targets)
            .field("out", &self.out)
            .field("out_dir", &self.out_dir)
            .field("pgo_profile", &self.pgo_profile)
            .field("opt_all", &self.opt_all)
            .field("allow_unsafe", &self.allow_unsafe)
            .field("workers", &self.workers)
            .field("debug", &self.debug)
            .finish()
    }
}

/// Canonical typed test specification shared by `blaze repl`, `blaze eval`, `blaze mcp`, and
/// `blaze test '{...}'`.
pub struct TestSpec<A: Allocator> {
    pub packages: Vec<String<A>, A>,
    pub filter: Option<String<A>>,
    pub workers: Option<u32>,
    pub lib: bool,
    pub doc: bool,
    pub fail_fast: Option<bool>,
    pub allow_unsafe: bool,
    pub debug: DebugOpts,
}

impl<A: Allocator> TestSpec<A> {
    /// Default empty test specification.
    pub fn default_in(alloc: A) -> Self {
        Self {
            packages: Vec::new_in(alloc),
            filter: None,
            workers: None,
            lib: false,
            doc: false,
            fail_fast: None,
            allow_unsafe: false,
            debug: DebugOpts::NONE,
        }
    }

    /// Deep-clone into another allocator `alloc`.
    pub fn clone_in<B: Allocator + Clone>(&self, alloc: B) -> TestSpec<B> {
        TestSpec {
            packages: clone_str_vec(&self.packages, alloc.clone()),
            filter: self.filter.as_ref().map(|s| String::from_str_in(s.as_str(), alloc)),
            workers: self.workers,
            lib: self.lib,
            doc: self.doc,
            fail_fast: self.fail_fast,
            allow_unsafe: self.allow_unsafe,
            debug: self.debug,
        }
    }

    /// Convert this [`TestSpec`] into ONE canonical `blaze test` argv.
    pub fn to_cli_argv_in<B: Allocator + Clone>(&self, alloc: B) -> Vec<String<B>, B> {
        let mut argv = Vec::new_in(alloc.clone());
        push_s(&mut argv, "blaze", &alloc);
        push_s(&mut argv, "test", &alloc);
        for pkg in self.packages.iter() {
            push_s(&mut argv, "-p", &alloc);
            push_s(&mut argv, pkg.as_str(), &alloc);
        }
        if self.lib {
            push_s(&mut argv, "--lib", &alloc);
        }
        if self.doc {
            push_s(&mut argv, "--doc", &alloc);
        }
        match self.fail_fast {
            Some(true) => push_s(&mut argv, "--fail-fast", &alloc),
            Some(false) => push_s(&mut argv, "--no-fail-fast", &alloc),
            None => {}
        }
        if self.allow_unsafe {
            push_s(&mut argv, "--allow-unsafe", &alloc);
        }
        if let Some(workers) = self.workers {
            push_s(&mut argv, "--workers", &alloc);
            push_u32(&mut argv, workers, &alloc);
        }
        push_debug(&mut argv, self.debug, &alloc);
        if let Some(filter) = &self.filter {
            push_s(&mut argv, "--", &alloc);
            push_s(&mut argv, filter.as_str(), &alloc);
        }
        argv
    }
}

impl<A: Allocator + Clone> Clone for TestSpec<A> {
    fn clone(&self) -> Self {
        Self {
            packages: self.packages.clone(),
            filter: self.filter.clone(),
            workers: self.workers,
            lib: self.lib,
            doc: self.doc,
            fail_fast: self.fail_fast,
            allow_unsafe: self.allow_unsafe,
            debug: self.debug,
        }
    }
}

impl<A: Allocator, B: Allocator> PartialEq<TestSpec<B>> for TestSpec<A> {
    fn eq(&self, other: &TestSpec<B>) -> bool {
        str_vec_eq(&self.packages, &other.packages)
            && opt_str_eq(&self.filter, &other.filter)
            && self.workers == other.workers
            && self.lib == other.lib
            && self.doc == other.doc
            && self.fail_fast == other.fail_fast
            && self.allow_unsafe == other.allow_unsafe
            && self.debug == other.debug
    }
}

impl<A: Allocator> Eq for TestSpec<A> {}

impl<A: Allocator> fmt::Debug for TestSpec<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TestSpec")
            .field("packages", &self.packages)
            .field("filter", &self.filter)
            .field("workers", &self.workers)
            .field("lib", &self.lib)
            .field("doc", &self.doc)
            .field("fail_fast", &self.fail_fast)
            .field("allow_unsafe", &self.allow_unsafe)
            .field("debug", &self.debug)
            .finish()
    }
}

/// `#[cfg]` evaluation matrix mode for [`CheckSpec`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum CfgMatrixMode {
    /// Default: check only the active target/feature configuration (zero extra overhead).
    #[default]
    Default,
    /// Check all `#[cfg(...)]` configurations (`--all-cfgs`).
    AllCfgs,
}

impl CfgMatrixMode {
    /// Canonical lowercase wire spelling (`"default"` or `"all_cfgs"`).
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Default => "default",
            Self::AllCfgs => "all_cfgs",
        }
    }

    /// Strict parser accepting only `"default"` or `"all_cfgs"`.
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "default" => Some(Self::Default),
            "all_cfgs" => Some(Self::AllCfgs),
            _ => None,
        }
    }
}

impl fmt::Display for CfgMatrixMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Canonical typed check specification shared by `blaze repl`, `blaze eval`, and `blaze check '{...}'`.
pub struct CheckSpec<A: Allocator> {
    pub packages: Vec<String<A>, A>,
    pub targets: Vec<String<A>, A>,
    pub verify: Option<bool>,
    /// Opt-in certifying compilation (`--certify`; default `false`, 0 ms overhead when off).
    pub certify: bool,
    /// `#[cfg]` check matrix mode (`Default` vs `AllCfgs` / `--all-cfgs`).
    pub matrix: CfgMatrixMode,
    pub allow_unsafe: bool,
    pub workers: Option<u32>,
    pub debug: DebugOpts,
}

impl<A: Allocator> CheckSpec<A> {
    /// Default workspace check specification (`certify: false`, `matrix: CfgMatrixMode::Default`).
    pub fn default_in(alloc: A) -> Self
    where
        A: Clone,
    {
        Self {
            packages: Vec::new_in(alloc.clone()),
            targets: Vec::new_in(alloc),
            verify: None,
            certify: false,
            matrix: CfgMatrixMode::Default,
            allow_unsafe: false,
            workers: None,
            debug: DebugOpts::NONE,
        }
    }

    /// Deep-clone into another allocator `alloc`.
    pub fn clone_in<B: Allocator + Clone>(&self, alloc: B) -> CheckSpec<B> {
        CheckSpec {
            packages: clone_str_vec(&self.packages, alloc.clone()),
            targets: clone_str_vec(&self.targets, alloc),
            verify: self.verify,
            certify: self.certify,
            matrix: self.matrix,
            allow_unsafe: self.allow_unsafe,
            workers: self.workers,
            debug: self.debug,
        }
    }

    /// Convert this [`CheckSpec`] into ONE canonical `blaze check` argv.
    pub fn to_cli_argv_in<B: Allocator + Clone>(&self, alloc: B) -> Vec<String<B>, B> {
        let mut argv = Vec::new_in(alloc.clone());
        push_s(&mut argv, "blaze", &alloc);
        push_s(&mut argv, "check", &alloc);
        for pkg in self.packages.iter() {
            push_s(&mut argv, "-p", &alloc);
            push_s(&mut argv, pkg.as_str(), &alloc);
        }
        for target in self.targets.iter() {
            push_s(&mut argv, "--target", &alloc);
            push_s(&mut argv, target.as_str(), &alloc);
        }
        match self.verify {
            Some(true) => push_s(&mut argv, "--verify", &alloc),
            Some(false) => push_s(&mut argv, "--no-verify", &alloc),
            None => {}
        }
        if self.certify {
            push_s(&mut argv, "--certify", &alloc);
        }
        if self.matrix == CfgMatrixMode::AllCfgs {
            push_s(&mut argv, "--all-cfgs", &alloc);
        }
        if self.allow_unsafe {
            push_s(&mut argv, "--allow-unsafe", &alloc);
        }
        if let Some(workers) = self.workers {
            push_s(&mut argv, "--workers", &alloc);
            push_u32(&mut argv, workers, &alloc);
        }
        push_debug(&mut argv, self.debug, &alloc);
        argv
    }
}

impl<A: Allocator + Clone> Clone for CheckSpec<A> {
    fn clone(&self) -> Self {
        Self {
            packages: self.packages.clone(),
            targets: self.targets.clone(),
            verify: self.verify,
            certify: self.certify,
            matrix: self.matrix,
            allow_unsafe: self.allow_unsafe,
            workers: self.workers,
            debug: self.debug,
        }
    }
}

impl<A: Allocator, B: Allocator> PartialEq<CheckSpec<B>> for CheckSpec<A> {
    fn eq(&self, other: &CheckSpec<B>) -> bool {
        str_vec_eq(&self.packages, &other.packages)
            && str_vec_eq(&self.targets, &other.targets)
            && self.verify == other.verify
            && self.certify == other.certify
            && self.matrix == other.matrix
            && self.allow_unsafe == other.allow_unsafe
            && self.workers == other.workers
            && self.debug == other.debug
    }
}

impl<A: Allocator> Eq for CheckSpec<A> {}

impl<A: Allocator> fmt::Debug for CheckSpec<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CheckSpec")
            .field("packages", &self.packages)
            .field("targets", &self.targets)
            .field("verify", &self.verify)
            .field("certify", &self.certify)
            .field("matrix", &self.matrix)
            .field("allow_unsafe", &self.allow_unsafe)
            .field("workers", &self.workers)
            .field("debug", &self.debug)
            .finish()
    }
}

/// Canonical typed run specification for `blaze run '{...}'`.
pub struct RunSpec<A: Allocator> {
    pub packages: Vec<String<A>, A>,
    pub bin: Option<String<A>>,
    pub args: Vec<String<A>, A>,
    pub pgo_profile: Option<String<A>>,
    pub allow_unsafe: bool,
    pub workers: Option<u32>,
    pub debug: DebugOpts,
}

impl<A: Allocator> RunSpec<A> {
    /// Convert this [`RunSpec`] into ONE canonical `blaze run` argv.
    pub fn to_cli_argv_in<B: Allocator + Clone>(&self, alloc: B) -> Vec<String<B>, B> {
        let mut argv = Vec::new_in(alloc.clone());
        push_s(&mut argv, "blaze", &alloc);
        push_s(&mut argv, "run", &alloc);
        for pkg in self.packages.iter() {
            push_s(&mut argv, "-p", &alloc);
            push_s(&mut argv, pkg.as_str(), &alloc);
        }
        if let Some(bin) = &self.bin {
            push_s(&mut argv, "--bin", &alloc);
            push_s(&mut argv, bin.as_str(), &alloc);
        }
        if let Some(pgo) = &self.pgo_profile {
            push_s(&mut argv, "--pgo-profile", &alloc);
            push_s(&mut argv, pgo.as_str(), &alloc);
        }
        if self.allow_unsafe {
            push_s(&mut argv, "--allow-unsafe", &alloc);
        }
        if let Some(workers) = self.workers {
            push_s(&mut argv, "--workers", &alloc);
            push_u32(&mut argv, workers, &alloc);
        }
        push_debug(&mut argv, self.debug, &alloc);
        if !self.args.is_empty() {
            push_s(&mut argv, "--", &alloc);
            for arg in self.args.iter() {
                push_s(&mut argv, arg.as_str(), &alloc);
            }
        }
        argv
    }
}

impl<A: Allocator + Clone> Clone for RunSpec<A> {
    fn clone(&self) -> Self {
        Self {
            packages: self.packages.clone(),
            bin: self.bin.clone(),
            args: self.args.clone(),
            pgo_profile: self.pgo_profile.clone(),
            allow_unsafe: self.allow_unsafe,
            workers: self.workers,
            debug: self.debug,
        }
    }
}

impl<A: Allocator, B: Allocator> PartialEq<RunSpec<B>> for RunSpec<A> {
    fn eq(&self, other: &RunSpec<B>) -> bool {
        str_vec_eq(&self.packages, &other.packages)
            && opt_str_eq(&self.bin, &other.bin)
            && str_vec_eq(&self.args, &other.args)
            && opt_str_eq(&self.pgo_profile, &other.pgo_profile)
            && self.allow_unsafe == other.allow_unsafe
            && self.workers == other.workers
            && self.debug == other.debug
    }
}

impl<A: Allocator> Eq for RunSpec<A> {}

impl<A: Allocator> fmt::Debug for RunSpec<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RunSpec")
            .field("packages", &self.packages)
            .field("bin", &self.bin)
            .field("args", &self.args)
            .field("pgo_profile", &self.pgo_profile)
            .field("allow_unsafe", &self.allow_unsafe)
            .field("workers", &self.workers)
            .field("debug", &self.debug)
            .finish()
    }
}

// ---------------------------------------------------------------------------
// Strict FromValue / ToValue codecs
// ---------------------------------------------------------------------------

impl<A: Allocator + Clone> FromValue<A> for LinkMode {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        match c.one_of(&["full", "incremental"])? {
            0 => Ok(Self::Full),
            1 => Ok(Self::Incremental),
            _ => unreachable!("`one_of` returns an index into the 2-element slice"),
        }
    }
}

impl<B: Allocator + Clone> ToValue<B> for LinkMode {
    fn to_value(&self, alloc: B) -> Value<B> {
        self.as_str().to_value(alloc)
    }
}

impl<A: Allocator + Clone> FromValue<A> for LtoMode {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        match c.one_of(&["thin", "full"])? {
            0 => Ok(Self::Thin),
            1 => Ok(Self::Full),
            _ => unreachable!("`one_of` returns an index into the 2-element slice"),
        }
    }
}

impl<B: Allocator + Clone> ToValue<B> for LtoMode {
    fn to_value(&self, alloc: B) -> Value<B> {
        self.as_str().to_value(alloc)
    }
}

impl<A: Allocator + Clone> FromValue<A> for Profile {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        match c.one_of(&["dev", "release"])? {
            0 => Ok(Self::Dev),
            1 => Ok(Self::Release),
            _ => unreachable!("`one_of` returns an index into the 2-element slice"),
        }
    }
}

impl<B: Allocator + Clone> ToValue<B> for Profile {
    fn to_value(&self, alloc: B) -> Value<B> {
        self.as_str().to_value(alloc)
    }
}

fn decode_standalone_fields<A: Allocator + Clone>(
    f: &Fields<'_, '_, '_, A>,
    profile: Profile,
) -> Result<EmitMode, ShapeError<A>> {
    let link = match f.cursor_opt("link")? {
        Some(lc) => lc.get::<LinkMode>()?,
        None => LinkMode::default_for_profile(profile),
    };
    let lto = match f.cursor_opt("lto")? {
        Some(lc) => lc.get::<LtoMode>()?,
        None => LtoMode::Thin,
    };
    Ok(EmitMode::Standalone { link, lto })
}

fn decode_emit_mode_with_profile<A: Allocator + Clone>(
    c: &Cursor<'_, '_, A>,
    profile: Profile,
) -> Result<EmitMode, ShapeError<A>> {
    match c.value().kind() {
        Kind::Text => match c.one_of(&["jit", "precompiled", "bundle", "standalone"])? {
            0 => Ok(EmitMode::Jit),
            1 => Ok(EmitMode::Precompiled),
            2 => Ok(EmitMode::Bundle),
            3 => Ok(EmitMode::Standalone {
                link: LinkMode::default_for_profile(profile),
                lto: LtoMode::Thin,
            }),
            _ => unreachable!("`one_of` returns an index into the 4-element slice"),
        },
        Kind::Map => c.fields(|f| {
            if let Some(sc) = f.cursor_opt("standalone")? {
                return sc.fields(|sf| decode_standalone_fields(sf, profile));
            }
            match f.cursor("kind")?.one_of(&["jit", "precompiled", "bundle", "standalone"])? {
                0 => Ok(EmitMode::Jit),
                1 => Ok(EmitMode::Precompiled),
                2 => Ok(EmitMode::Bundle),
                3 => decode_standalone_fields(f, profile),
                _ => unreachable!("`one_of` returns an index into the 4-element slice"),
            }
        }),
        Kind::Null | Kind::Bool | Kind::Int | Kind::Float | Kind::Bytes | Kind::List => {
            Err(c.expected(Kind::Text))
        }
    }
}

impl<A: Allocator + Clone> FromValue<A> for EmitMode {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        decode_emit_mode_with_profile(c, Profile::Dev)
    }
}

impl<B: Allocator + Clone> ToValue<B> for EmitMode {
    fn to_value(&self, alloc: B) -> Value<B> {
        match *self {
            Self::Jit => "jit".to_value(alloc),
            Self::Precompiled => "precompiled".to_value(alloc),
            Self::Bundle => "bundle".to_value(alloc),
            Self::Standalone { link, lto } => {
                let mut map = Map::new_in(alloc.clone());
                put(&mut map, "kind", "standalone", &alloc);
                put(&mut map, "link", &link, &alloc);
                put(&mut map, "lto", &lto, &alloc);
                Value::Map(map)
            }
        }
    }
}

fn take_workers_opt<A: Allocator + Clone>(
    f: &Fields<'_, '_, '_, A>,
) -> Result<Option<u32>, ShapeError<A>> {
    match f.cursor_opt("workers")? {
        Some(wc) => {
            if wc.is_null() {
                return Ok(None);
            }
            let n = wc.get::<u32>()?;
            if n == 0 {
                return Err(wc.invalid("workers", &"must be >= 1"));
            }
            Ok(Some(n))
        }
        None => Ok(None),
    }
}

/// Keep one triple per list entry. The CLI splits each `--target` on commas,
/// and treats a standalone `--` as the start of passthrough arguments.
#[blaze::pure]
pub fn validate_target_entry(entry: &str) -> Result<(), &'static str> {
    crate::validate_wire_text(entry)?;
    if entry == "--" {
        return Err("a target triple cannot be the passthrough separator '--'");
    }
    if entry.trim().is_empty() || entry.contains(',') {
        return Err("each targets entry must contain one nonempty target triple");
    }
    Ok(())
}

fn take_packages<A: Allocator + Clone>(
    f: &Fields<'_, '_, '_, A>,
    alloc: A,
) -> Result<Vec<String<A>, A>, ShapeError<A>> {
    crate::take_text_list(f, "packages", alloc, "package name", crate::validate_wire_text)
}

fn take_targets<A: Allocator + Clone>(
    f: &Fields<'_, '_, '_, A>,
    alloc: A,
) -> Result<Vec<String<A>, A>, ShapeError<A>> {
    crate::take_text_list(f, "targets", alloc, "target triple", validate_target_entry)
}

impl<A: Allocator + Clone> FromValue<A> for BuildSpec<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        c.fields(|f| {
            let alloc = c.alloc().clone();
            let packages = take_vec_or_empty::<String<A>, A>(f, "packages", alloc.clone())?;
            if let Err(msg) = crate::validate_package_names(&packages) {
                return Err(f.cursor("packages")?.invalid("BuildSpec.packages", &msg));
            }
            let bin = take_optional_text(f, "bin")?;
            let profile = match f.cursor_opt("profile")? {
                Some(pc) => pc.get::<Profile>()?,
                None => Profile::Dev,
            };
            let emit = match f.cursor_opt("emit")? {
                Some(ec) => decode_emit_mode_with_profile(&ec, profile)?,
                None => EmitMode::Jit,
            };
            let targets = take_targets(f, alloc)?;
            let out = take_optional_text(f, "out")?;
            let out_dir = take_optional_text(f, "out_dir")?;
            let pgo_profile = take_optional_text(f, "pgo_profile")?;
            let opt_all = take_bool_or_false(f, "opt_all")?;
            let allow_unsafe = take_bool_or_false(f, "allow_unsafe")?;
            let workers = take_workers_opt(f)?;
            let debug = take_debug_or_none(f)?;

            let spec = BuildSpec {
                packages,
                bin,
                profile,
                emit,
                targets,
                out,
                out_dir,
                pgo_profile,
                opt_all,
                allow_unsafe,
                workers,
                debug,
            };
            if let Err((field, msg)) = spec.validate_options() {
                return Err(f.cursor(field)?.invalid("BuildSpec", &msg));
            }

            Ok(spec)
        })
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for BuildSpec<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut map = Map::new_in(alloc.clone());
        put(&mut map, "packages", &self.packages, &alloc);
        if let Some(bin) = &self.bin {
            put(&mut map, "bin", bin, &alloc);
        }
        put(&mut map, "profile", &self.profile, &alloc);
        put(&mut map, "emit", &self.emit, &alloc);
        if !self.targets.is_empty() {
            put(&mut map, "targets", &self.targets, &alloc);
        }
        if let Some(out) = &self.out {
            put(&mut map, "out", out, &alloc);
        }
        if let Some(out_dir) = &self.out_dir {
            put(&mut map, "out_dir", out_dir, &alloc);
        }
        if let Some(pgo) = &self.pgo_profile {
            put(&mut map, "pgo_profile", pgo, &alloc);
        }
        if self.opt_all {
            put(&mut map, "opt_all", &self.opt_all, &alloc);
        }
        if self.allow_unsafe {
            put(&mut map, "allow_unsafe", &self.allow_unsafe, &alloc);
        }
        if let Some(workers) = &self.workers {
            put(&mut map, "workers", workers, &alloc);
        }
        if self.debug != DebugOpts::NONE {
            put(&mut map, "debug", &self.debug, &alloc);
        }
        Value::Map(map)
    }
}

impl<A: Allocator + Clone> FromValue<A> for TestSpec<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        c.fields(|f| {
            let packages = take_packages(f, c.alloc().clone())?;
            let filter = crate::take_test_filter(f)?;
            let workers = take_workers_opt(f)?;
            let lib = take_bool_or_false(f, "lib")?;
            let doc = take_bool_or_false(f, "doc")?;
            let fail_fast = f.take_opt("fail_fast")?;
            let allow_unsafe = take_bool_or_false(f, "allow_unsafe")?;
            let debug = take_debug_or_none(f)?;
            Ok(TestSpec { packages, filter, workers, lib, doc, fail_fast, allow_unsafe, debug })
        })
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for TestSpec<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut map = Map::new_in(alloc.clone());
        put(&mut map, "packages", &self.packages, &alloc);
        if let Some(filter) = &self.filter {
            put(&mut map, "filter", filter, &alloc);
        }
        if let Some(workers) = &self.workers {
            put(&mut map, "workers", workers, &alloc);
        }
        if self.lib {
            put(&mut map, "lib", &self.lib, &alloc);
        }
        if self.doc {
            put(&mut map, "doc", &self.doc, &alloc);
        }
        if let Some(ff) = &self.fail_fast {
            put(&mut map, "fail_fast", ff, &alloc);
        }
        if self.allow_unsafe {
            put(&mut map, "allow_unsafe", &self.allow_unsafe, &alloc);
        }
        if self.debug != DebugOpts::NONE {
            put(&mut map, "debug", &self.debug, &alloc);
        }
        Value::Map(map)
    }
}

impl<A: Allocator + Clone> FromValue<A> for CfgMatrixMode {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        match c.one_of(&["default", "all_cfgs"])? {
            0 => Ok(Self::Default),
            1 => Ok(Self::AllCfgs),
            _ => unreachable!("`one_of` returns an index into the 2-element slice"),
        }
    }
}

impl<B: Allocator + Clone> ToValue<B> for CfgMatrixMode {
    fn to_value(&self, alloc: B) -> Value<B> {
        self.as_str().to_value(alloc)
    }
}

impl<A: Allocator + Clone> FromValue<A> for CheckSpec<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        c.fields(|f| {
            let alloc = c.alloc().clone();
            let packages = take_packages(f, alloc.clone())?;
            let targets = take_targets(f, alloc)?;
            let verify = f.take_opt("verify")?;
            let certify = take_bool_or_false(f, "certify")?;
            let matrix = match f.cursor_opt("matrix")? {
                Some(mc) => mc.get::<CfgMatrixMode>()?,
                None => CfgMatrixMode::Default,
            };
            let allow_unsafe = take_bool_or_false(f, "allow_unsafe")?;
            let workers = take_workers_opt(f)?;
            let debug = take_debug_or_none(f)?;
            Ok(CheckSpec {
                packages,
                targets,
                verify,
                certify,
                matrix,
                allow_unsafe,
                workers,
                debug,
            })
        })
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for CheckSpec<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut map = Map::new_in(alloc.clone());
        put(&mut map, "packages", &self.packages, &alloc);
        if !self.targets.is_empty() {
            put(&mut map, "targets", &self.targets, &alloc);
        }
        if let Some(verify) = &self.verify {
            put(&mut map, "verify", verify, &alloc);
        }
        if self.certify {
            put(&mut map, "certify", &self.certify, &alloc);
        }
        if self.matrix != CfgMatrixMode::Default {
            put(&mut map, "matrix", &self.matrix, &alloc);
        }
        if self.allow_unsafe {
            put(&mut map, "allow_unsafe", &self.allow_unsafe, &alloc);
        }
        if let Some(workers) = &self.workers {
            put(&mut map, "workers", workers, &alloc);
        }
        if self.debug != DebugOpts::NONE {
            put(&mut map, "debug", &self.debug, &alloc);
        }
        Value::Map(map)
    }
}

impl<A: Allocator + Clone> FromValue<A> for RunSpec<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        c.fields(|f| {
            let alloc = c.alloc().clone();
            let packages = take_packages(f, alloc.clone())?;
            let bin = take_optional_text(f, "bin")?;
            let args = crate::take_args(f, alloc)?;
            let pgo_profile = take_optional_text(f, "pgo_profile")?;
            let allow_unsafe = take_bool_or_false(f, "allow_unsafe")?;
            let workers = take_workers_opt(f)?;
            let debug = take_debug_or_none(f)?;
            Ok(RunSpec { packages, bin, args, pgo_profile, allow_unsafe, workers, debug })
        })
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for RunSpec<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut map = Map::new_in(alloc.clone());
        put(&mut map, "packages", &self.packages, &alloc);
        if let Some(bin) = &self.bin {
            put(&mut map, "bin", bin, &alloc);
        }
        if !self.args.is_empty() {
            put(&mut map, "args", &self.args, &alloc);
        }
        if let Some(pgo) = &self.pgo_profile {
            put(&mut map, "pgo_profile", pgo, &alloc);
        }
        if self.allow_unsafe {
            put(&mut map, "allow_unsafe", &self.allow_unsafe, &alloc);
        }
        if let Some(workers) = &self.workers {
            put(&mut map, "workers", workers, &alloc);
        }
        if self.debug != DebugOpts::NONE {
            put(&mut map, "debug", &self.debug, &alloc);
        }
        Value::Map(map)
    }
}

// ---------------------------------------------------------------------------
// Public strict JSON & TAB codecs
// ---------------------------------------------------------------------------

/// Strictly decode an [`EmitMode`] from JSON (`"jit"`, `"precompiled"`, `"bundle"`, `"standalone"`,
/// or `{"kind":"standalone","link":"full"|"incremental"}`).
pub fn decode_emit_mode_json<A: Allocator + Clone>(
    json: &str,
    alloc: A,
) -> Result<EmitMode, ApiDecodeError<A>> {
    from_slice_in::<EmitMode, A>(json.as_bytes(), JsonLimits::SHIPPED, alloc).map_err(Into::into)
}

/// Encode `mode` as deterministic compact JSON.
pub fn encode_emit_mode_json<B: Allocator + Clone>(mode: EmitMode, alloc: B) -> String<B> {
    match to_string_of_in(&mode, JsonWriteOptions::COMPACT, alloc) {
        Ok(text) => text,
        Err(_) => unreachable!("EmitMode contains no Value::Bytes or non-finite floats"),
    }
}

/// Strictly decode a canonical [`BuildSpec`] from JSON (`blaze build '{...}'` / `blaze repl`).
pub fn decode_build_spec_json<A: Allocator + Clone>(
    json: &str,
    alloc: A,
) -> Result<BuildSpec<A>, ApiDecodeError<A>> {
    from_slice_in::<BuildSpec<A>, A>(json.as_bytes(), JsonLimits::SHIPPED, alloc)
        .map_err(Into::into)
}

/// Encode `spec` as deterministic compact JSON (sorted keys).
pub fn encode_build_spec_json<A: Allocator, B: Allocator + Clone>(
    spec: &BuildSpec<A>,
    alloc: B,
) -> String<B> {
    match to_string_of_in(spec, JsonWriteOptions::COMPACT, alloc) {
        Ok(text) => text,
        Err(_) => unreachable!("BuildSpec contains no Value::Bytes or non-finite floats"),
    }
}

/// Strictly decode a [`BuildSpec`] from compact `blaze-tab`.
pub fn decode_build_spec_tab<'a>(
    tab: &str,
    alloc: Alloc<'a>,
) -> Result<BuildSpec<Alloc<'a>>, ApiTabDecodeError<Alloc<'a>>> {
    decode_tab(tab, crate::TabLimits::SHIPPED.most_bytes, alloc)
}

/// Encode `spec` as compact LLM-first `blaze-tab`.
pub fn encode_build_spec_tab<A: Allocator>(spec: &BuildSpec<A>) -> cap::String using alloc: Alloc<'_> {
    encode_tab(spec)
}

/// Strictly decode a canonical [`TestSpec`] from JSON (`blaze test '{...}'`).
pub fn decode_test_spec_json<A: Allocator + Clone>(
    json: &str,
    alloc: A,
) -> Result<TestSpec<A>, ApiDecodeError<A>> {
    from_slice_in::<TestSpec<A>, A>(json.as_bytes(), JsonLimits::SHIPPED, alloc).map_err(Into::into)
}

/// Encode `spec` as deterministic compact JSON.
pub fn encode_test_spec_json<A: Allocator, B: Allocator + Clone>(
    spec: &TestSpec<A>,
    alloc: B,
) -> String<B> {
    match to_string_of_in(spec, JsonWriteOptions::COMPACT, alloc) {
        Ok(text) => text,
        Err(_) => unreachable!("TestSpec contains no Value::Bytes or non-finite floats"),
    }
}

/// Strictly decode a [`TestSpec`] from compact `blaze-tab`.
pub fn decode_test_spec_tab<'a>(
    tab: &str,
    alloc: Alloc<'a>,
) -> Result<TestSpec<Alloc<'a>>, ApiTabDecodeError<Alloc<'a>>> {
    decode_tab(tab, crate::TabLimits::SHIPPED.most_bytes, alloc)
}

/// Encode `spec` as compact LLM-first `blaze-tab`.
pub fn encode_test_spec_tab<A: Allocator>(spec: &TestSpec<A>) -> cap::String using alloc: Alloc<'_> {
    encode_tab(spec)
}

/// Strictly decode a canonical [`CheckSpec`] from JSON (`blaze check '{...}'`).
pub fn decode_check_spec_json<A: Allocator + Clone>(
    json: &str,
    alloc: A,
) -> Result<CheckSpec<A>, ApiDecodeError<A>> {
    from_slice_in::<CheckSpec<A>, A>(json.as_bytes(), JsonLimits::SHIPPED, alloc)
        .map_err(Into::into)
}

/// Encode `spec` as deterministic compact JSON.
pub fn encode_check_spec_json<A: Allocator, B: Allocator + Clone>(
    spec: &CheckSpec<A>,
    alloc: B,
) -> String<B> {
    match to_string_of_in(spec, JsonWriteOptions::COMPACT, alloc) {
        Ok(text) => text,
        Err(_) => unreachable!("CheckSpec contains no Value::Bytes or non-finite floats"),
    }
}

/// Strictly decode a [`CheckSpec`] from compact `blaze-tab`.
pub fn decode_check_spec_tab<'a>(
    tab: &str,
    alloc: Alloc<'a>,
) -> Result<CheckSpec<Alloc<'a>>, ApiTabDecodeError<Alloc<'a>>> {
    decode_tab(tab, crate::TabLimits::SHIPPED.most_bytes, alloc)
}

/// Encode `spec` as compact LLM-first `blaze-tab`.
pub fn encode_check_spec_tab<A: Allocator>(spec: &CheckSpec<A>) -> cap::String using alloc: Alloc<'_> {
    encode_tab(spec)
}

/// Strictly decode a canonical [`RunSpec`] from JSON (`blaze run '{...}'`).
pub fn decode_run_spec_json<A: Allocator + Clone>(
    json: &str,
    alloc: A,
) -> Result<RunSpec<A>, ApiDecodeError<A>> {
    from_slice_in::<RunSpec<A>, A>(json.as_bytes(), JsonLimits::SHIPPED, alloc).map_err(Into::into)
}

/// Encode `spec` as deterministic compact JSON.
pub fn encode_run_spec_json<A: Allocator, B: Allocator + Clone>(
    spec: &RunSpec<A>,
    alloc: B,
) -> String<B> {
    match to_string_of_in(spec, JsonWriteOptions::COMPACT, alloc) {
        Ok(text) => text,
        Err(_) => unreachable!("RunSpec contains no Value::Bytes or non-finite floats"),
    }
}

// ---------------------------------------------------------------------------
// Internal helpers
// ---------------------------------------------------------------------------

fn clone_str_vec<A: Allocator, B: Allocator + Clone>(
    src: &Vec<String<A>, A>,
    alloc: B,
) -> Vec<String<B>, B> {
    let mut out = Vec::with_capacity_in(src.len(), alloc.clone());
    for item in src.iter() {
        out.push(String::from_str_in(item.as_str(), alloc.clone()));
    }
    out
}

fn str_vec_eq<A: Allocator, B: Allocator>(
    a: &Vec<String<A>, A>,
    b: &Vec<String<B>, B>,
) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x.as_str() == y.as_str())
}

fn push_s<B: Allocator + Clone>(out: &mut Vec<String<B>, B>, s: &str, alloc: &B) {
    out.push(String::from_str_in(s, alloc.clone()));
}

fn push_debug<B: Allocator + Clone>(out: &mut Vec<String<B>, B>, debug: DebugOpts, alloc: &B) {
    if debug.stats {
        push_s(out, "--stats", alloc);
    }
    if debug.plain {
        // Match the RPC planner's plain diagnostic view.
        for word in ["--color", "never", "--view", "agent"] {
            push_s(out, word, alloc);
        }
    }
}

fn push_u32<B: Allocator + Clone>(out: &mut Vec<String<B>, B>, mut n: u32, alloc: &B) {
    let mut buf = [0u8; 10];
    let mut i = buf.len();
    loop {
        i -= 1;
        buf[i] = b'0' + (n % 10).to_le_bytes()[0];
        n /= 10;
        if n == 0 {
            break;
        }
    }
    if let Ok(s) = core::str::from_utf8(&buf[i..]) {
        out.push(String::from_str_in(s, alloc.clone()));
    }
}
