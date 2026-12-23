//! Sans-IO workspace and Rust AST analyzer.
//!
//! Takes an in-memory map of `(relative_path -> UTF-8 source text)` and produces a
//! [`WorkspaceAnalysis`] covering:
//! - every workspace crate and its Cargo dependencies classified via [`crate::catalog`],
//! - every `std::` / `alloc::` / third-party crate path, macro, and allocator site (parsed via
//!   blaze's lossless Rust 2024 CST/AST `syntax`),
//! - every ambient IO / effect site per function plus the intra-crate transitive effect closure,
//! - every implicit state-machine struct (structs mixing IO handles with phase/flag fields),
//! - every custom proc-macro crate and `#[proc_macro*]` entry point (for `comptime` / `const`
//!   reflection migration),
//! - every hard wall (`unsafe` FFI, `extern "C"`, `thread_local!`, interior-mutable `static`,
//!   fixed-signature trait impls).

use alloc::{
    borrow::ToOwned,
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec::Vec,
};

use blaze_own::Alloc;
use blaze_toml::{Document, Limits};
use syntax::{
    AstNode, AstToken, Edition, SourceFile, SyntaxKind,
    ast::{self, HasArgList, HasAttrs, HasGenericArgs, HasLoopBody, HasName, HasVisibility},
};

use crate::catalog::{
    DepDisposition, EffectKind, classify_call_effect, classify_macro_effect, is_c_interop_crate,
    is_cpp_interop_crate, is_io_handle_type, is_std_core_leaf, lookup_crate,
};

/// A pure in-memory snapshot of a Rust workspace (`relative_path -> text`).
#[derive(Debug, Clone, Default)]
pub struct WorkspaceSnapshot {
    pub files: BTreeMap<String, String>,
}

/// Classification of one Cargo dependency edge.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DepEdge {
    pub package: String,
    pub section: DepSection,
    pub is_workspace_internal: bool,
    pub disposition: Option<DepDisposition>,
    pub target: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DepSection {
    Normal,
    Dev,
    Build,
}

impl DepSection {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Normal => "dependencies",
            Self::Dev => "dev-dependencies",
            Self::Build => "build-dependencies",
        }
    }
}

/// One detected IO/effect site inside a function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EffectSite {
    pub kind: EffectKind,
    pub line: usize,
    pub snippet: String,
}

/// One analyzed Rust function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnAnalysis {
    pub file: String,
    pub name: String,
    pub qualified_name: String,
    pub line: usize,
    pub is_async: bool,
    pub is_pub: bool,
    pub is_unsafe: bool,
    pub in_trait_impl: Option<String>,
    pub direct_effects: Vec<EffectSite>,
    pub transitive_effects: BTreeSet<EffectKind>,
    pub callees: BTreeSet<String>,
    pub has_control_flow_across_io: bool,
    pub alloc_sites: usize,
}

impl FnAnalysis {
    /// Whether this function is a strong candidate to compile into an explicit sans-IO state machine.
    pub fn is_sm_candidate(&self) -> bool {
        if self.in_trait_impl.is_some() || self.is_unsafe {
            return false;
        }
        self.is_async
            || self.direct_effects.len() >= 2
            || (self.direct_effects.len() == 1 && self.has_control_flow_across_io)
    }
}

/// One struct detected as holding an implicit state machine or mixed IO + domain state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructSmCandidate {
    pub file: String,
    pub name: String,
    pub line: usize,
    pub io_fields: Vec<(String, String)>,
    pub phase_fields: Vec<(String, String)>,
    pub bool_flag_fields: Vec<String>,
    pub option_fields: Vec<(String, String)>,
    pub other_fields: Vec<(String, String)>,
}

impl StructSmCandidate {
    pub fn reason(&self) -> &'static str {
        if !self.io_fields.is_empty() && (!self.phase_fields.is_empty() || !self.bool_flag_fields.is_empty()) {
            "mixes live IO handles with phase/flag state (split into sans-IO core state enum + thin runtime driver)"
        } else if !self.io_fields.is_empty() {
            "holds live IO/clock handles inside a domain struct (separate sans-IO core from runtime driver)"
        } else {
            "implicit state machine via multiple bool/Option/phase fields (encode states in one enum)"
        }
    }
}

/// What kind of custom proc macro entry point was found.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ProcMacroKind {
    Derive,
    Attribute,
    FunctionLike,
}

impl ProcMacroKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Derive => "proc_macro_derive",
            Self::Attribute => "proc_macro_attribute",
            Self::FunctionLike => "proc_macro",
        }
    }
}

/// Detected pattern inside a custom proc macro, used to recommend the best `comptime`/`const` rewrite.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ProcMacroPattern {
    FieldReflection,
    VariantReflection,
    AttributeCodegen,
    TokenDsl,
}

impl ProcMacroPattern {
    pub const fn comptime_recommendation(self) -> &'static str {
        match self {
            Self::FieldReflection => {
                "rewrite as `const fn` over `core::mem::type_info::Type::of::<T>()` / `blaze_reflect::comptime` (eliminates `syn`/`quote`/`proc-macro2`)"
            }
            Self::VariantReflection => {
                "rewrite with `blaze_reflect::comptime::TaggedEnum` / `core::mem::type_info` enum reflection"
            }
            Self::AttributeCodegen => {
                "use `#[blaze::reflect]` and `inline for` over a typed descriptor"
            }
            Self::TokenDsl => {
                "parse the DSL in a `const fn` and generate types with `comptime fn(...) -> type`"
            }
        }
    }
}

/// One `#[proc_macro*]` entry point found in a custom proc-macro crate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProcMacroEntry {
    pub file: String,
    pub fn_name: String,
    pub derive_name: Option<String>,
    pub line: usize,
    pub kind: ProcMacroKind,
    pub pattern: ProcMacroPattern,
}

/// A hard wall that cannot be rewritten blindly without human/architectural intervention.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Wall {
    pub file: String,
    pub line: usize,
    pub kind: WallKind,
    pub detail: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum WallKind {
    ExternFfi,
    UnsafeBlock,
    ThreadLocal,
    InteriorMutableStatic,
    TraitSignature,
    ParseError,
}

impl WallKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ExternFfi => "extern-ffi",
            Self::UnsafeBlock => "unsafe-block",
            Self::ThreadLocal => "thread-local",
            Self::InteriorMutableStatic => "interior-mutable-static",
            Self::TraitSignature => "trait-signature",
            Self::ParseError => "parse-error",
        }
    }
}

/// Detected C / C++ interop usage (`bindgen`, `cc`, `cmake`, `cxx`, `autocxx`, `pkg-config`,
/// `#[cxx::bridge]`, or `include!(concat!(env!("OUT_DIR"), ...))`) that blaze replaces with
/// `blaze::c::import!` / `blaze::cpp::import!` and `[package.metadata.blaze.c]` (decisions D174/D176).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CInteropInfo {
    /// C/C++ build or bridge dependencies/tools detected (`bindgen`, `cc`, `cmake`, `cxx`, etc.).
    pub tools: BTreeSet<String>,
    /// True if C++ is used (`cxx`, `autocxx`, `.cpp(true)`, `.cc`/`.cpp`/`.hpp` files, `-std=c++*`).
    pub is_cpp: bool,
    /// Explicit C/C++ standard if detected (e.g. `"c++20"`, `"c11"`).
    pub std_flag: Option<String>,
    /// Header paths extracted from `build.rs` (`.header("...")`) or `#[cxx::bridge]` (`include!("...")`).
    pub headers: Vec<String>,
    /// Include directories extracted from `build.rs` (`.include("...")`, `-I...`).
    pub include_dirs: Vec<String>,
    /// C/C++ source files extracted from `build.rs` (`.file("...")`, `.files([...])`).
    pub source_files: Vec<String>,
    /// Preprocessor defines extracted from `build.rs` (`.define("K", ...)` or `-D...`).
    pub defines: Vec<(String, Option<String>)>,
    /// `include!(concat!(env!("OUT_DIR"), ...))` locations in `src/` to replace.
    pub out_dir_includes: Vec<String>,
    /// True if this crate has a `build.rs`.
    pub has_build_rs: bool,
}

impl CInteropInfo {
    pub fn is_present(&self) -> bool {
        !self.tools.is_empty()
    }

    pub fn import_macro(&self) -> &'static str {
        if self.is_cpp { "blaze::cpp::import!" } else { "blaze::c::import!" }
    }
}

/// Category of bare primitive that should become an explicit `blaze_newtype` (rules 76 & 85).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NewtypeKind {
    /// Affine `Offset` + `Len` pair (`Offset + Len -> Offset`, `Offset - Offset -> Len`, `Offset + Offset` forbidden).
    AffineOffsetLen,
    /// Opaque typed id (`*_id: u32/u64/usize` -> `blaze_kit::id!` or `blaze_newtype::newtype! { opaque ... }`).
    TypedId,
    /// Network port (`port: u16` -> `blaze_newtype::Port`).
    OpaquePort,
    /// Bare time duration (`*_ms` / `*_ns` / `*_us` / `*_secs` -> `core::time::Duration`).
    DurationUnit,
    /// Bare alignment (`align` / `alignment` -> `blaze_newtype::Alignment`, validated power of two).
    AlignmentPow2,
}

impl NewtypeKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AffineOffsetLen => "affine-offset-len",
            Self::TypedId => "typed-id",
            Self::OpaquePort => "opaque-port",
            Self::DurationUnit => "duration-unit",
            Self::AlignmentPow2 => "alignment-pow2",
        }
    }
}

/// One primitive-obsession parameter or struct field that should be promoted to a `blaze_newtype`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NewtypeCandidate {
    pub file: String,
    pub line: usize,
    pub owner: String,
    pub name: String,
    pub raw_type: String,
    pub kind: NewtypeKind,
    pub suggestion: String,
}

/// A migration that needs context beyond the parsed source.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Advisory {
    pub file: String,
    pub line: usize,
    pub rule: &'static str,
    pub detail: &'static str,
}

/// Complete analysis for one workspace crate.
#[derive(Debug, Clone)]
pub struct CrateAnalysis {
    pub name: String,
    pub dir: String,
    pub manifest_path: String,
    pub is_proc_macro: bool,
    pub rs_files: Vec<String>,
    pub deps: Vec<DepEdge>,
    pub std_modules: BTreeMap<String, usize>,
    pub core_only_std_sites: usize,
    pub non_core_std_sites: usize,
    pub alloc_sites: usize,
    pub map_sites: usize,
    pub lock_sites: usize,
    pub fmt_macro_sites: usize,
    pub functions: Vec<FnAnalysis>,
    pub struct_sm_candidates: Vec<StructSmCandidate>,
    pub proc_macro_entries: Vec<ProcMacroEntry>,
    pub c_interop: Option<CInteropInfo>,
    pub newtype_candidates: Vec<NewtypeCandidate>,
    pub builtin_derives_used: BTreeMap<String, usize>,
    pub walls: Vec<Wall>,
    pub advisories: Vec<Advisory>,
}

impl CrateAnalysis {
    pub fn external_normal_deps(&self) -> impl Iterator<Item = &DepEdge> {
        self.external_all_deps().filter(|d| d.section == DepSection::Normal)
    }

    pub fn external_all_deps(&self) -> impl Iterator<Item = &DepEdge> {
        self.deps.iter().filter(|d| !d.is_workspace_internal)
    }

    /// True if every external normal dependency of this crate is `DirectPackage` (can hit 0 external
    /// normal deps automatically!).
    pub fn can_reach_zero_external_deps_direct(&self) -> bool {
        self.external_normal_deps()
            .all(|d| d.disposition == Some(DepDisposition::DirectPackage))
    }

    /// True if every external normal dependency is either `DirectPackage` or `NeedsDecision` (can hit 0
    /// external deps if the user chooses replacement on decision crates).
    pub fn can_reach_zero_external_deps_with_decisions(&self) -> bool {
        self.external_normal_deps().all(|d| {
            matches!(
                d.disposition,
                Some(DepDisposition::DirectPackage | DepDisposition::NeedsDecision)
            )
        })
    }
}

/// Whole-workspace analysis result.
#[derive(Debug, Clone)]
pub struct WorkspaceAnalysis {
    pub crates: Vec<CrateAnalysis>,
    /// External package name -> sorted list of workspace crate names that depend on it.
    pub external_dep_users: BTreeMap<String, BTreeSet<String>>,
    /// Total `.rs` files parsed.
    pub total_rs_files: usize,
    /// Total functions analyzed.
    pub total_functions: usize,
    /// Total direct IO/effect sites found.
    pub total_effect_sites: usize,
    /// Total state-machine function candidates.
    pub total_sm_fn_candidates: usize,
    /// Total implicit state-machine struct candidates.
    pub total_sm_struct_candidates: usize,
    /// Total custom proc-macro crates.
    pub total_proc_macro_crates: usize,
    /// Total crates using C/C++ build scripts or binding generators (`bindgen`/`cc`/`cmake`/`cxx`/`pkg-config`).
    pub total_c_interop_crates: usize,
    /// Total primitive-obsession sites recommended for `blaze_newtype::newtype!` / `blaze_kit::id!`.
    pub total_newtype_candidates: usize,
}

/// Analyze an entire workspace snapshot without performing any IO. `alloc` is the scratch the
/// manifests are parsed in (blaze-toml); nothing made in it outlives the call.
pub fn analyze_workspace(snapshot: &WorkspaceSnapshot, alloc: Alloc<'_>) -> WorkspaceAnalysis {
    // 1. Discover every `Cargo.toml` with a `[package]` table (workspace crates).
    // Virtual and malformed manifests also form ownership boundaries. Never
    // rewrite their sources as part of an enclosing package.
    let mut owners = BTreeMap::new();
    for (path, text) in &snapshot.files {
        if path != "Cargo.toml" && !path.ends_with("/Cargo.toml") {
            continue;
        }
        let dir = parent_dir(path);
        let owner = parse_crate_manifest(text, alloc).map(|parsed| (parsed, path, Vec::new()));
        owners.insert(dir, owner);
    }

    for path in snapshot.files.keys().filter(|path| path.ends_with(".rs")) {
        let mut rest = path.as_str();
        loop {
            let dir = rest.rsplit_once('/').map_or("", |(dir, _)| dir);
            if let Some(owner) = owners.get_mut(dir) {
                if let Some((_, _, files)) = owner {
                    files.push(path.clone());
                }
                break;
            }
            if dir.is_empty() {
                break;
            }
            rest = dir;
        }
    }

    // 2. Analyze each crate.
    let mut crates = Vec::with_capacity(owners.len().min(crate::MAX_INITIAL_CAPACITY));
    let mut external_dep_users: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut total_rs_files = 0usize;
    let mut total_functions = 0usize;
    let mut total_effect_sites = 0usize;
    let mut total_sm_fn_candidates = 0usize;
    let mut total_sm_struct_candidates = 0usize;
    let mut total_proc_macro_crates = 0usize;
    let mut total_c_interop_crates = 0usize;
    let mut total_newtype_candidates = 0usize;

    for (dir, owner) in owners {
        let Some((parsed, path, rs_files)) = owner else { continue };
        let ParsedManifest { name, is_proc_macro, deps: raw_deps } = parsed;
        let manifest_path = path.clone();
        let mut deps = Vec::with_capacity(raw_deps.len().min(crate::MAX_INITIAL_CAPACITY));
        let mut c_interop = CInteropInfo::default();
        for (pkg, section, has_path_or_ws) in raw_deps {
            if is_c_interop_crate(&pkg) {
                c_interop.tools.insert(pkg.clone());
                if is_cpp_interop_crate(&pkg) {
                    c_interop.is_cpp = true;
                }
            }
            let is_internal = has_path_or_ws;
            let (disposition, target) = if is_internal {
                (None, None)
            } else {
                external_dep_users.entry(pkg.clone()).or_default().insert(name.clone());
                match lookup_crate(&pkg) {
                    Some(m) => (Some(m.disposition), Some(m.target.to_owned())),
                    None => (Some(DepDisposition::Unknown), None),
                }
            };
            deps.push(DepEdge { package: pkg, section, is_workspace_internal: is_internal, disposition, target });
        }

        total_rs_files = total_rs_files.saturating_add(rs_files.len());
        if is_proc_macro {
            total_proc_macro_crates = total_proc_macro_crates.saturating_add(1);
        }

        let mut std_modules: BTreeMap<String, usize> = BTreeMap::new();
        let mut core_only_std_sites = 0usize;
        let mut non_core_std_sites = 0usize;
        let mut alloc_sites = 0usize;
        let mut map_sites = 0usize;
        let mut lock_sites = 0usize;
        let mut fmt_macro_sites = 0usize;
        let mut functions = Vec::new();
        let mut struct_sm_candidates = Vec::new();
        let mut proc_macro_entries = Vec::new();
        let mut newtype_candidates = Vec::new();
        let mut builtin_derives_used: BTreeMap<String, usize> = BTreeMap::new();
        let mut walls = Vec::new();
        let mut advisories = Vec::new();

        for rs_path in &rs_files {
            if let Some(src) = snapshot.files.get(rs_path) {
                if let Some((offset, detail)) = crate::rust_source_issue(src) {
                    walls.push(Wall {
                        file: rs_path.clone(), line: line_of_offset(src, offset),
                        kind: WallKind::ParseError, detail,
                    });
                    continue;
                }
                let lines = LineIndex::new(src);
                let parse = SourceFile::parse(src, Edition::CURRENT);
                let errors = parse.errors_with_bodies();
                if !errors.is_empty() {
                    for err in errors {
                        walls.push(Wall {
                            file: rs_path.clone(),
                            line: lines.at(err.range().start().into()),
                            kind: WallKind::ParseError,
                            detail: err.to_string(),
                        });
                    }
                    continue;
                }
                let Some(root) = SourceFile::cast(parse.syntax_node()) else {
                    walls.push(Wall {
                        file: rs_path.clone(), line: 1, kind: WallKind::ParseError,
                        detail: "missing source file root".to_owned(),
                    });
                    continue;
                };
                let build_script = rs_path.rsplit_once('/').map_or("", |(parent, _)| parent) == dir
                    && rs_path.rsplit('/').next() == Some("build.rs");
                if build_script {
                    c_interop.has_build_rs = true;
                    analyze_build_rs_c_interop(&root, &mut c_interop);
                }
                analyze_c_interop_src_markers(rs_path, &root, &lines, &mut c_interop);
                if !build_script {
                    analyze_newtype_candidates_in_file(rs_path, &root, &lines, &mut |c| {
                        newtype_candidates.push(c);
                    });
                }
                analyze_rs_file(
                    rs_path,
                    &root,
                    &lines,
                    &mut std_modules,
                    &mut core_only_std_sites,
                    &mut non_core_std_sites,
                    &mut alloc_sites,
                    &mut map_sites,
                    &mut lock_sites,
                    &mut fmt_macro_sites,
                    &mut functions,
                    &mut struct_sm_candidates,
                    &mut proc_macro_entries,
                    &mut builtin_derives_used,
                    &mut walls,
                    &mut advisories,
                );
            }
        }

        // Preserve first-seen order (especially header search order), without
        // scanning every previously seen path at each builder call.
        for paths in [
            &mut c_interop.headers,
            &mut c_interop.include_dirs,
            &mut c_interop.source_files,
            &mut c_interop.out_dir_includes,
        ] {
            let mut seen = BTreeSet::new();
            paths.retain(|path| !path.is_empty() && seen.insert(path.clone()));
        }
        let mut define_names = BTreeSet::new();
        c_interop.defines.retain(|(name, _)| define_names.insert(name.clone()));
        let c_interop = if c_interop.is_present() {
            total_c_interop_crates = total_c_interop_crates.saturating_add(1);
            Some(c_interop)
        } else {
            None
        };

        // Propagate effects transitively across the crate's intra-crate call graph.
        propagate_transitive_effects(&mut functions);

        total_functions = total_functions.saturating_add(functions.len());
        for f in &functions {
            total_effect_sites = total_effect_sites.saturating_add(f.direct_effects.len());
            if f.is_sm_candidate() {
                total_sm_fn_candidates = total_sm_fn_candidates.saturating_add(1);
            }
        }
        total_sm_struct_candidates = total_sm_struct_candidates.saturating_add(struct_sm_candidates.len());
        total_newtype_candidates = total_newtype_candidates.saturating_add(newtype_candidates.len());

        crates.push(CrateAnalysis {
            name,
            dir,
            manifest_path,
            is_proc_macro,
            rs_files,
            deps,
            std_modules,
            core_only_std_sites,
            non_core_std_sites,
            alloc_sites,
            map_sites,
            lock_sites,
            fmt_macro_sites,
            functions,
            struct_sm_candidates,
            proc_macro_entries,
            c_interop,
            newtype_candidates,
            builtin_derives_used,
            walls,
            advisories,
        });
    }

    crates.sort_by(|a, b| a.name.cmp(&b.name));

    WorkspaceAnalysis {
        crates,
        external_dep_users,
        total_rs_files,
        total_functions,
        total_effect_sites,
        total_sm_fn_candidates,
        total_sm_struct_candidates,
        total_proc_macro_crates,
        total_c_interop_crates,
        total_newtype_candidates,
    }
}

struct ParsedManifest {
    name: String,
    is_proc_macro: bool,
    deps: Vec<(String, DepSection, bool)>,
}

fn parse_crate_manifest(text: &str, alloc: Alloc<'_>) -> Option<ParsedManifest> {
    Document::with_parsed(text, Limits::CARGO, alloc, |doc| {
        let root = doc.root();
        let pkg = root.get("package")?;
        let name = pkg.get("name")?.as_str()?.to_owned();

        let is_proc_macro = root
            .get("lib")
            .and_then(|lib| lib.get("proc-macro").or_else(|| lib.get("proc_macro")))
            .and_then(|v| v.as_bool())
            .unwrap_or(false);

        let mut deps = Vec::new();
        collect_dependencies(root, &mut deps);
        if let Some(targets) = root.get("target") {
            for target in targets.children() {
                collect_dependencies(target, &mut deps);
            }
        }
        Some(ParsedManifest { name, is_proc_macro, deps })
    })
    .unwrap_or(None)
}

fn collect_dependencies(root: blaze_toml::Item<'_, '_, '_>, deps: &mut Vec<(String, DepSection, bool)>) {
    for (sec_key, section) in [
        ("dependencies", DepSection::Normal),
        ("dev-dependencies", DepSection::Dev),
        ("build-dependencies", DepSection::Build),
    ] {
        if let Some(table) = root.get(sec_key) {
            for val in table.children() {
                let k = val.key();
                let pkg_name = val
                    .get("package")
                    .and_then(|p| p.as_str())
                    .unwrap_or(k)
                    .to_owned();
                let is_local = val.get("path").is_some()
                    || val.get("workspace").and_then(|w| w.as_bool()).unwrap_or(false);
                deps.push((pkg_name, section, is_local));
            }
        }
    }
}

fn parent_dir(path: &str) -> String {
    match path.rsplit_once('/') {
        Some((dir, _)) => dir.to_owned(),
        None => String::new(),
    }
}

pub(crate) struct LineIndex(Vec<usize>);

impl LineIndex {
    pub(crate) fn new(src: &str) -> Self {
        Self(src.match_indices('\n').map(|(offset, _)| offset).collect())
    }

    pub(crate) fn at(&self, offset: usize) -> usize {
        self.0.partition_point(|&newline| newline < offset) + 1
    }
}

/// Compute 1-based line number from byte offset.
pub fn line_of_offset(src: &str, offset: usize) -> usize {
    let clamped = offset.min(src.len());
    src.bytes().take(clamped).filter(|&b| b == b'\n').count() + 1
}

/// Drop trivia without interpreting comment text as path segments.
pub(crate) fn compact_path(node: &syntax::SyntaxNode) -> String {
    let mut path = String::new();
    for token in node.descendants_with_tokens().filter_map(|item| item.into_token()) {
        if !token.kind().is_trivia() {
            path.push_str(token.text());
        }
    }
    path
}

fn binding_scope(node: &syntax::SyntaxNode) -> bool {
    matches!(node.kind(), SyntaxKind::STMT_LIST | SyntaxKind::CLOSURE_EXPR
        | SyntaxKind::MATCH_ARM | SyntaxKind::FOR_EXPR | SyntaxKind::FN
        | SyntaxKind::IF_EXPR | SyntaxKind::WHILE_EXPR)
}

fn path_name(name: &str, shadowed: &BTreeSet<String>) -> bool {
    match name.trim_start_matches("::") {
        "Path" | "PathBuf" => !shadowed.contains(name) && !shadowed.contains("*"),
        "std::path::Path" | "std::path::PathBuf" => name.starts_with("::") || !shadowed.contains("std"),
        _ => false,
    }
}

fn path_type(mut ty: ast::Type, shadowed: &BTreeSet<String>) -> bool {
    while let ast::Type::RefType(reference) = &ty {
        let Some(inner) = reference.ty() else { return false };
        ty = inner;
    }
    path_name(&compact_path(ty.syntax()), shadowed)
}

fn path_constructor(expr: &ast::Expr, shadowed: &BTreeSet<String>) -> bool {
    let ast::Expr::CallExpr(call) = expr else { return false };
    let Some(ast::Expr::PathExpr(callee)) = call.expr() else { return false };
    let path = compact_path(callee.syntax());
    path.rsplit_once("::").is_some_and(|(ty, method)| {
        matches!(method, "new" | "from" | "with_capacity") && path_name(ty, shadowed)
    })
}

/// Inspect the last segment's own argument list, never commas inside an element type.
pub(crate) fn legacy_vector(path: &ast::Path, shadowed: &BTreeSet<String>) -> bool {
    let Some(segment) = path.segment() else { return false };
    let Some(name) = segment.name_ref() else { return false };
    let ident = name.text().trim_start_matches("r#");
    let named = matches!(ident, "UnmanagedVec" | "FrameVec" | "RegionVec");
    if !named && ident != "Vec" {
        return false;
    }
    let Some(parent) = path.syntax().parent() else { return false };
    if !matches!(parent.kind(), SyntaxKind::PATH_TYPE | SyntaxKind::PATH | SyntaxKind::PATH_EXPR) {
        return false;
    }
    if let Some(prefix) = path.qualifier() {
        let owner = compact_path(prefix.syntax());
        if !owner.starts_with("::") && owner.split("::").next().is_some_and(|root| shadowed.contains(root)) {
            return false;
        }
        if !matches!(owner.trim_start_matches("::"),
            "blaze_own" | "std::vec" | "alloc::vec")
        {
            return false;
        }
    } else if shadowed.contains(ident) || shadowed.contains("*") {
        return false;
    }
    if named {
        return parent.kind() != SyntaxKind::PATH_EXPR || segment.generic_arg_list().is_some();
    }
    segment.generic_arg_list().is_some_and(|list| {
        let mut args = list.generic_args();
        matches!(args.next(), Some(ast::GenericArg::TypeArg(_)))
            && matches!(args.next(), Some(ast::GenericArg::TypeArg(_)))
            && args.next().is_none()
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal single-pass file accumulator keeping all per-crate counters together"
)]
fn analyze_rs_file(
    file_path: &str,
    root: &SourceFile,
    lines: &LineIndex,
    std_modules: &mut BTreeMap<String, usize>,
    core_only_std_sites: &mut usize,
    non_core_std_sites: &mut usize,
    alloc_sites: &mut usize,
    map_sites: &mut usize,
    lock_sites: &mut usize,
    fmt_macro_sites: &mut usize,
    functions: &mut Vec<FnAnalysis>,
    struct_sm_candidates: &mut Vec<StructSmCandidate>,
    proc_macro_entries: &mut Vec<ProcMacroEntry>,
    builtin_derives_used: &mut BTreeMap<String, usize>,
    walls: &mut Vec<Wall>,
    advisories: &mut Vec<Advisory>,
) {
    let root_node = root.syntax();
    if crate::rewrite::import_budget(root).is_none() {
        walls.push(Wall {
            file: file_path.to_owned(),
            line: 1,
            kind: WallKind::ParseError,
            detail: "grouped imports exceed the expansion budget".to_owned(),
        });
        return;
    }
    let shadowed = crate::rewrite::migration_shadows(root);
    let mut bindings = BTreeMap::<syntax::TextSize, BTreeMap<String, bool>>::new();

    // Scan all nodes once for paths, macros, structs, functions, statics, extern blocks, derives.
    for event in root_node.preorder() {
        let node = match event {
            syntax::WalkEvent::Enter(node) => node,
            syntax::WalkEvent::Leave(node) => {
                if binding_scope(&node) {
                    drop(bindings.remove(&node.text_range().start()));
                } else if matches!(node.kind(), SyntaxKind::LET_STMT | SyntaxKind::LET_EXPR) {
                    // A binding starts after its initializer, including in a let chain.
                    let Some(scope) = node.ancestors().find(binding_scope) else { continue };
                    let (pat, path) = if let Some(stmt) = ast::LetStmt::cast(node.clone()) {
                        (stmt.pat(), stmt.ty().map_or_else(
                            || stmt.initializer().is_some_and(|expr| path_constructor(&expr, &shadowed)),
                            |ty| path_type(ty, &shadowed),
                        ))
                    } else {
                        (ast::LetExpr::cast(node).and_then(|expr| expr.pat()), false)
                    };
                    let Some(pat) = pat else { continue };
                    for binding in pat.syntax().descendants().filter_map(ast::IdentPat::cast) {
                        if let Some(name) = binding.name() {
                            bindings.entry(scope.text_range().start()).or_default()
                                .insert(name.text().to_owned(), path && binding.syntax() == pat.syntax());
                        }
                    }
                }
                continue;
            }
        };
        let offset = node.text_range().start();
        let mut advise = |rule: &'static str, detail: &'static str| {
            advisories.push(Advisory {
                file: file_path.to_owned(),
                line: lines.at(offset.into()),
                rule,
                detail,
            });
        };
        if node.kind() == SyntaxKind::MACRO_RULES {
            advise("macro-rules", crate::catalog::MACRO_RULES_GUIDANCE);
        } else if let Some(binding) = ast::IdentPat::cast(node.clone()) {
            let scope = node.ancestors().find(|n| binding_scope(n)
                || matches!(n.kind(), SyntaxKind::LET_STMT | SyntaxKind::LET_EXPR));
            if let (Some(name), Some(scope)) = (binding.name(), scope.filter(binding_scope)) {
                let path = node.parent().and_then(ast::Param::cast)
                    .and_then(|p| p.ty()).is_some_and(|ty| path_type(ty, &shadowed));
                bindings.entry(scope.text_range().start()).or_default().insert(name.text().to_owned(), path);
            }
        } else if let Some(call) = ast::CallExpr::cast(node.clone()) {
            if let Some(ast::Expr::PathExpr(callee)) = call.expr() {
                let path = compact_path(callee.syntax());
                let bare = path.trim_start_matches("::");
                if bare == "std::fs::write" && (path.starts_with("::") || !shadowed.contains("std"))
                    && call.arg_list().is_some_and(|args| args.args().count() == 2)
                {
                    advise("atomic-write", crate::catalog::WRITE_GUIDANCE);
                } else if bare.strip_suffix("::join").is_some_and(|ty| path_name(ty, &shadowed))
                    && call.arg_list().is_some_and(|args| args.args().count() == 2)
                {
                    advise("safe-join", crate::catalog::JOIN_GUIDANCE);
                }
            }
        } else if let Some(call) = ast::MethodCallExpr::cast(node.clone()) {
            if call.name_ref().is_some_and(|name| name.text() == "join")
                && call.arg_list().is_some_and(|args| args.args().count() == 1)
                && call.receiver().is_some_and(|recv| {
                    if let ast::Expr::PathExpr(name) = &recv {
                        let key = compact_path(name.syntax());
                        for scope in node.ancestors().filter(binding_scope) {
                            if let Some(path) = bindings.get(&scope.text_range().start()).and_then(|names| names.get(&key)) {
                                // The iterator and the else branch see outer bindings.
                                if ast::ForExpr::cast(scope.clone()).and_then(|expr| expr.loop_body())
                                    .is_some_and(|body| offset < body.syntax().text_range().start())
                                    || ast::IfExpr::cast(scope.clone()).and_then(|expr| expr.then_branch())
                                        .is_some_and(|body| offset >= body.syntax().text_range().end())
                                {
                                    continue;
                                }
                                return *path;
                            }
                            if scope.kind() == SyntaxKind::FN {
                                break;
                            }
                        }
                        return false;
                    }
                    path_constructor(&recv, &shadowed)
                })
            {
                advise("safe-join", crate::catalog::JOIN_GUIDANCE);
            }
        }
        if node.kind() == SyntaxKind::PATH {
            if ast::Path::cast(node.clone()).is_some_and(|path| legacy_vector(&path, &shadowed)) {
                advise("legacy-vector", crate::catalog::VECTOR_GUIDANCE);
            }
            // Only inspect outermost paths (skip sub-qualifier paths inside a longer path).
            if node.parent().is_some_and(|p| p.kind() == SyntaxKind::PATH) {
                continue;
            }
            let compact = compact_path(&node);
            if let Some(rest) = compact.strip_prefix("std::").or_else(|| compact.strip_prefix("::std::")) {
                let mod_name = rest.split("::").next().unwrap_or("");
                if !mod_name.is_empty() {
                    let count = std_modules.entry(mod_name.to_owned()).or_default();
                    *count = count.saturating_add(1);
                    if is_std_core_leaf(mod_name, rest) {
                        *core_only_std_sites = core_only_std_sites.saturating_add(1);
                    } else {
                        *non_core_std_sites = non_core_std_sites.saturating_add(1);
                    }
                }
            } else if compact.starts_with("alloc::") {
                *non_core_std_sites = non_core_std_sites.saturating_add(1);
            }

            // Count prelude allocation / collection / lock sites.
            let head = compact.split('<').next().unwrap_or(&compact);
            match head {
                "Vec" | "Vec::new" | "Vec::with_capacity" | "String" | "String::new" | "String::from"
                | "Box" | "Box::new" | "Arc" | "Arc::new" | "Rc" | "Rc::new" => {
                    *alloc_sites = alloc_sites.saturating_add(1);
                }
                "HashMap" | "HashSet" | "BTreeMap" | "BTreeSet" | "FxHashMap" | "FxHashSet"
                | "IndexMap" | "IndexSet" => {
                    *map_sites = map_sites.saturating_add(1);
                }
                "Mutex" | "RwLock" | "Condvar" | "OnceLock" | "LazyLock" => {
                    *lock_sites = lock_sites.saturating_add(1);
                }
                _ => {}
            }
        } else if node.kind() == SyntaxKind::MACRO_CALL {
            if let Some(mc) = ast::MacroCall::cast(node) {
                let mname = mc.path().map(|p| compact_path(p.syntax())).unwrap_or_default();
                let leaf = mname.rsplit("::").next().unwrap_or(&mname).trim();
                match leaf {
                    "format" | "vec" => {
                        *alloc_sites = alloc_sites.saturating_add(1);
                        if leaf == "format" {
                            *fmt_macro_sites = fmt_macro_sites.saturating_add(1);
                        }
                    }
                    "println" | "eprintln" | "print" | "eprint" | "write" | "writeln" => {
                        *fmt_macro_sites = fmt_macro_sites.saturating_add(1);
                    }
                    "thread_local" => {
                        let off: usize = mc.syntax().text_range().start().into();
                        walls.push(Wall {
                            file: file_path.to_owned(),
                            line: lines.at(off),
                            kind: WallKind::ThreadLocal,
                            detail: "thread_local! static (replace with blaze_runtime::workers::Slot or explicit context)".to_owned(),
                        });
                    }
                    _ => {}
                }
            }
        } else if node.kind() == SyntaxKind::ATTR {
            let Some(attribute) = ast::Attr::cast(node) else { continue };
            for attr in attribute.skip_cfg_attrs() {
                if let Some((name, tokens)) = attr.as_simple_call() {
                    if name != "derive" {
                        continue;
                    }
                    let names: BTreeSet<String> = tokens.syntax().children_with_tokens()
                        .filter(|element| element.kind() == SyntaxKind::IDENT)
                        .filter_map(|element| element.into_token())
                        .map(|token| token.text().to_owned())
                        .collect();
                    if !names.is_empty() {
                        advise("derive", crate::catalog::DERIVE_GUIDANCE);
                    }
                    for derive_name in [
                        "Serialize",
                        "Deserialize",
                        "Error",
                        "Pod",
                        "Zeroable",
                        "JsonSchema",
                        "Archive",
                        "Component",
                    ] {
                        if names.contains(derive_name) {
                            let count = builtin_derives_used.entry(derive_name.to_owned()).or_default();
                            *count = count.saturating_add(1);
                        }
                    }
                }
            }
        } else if node.kind() == SyntaxKind::EXTERN_BLOCK {
            let off: usize = node.text_range().start().into();
            walls.push(Wall {
                file: file_path.to_owned(),
                line: lines.at(off),
                kind: WallKind::ExternFfi,
                detail: "extern FFI block (keep isolated in a sys/driver crate)".to_owned(),
            });
        } else if node.kind() == SyntaxKind::STATIC {
            let Some(item) = ast::Static::cast(node.clone()) else { continue };
            if item.mut_token().is_some() || item.ty().is_some_and(|ty| {
                ty.syntax().descendants().filter_map(ast::NameRef::cast).any(|name| {
                    matches!(name.text(), "Mutex" | "RwLock" | "OnceLock" | "LazyLock")
                })
            }) {
                let off: usize = node.text_range().start().into();
                walls.push(Wall {
                    file: file_path.to_owned(),
                    line: lines.at(off),
                    kind: WallKind::InteriorMutableStatic,
                    detail: "global interior-mutable static (inject explicit state through Cx/driver)".to_owned(),
                });
            }
        } else if node.kind() == SyntaxKind::STRUCT {
            if let Some(st) = ast::Struct::cast(node) {
                if let Some(cand) = inspect_struct_for_sm(file_path, lines, &st) {
                    struct_sm_candidates.push(cand);
                }
            }
        } else if node.kind() == SyntaxKind::FN {
            if let Some(func) = ast::Fn::cast(node) {
                // Check if this function is a custom proc-macro entry point.
                if let Some(pm) = inspect_fn_for_proc_macro(file_path, lines, &func) {
                    proc_macro_entries.push(pm);
                }
                // Analyze function body for effects, calls, and control flow.
                if let Some(fa) = analyze_fn(file_path, lines, &func) {
                    functions.push(fa);
                }
            }
        }
    }
}

fn inspect_struct_for_sm(file_path: &str, lines: &LineIndex, st: &ast::Struct) -> Option<StructSmCandidate> {
    let name = st.name()?.text().to_string();
    let ast::FieldList::RecordFieldList(fields) = st.field_list()? else {
        return None;
    };

    let mut io_fields = Vec::new();
    let mut phase_fields = Vec::new();
    let mut bool_flag_fields = Vec::new();
    let mut option_fields = Vec::new();
    let mut other_fields = Vec::new();

    for field in fields.fields() {
        let fname = field.name().map(|n| n.text().to_string()).unwrap_or_default();
        let ty = field.ty()?;
        let fty_trimmed = ty.syntax().text().to_string();

        if is_io_handle_type(&fty_trimmed) {
            io_fields.push((fname, fty_trimmed));
        } else if fname.split('_').any(|part| matches!(part, "phase" | "state" | "stage" | "mode"))
            || ty.syntax().descendants().filter_map(ast::NameRef::cast).any(|name| {
                name.text().ends_with("Phase") || name.text().ends_with("State")
            })
        {
            phase_fields.push((fname, fty_trimmed));
        } else if fty_trimmed == "bool" {
            bool_flag_fields.push(fname);
        } else if fty_trimmed.starts_with("Option<") {
            option_fields.push((fname, fty_trimmed));
        } else {
            other_fields.push((fname, fty_trimmed));
        }
    }

    // Trigger when:
    // 1. Struct mixes live IO handles with domain state (at least 1 IO field and >= 2 total fields), OR
    // 2. Struct has an implicit state machine (phase field + >= 2 bool/Option fields, or >= 3 bool/Option flags).
    let has_mixed_io = !io_fields.is_empty() && (phase_fields.len() + bool_flag_fields.len() + option_fields.len() + other_fields.len() >= 1);
    let has_implicit_sm = (!phase_fields.is_empty() && (bool_flag_fields.len() + option_fields.len() >= 2))
        || (bool_flag_fields.len() >= 3 && !option_fields.is_empty());

    if !has_mixed_io && !has_implicit_sm {
        return None;
    }

    let off: usize = st.syntax().text_range().start().into();
    Some(StructSmCandidate {
        file: file_path.to_owned(),
        name,
        line: lines.at(off),
        io_fields,
        phase_fields,
        bool_flag_fields,
        option_fields,
        other_fields,
    })
}

fn inspect_fn_for_proc_macro(file_path: &str, lines: &LineIndex, func: &ast::Fn) -> Option<ProcMacroEntry> {
    let mut kind = None;
    let mut derive_name = None;

    for attr in func.attrs().flat_map(|attribute| attribute.skip_cfg_attrs()) {
        let Some(name) = attr.simple_name() else { continue };
        if name == "proc_macro_derive" {
            kind = Some(ProcMacroKind::Derive);
            if let Some((_, tokens)) = attr.as_simple_call() {
                derive_name = tokens.syntax().children_with_tokens()
                    .filter_map(|item| item.into_token())
                    .find(|token| token.kind() == SyntaxKind::IDENT)
                    .map(|token| token.text().to_owned());
            }
        } else if name == "proc_macro_attribute" {
            kind = Some(ProcMacroKind::Attribute);
        } else if name == "proc_macro" {
            kind = Some(ProcMacroKind::FunctionLike);
        }
    }

    let kind = kind?;
    let fn_name = func.name()?.text().to_string();
    let mut identifiers = BTreeSet::new();
    if let Some(body) = func.body() {
        for token in body.syntax().descendants_with_tokens().filter_map(|item| item.into_token()) {
            if token.kind() == SyntaxKind::IDENT {
                identifiers.insert(token.text().to_owned());
            }
        }
    }
    let pattern = if identifiers.contains("ItemEnum") || identifiers.contains("variants") {
        ProcMacroPattern::VariantReflection
    } else if identifiers.contains("ItemStruct") || identifiers.contains("Fields") || identifiers.contains("offset_of") {
        ProcMacroPattern::FieldReflection
    } else if kind == ProcMacroKind::Attribute {
        ProcMacroPattern::AttributeCodegen
    } else {
        ProcMacroPattern::TokenDsl
    };

    let off: usize = func.syntax().text_range().start().into();
    Some(ProcMacroEntry {
        file: file_path.to_owned(),
        fn_name,
        derive_name,
        line: lines.at(off),
        kind,
        pattern,
    })
}

fn analyze_fn(file_path: &str, lines: &LineIndex, func: &ast::Fn) -> Option<FnAnalysis> {
    let body = func.body()?;
    let name = func.name()?.text().to_string();
    let off: usize = func.syntax().text_range().start().into();
    let is_async = func.async_token().is_some();
    let is_pub = func.visibility().is_some();
    let is_unsafe = func.unsafe_token().is_some();

    // Detect whether this fn lives inside an `impl Trait for Type` or inherent `impl Type`.
    let mut in_trait_impl = None;
    let mut impl_prefix = None;
    for anc in func.syntax().ancestors().skip(1) {
        if let Some(imp) = ast::Impl::cast(anc) {
            if let Some(tr) = imp.trait_() {
                in_trait_impl = Some(tr.syntax().text().to_string());
            }
            if let Some(self_ty) = imp.self_ty() {
                impl_prefix = Some(self_ty.syntax().text().to_string());
            }
            break;
        }
    }

    let qualified_name = match impl_prefix {
        Some(ty) => format!("{ty}::{name}"),
        None => name.clone(),
    };

    let mut direct_effects = Vec::new();
    let mut callees = BTreeSet::new();
    let mut alloc_sites = 0usize;
    let mut has_control_flow = false;

    let mut walk = body.syntax().preorder();
    while let Some(event) = walk.next() {
        let syntax::WalkEvent::Enter(node) = event else { continue };
        // Local functions are analyzed separately. Defining one does not call it.
        if node.kind() == SyntaxKind::FN {
            walk.skip_subtree();
            continue;
        }
        if matches!(node.kind(), SyntaxKind::IF_EXPR | SyntaxKind::WHILE_EXPR | SyntaxKind::LOOP_EXPR | SyntaxKind::FOR_EXPR | SyntaxKind::MATCH_EXPR) {
            has_control_flow = true;
        } else if node.kind() == SyntaxKind::CALL_EXPR {
            if let Some(call) = ast::CallExpr::cast(node) {
                if let Some(ast::Expr::PathExpr(callee_expr)) = call.expr() {
                    let callee_txt = compact_path(callee_expr.syntax());
                    if let Some(eff) = classify_call_effect(&callee_txt) {
                        let coff: usize = call.syntax().text_range().start().into();
                        direct_effects.push(EffectSite {
                            kind: eff,
                            line: lines.at(coff),
                            snippet: truncate_snippet(call.syntax()),
                        });
                    } else {
                        let leaf = callee_txt.rsplit("::").next().unwrap_or(&callee_txt);
                        if !leaf.is_empty() && leaf.chars().next().is_some_and(|c| c.is_ascii_lowercase()) {
                            callees.insert(leaf.to_owned());
                        }
                    }
                    if matches!(
                        callee_txt.as_str(),
                        "Vec::new" | "Vec::with_capacity" | "String::new" | "String::from" | "Box::new" | "Arc::new"
                    ) {
                        alloc_sites = alloc_sites.saturating_add(1);
                    }
                }
            }
        } else if node.kind() == SyntaxKind::METHOD_CALL_EXPR {
            if let Some(mc) = ast::MethodCallExpr::cast(node) {
                let mname = mc.name_ref().map(|n| n.text().to_string()).unwrap_or_default();
                let network_receiver = || mc.receiver().is_some_and(|receiver| {
                    receiver.syntax().descendants().filter_map(ast::NameRef::cast).any(|name| {
                        name.text().split('_').any(|part| {
                            matches!(part, "sock" | "socket" | "stream" | "conn" | "connection")
                        })
                    })
                });
                if matches!(mname.as_str(), "read_to_end" | "read_exact" | "read_to_string")
                    && network_receiver()
                {
                    let coff: usize = mc.syntax().text_range().start().into();
                    direct_effects.push(EffectSite {
                        kind: EffectKind::NetRead,
                        line: lines.at(coff),
                        snippet: truncate_snippet(mc.syntax()),
                    });
                } else if matches!(mname.as_str(), "write" | "write_all")
                    && network_receiver()
                {
                    let coff: usize = mc.syntax().text_range().start().into();
                    direct_effects.push(EffectSite {
                        kind: EffectKind::NetWrite,
                        line: lines.at(coff),
                        snippet: truncate_snippet(mc.syntax()),
                    });
                } else if matches!(mname.as_str(), "to_string" | "to_owned" | "to_vec") {
                    alloc_sites = alloc_sites.saturating_add(1);
                }
            }
        } else if node.kind() == SyntaxKind::MACRO_CALL {
            if let Some(mc) = ast::MacroCall::cast(node) {
                let mname = mc.path().map(|p| compact_path(p.syntax())).unwrap_or_default();
                let leaf = mname.rsplit("::").next().unwrap_or(&mname).trim();
                if let Some(eff) = classify_macro_effect(leaf) {
                    let coff: usize = mc.syntax().text_range().start().into();
                    direct_effects.push(EffectSite {
                        kind: eff,
                        line: lines.at(coff),
                        snippet: truncate_snippet(mc.syntax()),
                    });
                } else if matches!(leaf, "format" | "vec") {
                    alloc_sites = alloc_sites.saturating_add(1);
                }
            }
        } else if node.kind() == SyntaxKind::AWAIT_EXPR {
            let coff: usize = node.text_range().start().into();
            direct_effects.push(EffectSite {
                kind: EffectKind::AwaitFuture,
                line: lines.at(coff),
                snippet: truncate_snippet(&node),
            });
        }
    }

    let transitive_effects: BTreeSet<EffectKind> = direct_effects.iter().map(|e| e.kind).collect();
    let has_control_flow_across_io = has_control_flow && !direct_effects.is_empty();

    Some(FnAnalysis {
        file: file_path.to_owned(),
        name,
        qualified_name,
        line: lines.at(off),
        is_async,
        is_pub,
        is_unsafe,
        in_trait_impl,
        direct_effects,
        transitive_effects,
        callees,
        has_control_flow_across_io,
        alloc_sites,
    })
}

fn propagate_transitive_effects(functions: &mut [FnAnalysis]) {
    // Each (name, effect) reaches its callers once, including recursive
    // cycles. Keep the existing conservative union for duplicate names.
    let mut callers: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    let mut pending = Vec::new();
    let mut seen = BTreeSet::new();
    let mut effects = Vec::with_capacity(functions.len().min(crate::MAX_INITIAL_CAPACITY));
    for (index, function) in functions.iter().enumerate() {
        effects.push(function.transitive_effects.clone());
        for callee in &function.callees {
            callers.entry(callee.as_str()).or_default().push(index);
        }
        for &effect in &function.transitive_effects {
            pending.push((function.name.as_str(), effect));
        }
    }
    while let Some((name, effect)) = pending.pop() {
        if seen.insert((name, effect)) {
            if let Some(indices) = callers.get(name) {
                for &index in indices {
                    if let Some((set, caller)) = effects.get_mut(index).zip(functions.get(index)) {
                        if set.insert(effect) {
                            pending.push((caller.name.as_str(), effect));
                        }
                    }
                }
            }
        }
    }
    for (function, result) in functions.iter_mut().zip(effects) {
        function.transitive_effects = result;
    }
}

fn truncate_snippet(node: &syntax::SyntaxNode) -> String {
    // Stop at the report limit even for nested calls with very large bodies.
    const LIMIT: usize = 96;
    let mut text = String::new();
    let mut space = false;
    for token in node.descendants_with_tokens().filter_map(|item| item.into_token()) {
        for ch in token.text().chars() {
            if ch.is_whitespace() {
                space = !text.is_empty();
                continue;
            }
            if space {
                text.push(' ');
                space = false;
            }
            if text.len() + ch.len_utf8() > LIMIT {
                let mut end = LIMIT - 3;
                while !text.is_char_boundary(end) {
                    end -= 1;
                }
                text.truncate(end);
                text.push_str("...");
                return text;
            }
            text.push(ch);
        }
    }
    text
}

fn unquote_str_literal(raw: &str) -> Option<String> {
    let text = raw.trim();
    let parsed = ast::Expr::parse(text, Edition::CURRENT);
    if !parsed.errors().is_empty() {
        return None;
    }
    let token = parsed.syntax_node().first_token()?;
    if token.text() != text {
        return None;
    }
    let literal = ast::String::cast(token)?;
    match literal.value() {
        Ok(value) => Some(value.into_owned()),
        Err(_) => None,
    }
}

fn looks_like_cpp_path(p: &str) -> bool {
    p.ends_with(".cc")
        || p.ends_with(".cpp")
        || p.ends_with(".cxx")
        || p.ends_with(".hpp")
        || p.ends_with(".hxx")
        || p.ends_with(".hh")
}

/// Extract concrete headers, include directories, source files, defines, and C/C++ standard from
/// a crate's `build.rs` via AST (`bindgen::Builder`, `cc::Build`, `cmake::Config`, `cxx_build`, `pkg_config`).
fn analyze_build_rs_c_interop(root: &SourceFile, info: &mut CInteropInfo) {
    for node in root.syntax().descendants() {
        if node.kind() == SyntaxKind::PATH {
            if node.parent().is_some_and(|p| p.kind() == SyntaxKind::PATH) {
                continue;
            }
            let txt = compact_path(&node);
            for (prefix, tool, is_cpp) in [
                ("bindgen::", "bindgen", false),
                ("cc::", "cc", false),
                ("cmake::", "cmake", false),
                ("cxx_build::", "cxx-build", true),
                ("autocxx_build::", "autocxx-build", true),
                ("pkg_config::", "pkg-config", false),
            ] {
                if txt.starts_with(prefix) {
                    info.tools.insert(tool.to_owned());
                    if is_cpp {
                        info.is_cpp = true;
                    }
                }
            }
        } else if node.kind() == SyntaxKind::METHOD_CALL_EXPR {
            let Some(mc) = ast::MethodCallExpr::cast(node) else { continue };
            let Some(name_ref) = mc.name_ref() else { continue };
            let mname = name_ref.text().to_string();
            let Some(arg_list) = mc.arg_list() else { continue };
            let mut args = arg_list.args().map(|a| a.syntax().text().to_string());
            let first = args.next();

            match mname.as_str() {
                "header" => {
                    if let Some(h) = first.as_ref().and_then(|a| unquote_str_literal(a)) {
                        if looks_like_cpp_path(&h) {
                            info.is_cpp = true;
                        }
                        info.headers.push(h);
                    }
                }
                "include" => {
                    if let Some(dir) = first.as_ref().and_then(|a| unquote_str_literal(a)) {
                        info.include_dirs.push(dir);
                    }
                }
                "file" => {
                    if let Some(f) = first.as_ref().and_then(|a| unquote_str_literal(a)) {
                        if looks_like_cpp_path(&f) {
                            info.is_cpp = true;
                        }
                        info.source_files.push(f);
                    }
                }
                "files" => {
                    if let Some(arg) = arg_list.args().next() {
                        for lit in arg.syntax().descendants().filter(|n| n.kind() == SyntaxKind::LITERAL) {
                            if let Some(f) = unquote_str_literal(&lit.text().to_string()) {
                                if looks_like_cpp_path(&f) {
                                    info.is_cpp = true;
                                }
                                info.source_files.push(f);
                            }
                        }
                    }
                }
                "define" => {
                    if let Some(k) = first.as_ref().and_then(|a| unquote_str_literal(a)) {
                        let val = args.next().and_then(|a| {
                            let t = a.trim();
                            if t == "None" {
                                None
                            } else if let Some(inner) = t.strip_prefix("Some(").and_then(|s| s.strip_suffix(')')) {
                                unquote_str_literal(inner)
                            } else {
                                unquote_str_literal(t)
                            }
                        });
                        info.defines.push((k, val));
                    }
                }
                "cpp" => {
                    if first.as_ref().is_some_and(|a| a.trim() == "true") {
                        info.is_cpp = true;
                    }
                }
                "std" => {
                    if let Some(s) = first.as_ref().and_then(|a| unquote_str_literal(a)) {
                        if s.starts_with("c++") || s.starts_with("gnu++") {
                            info.is_cpp = true;
                        }
                        info.std_flag = Some(s);
                    }
                }
                "clang_arg" | "flag" | "flag_if_supported" => {
                    if let Some(flag) = first.as_ref().and_then(|a| unquote_str_literal(a)) {
                        if let Some(inc) = flag.strip_prefix("-I") {
                            info.include_dirs.push(inc.to_owned());
                        } else if let Some(def) = flag.strip_prefix("-D") {
                            let (k, v) = match def.split_once('=') {
                                Some((k, v)) => (k.to_owned(), Some(v.to_owned())),
                                None => (def.to_owned(), None),
                            };
                            info.defines.push((k, v));
                        } else if let Some(std_v) = flag.strip_prefix("-std=") {
                            if std_v.starts_with("c++") || std_v.starts_with("gnu++") {
                                info.is_cpp = true;
                            }
                            info.std_flag = Some(std_v.to_owned());
                        } else if flag == "-xc++" || flag == "c++" {
                            info.is_cpp = true;
                        }
                    }
                }
                _ => {}
            }
        }
    }
}

/// Detect `#[cxx::bridge]` attributes and `include!(concat!(env!("OUT_DIR"), ...))` bindgen sites in `src/`.
fn analyze_c_interop_src_markers(file_path: &str, root: &SourceFile, lines: &LineIndex, info: &mut CInteropInfo) {
    for node in root.syntax().descendants() {
        if node.kind() == SyntaxKind::ATTR {
            let Some(attribute) = ast::Attr::cast(node) else { continue };
            for attr in attribute.skip_cfg_attrs() {
                let Some(path) = attr.path() else { continue };
                let txt = compact_path(path.syntax());
                if txt == "cxx::bridge" || txt == "::cxx::bridge" {
                    info.tools.insert("cxx".to_owned());
                    info.is_cpp = true;
                }
            }
        } else if node.kind() == SyntaxKind::MACRO_CALL {
            let Some(mc) = ast::MacroCall::cast(node) else { continue };
            let mpath = mc
                .path()
                .map(|p| compact_path(p.syntax()))
                .unwrap_or_default();
            if mpath == "include" || mpath.ends_with("::include") {
                let Some(tree) = mc.token_tree() else { continue };
                let uses_out_dir = tree.syntax().descendants_with_tokens()
                    .filter_map(|item| item.into_token())
                    .filter_map(ast::String::cast)
                    .any(|literal| literal.value().is_ok_and(|value| value.as_ref() == "OUT_DIR"));
                if uses_out_dir {
                    let line = lines.at(mc.syntax().text_range().start().into());
                    info.out_dir_includes.push(format!("{file_path}:{line}"));
                } else if info.tools.contains("cxx") {
                    // Inside `#[cxx::bridge]`, `include!("path/to/header.h")` names a C++ header.
                    let body = tree.syntax().text().to_string();
                    let inner = body.trim().trim_start_matches('(').trim_end_matches(')').trim();
                    if let Some(h) = unquote_str_literal(inner) {
                        info.headers.push(h);
                    }
                }
            }
        }
    }
}

fn is_bare_int_type(ty: &str) -> bool {
    matches!(ty.trim(), "u16" | "u32" | "u64" | "usize" | "i32" | "i64" | "isize")
}

/// Detect primitive-obsession parameters and struct fields (`offset`+`len` pairs, `*_id`, `port`,
/// `*_ms`/`*_ns`, `align`) that should become explicit `blaze_newtype::newtype!` / `blaze_kit::id!` types.
fn analyze_newtype_candidates_in_file(
    file_path: &str,
    root: &SourceFile,
    lines: &LineIndex,
    emit: &mut impl FnMut(NewtypeCandidate),
) {
    for node in root.syntax().descendants() {
        if node.kind() == SyntaxKind::FN {
            let Some(func) = ast::Fn::cast(node) else { continue };
            let Some(fname) = func.name() else { continue };
            let owner = format!("fn {}", fname.text());
            let line = lines.at(func.syntax().text_range().start().into());
            let Some(plist) = func.param_list() else { continue };
            let mut owned_pairs: Vec<(String, String)> = Vec::new();
            for p in plist.params() {
                let Some(pat) = p.pat() else { continue };
                let Some(ty) = p.ty() else { continue };
                let pname = pat.syntax().text().to_string();
                let pname = pname.trim().trim_start_matches("mut ").trim().to_owned();
                let ty_txt = ty.syntax().text().to_string().trim().to_owned();
                if is_bare_int_type(&ty_txt) {
                    owned_pairs.push((pname, ty_txt));
                }
            }
            let borrowed: Vec<(&str, &str)> =
                owned_pairs.iter().map(|(a, b)| (a.as_str(), b.as_str())).collect();
            classify_primitive_pairs(file_path, line, &owner, &borrowed, emit);
        } else if node.kind() == SyntaxKind::STRUCT {
            let Some(st) = ast::Struct::cast(node) else { continue };
            let Some(sname) = st.name() else { continue };
            let owner = format!("struct {}", sname.text());
            let line = lines.at(st.syntax().text_range().start().into());
            let Some(ast::FieldList::RecordFieldList(rfl)) = st.field_list() else { continue };
            let mut owned_pairs: Vec<(String, String)> = Vec::new();
            for f in rfl.fields() {
                let Some(fname) = f.name() else { continue };
                let Some(ty) = f.ty() else { continue };
                let ty_txt = ty.syntax().text().to_string().trim().to_owned();
                if is_bare_int_type(&ty_txt) {
                    owned_pairs.push((fname.text().to_string(), ty_txt));
                }
            }
            let borrowed: Vec<(&str, &str)> =
                owned_pairs.iter().map(|(a, b)| (a.as_str(), b.as_str())).collect();
            classify_primitive_pairs(file_path, line, &owner, &borrowed, emit);
        }
    }
}

fn classify_primitive_pairs(
    file_path: &str,
    line: usize,
    owner: &str,
    pairs: &[(&str, &str)],
    emit: &mut impl FnMut(NewtypeCandidate),
) {
    let has_offset = pairs
        .iter()
        .any(|&(n, _)| matches!(n, "offset" | "byte_offset" | "start" | "pos") || n.ends_with("_offset"));
    let has_len = pairs
        .iter()
        .any(|&(n, _)| matches!(n, "len" | "length" | "byte_len" | "size" | "end") || n.ends_with("_len"));
    if has_offset && has_len {
        let raw_ty = pairs
            .iter()
            .find(|&&(n, _)| matches!(n, "offset" | "byte_offset" | "start" | "pos") || n.ends_with("_offset"))
            .map(|&(_, t)| t)
            .unwrap_or("usize");
        let suggestion = if raw_ty == "u32" {
            "blaze_newtype::{TextOffset, TextLen, TextSpan}".to_owned()
        } else {
            "blaze_newtype::{ByteOffset, ByteLen, ByteSpan}".to_owned()
        };
        emit(NewtypeCandidate {
            file: file_path.to_owned(),
            line,
            owner: owner.to_owned(),
            name: "offset/len".to_owned(),
            raw_type: raw_ty.to_owned(),
            kind: NewtypeKind::AffineOffsetLen,
            suggestion,
        });
    }

    for &(name, ty) in pairs {
        if name.ends_with("_id") && name.len() > 3 {
            let mut pascal = String::with_capacity(name.len().min(crate::MAX_INITIAL_CAPACITY));
            write_pascal_id(name, &mut pascal);
            let suggestion = if ty == "u32" {
                format!("blaze_kit::id! {{ pub struct {pascal}; }}")
            } else {
                format!("blaze_newtype::newtype! {{ opaque pub struct {pascal}({ty}); }}")
            };
            emit(NewtypeCandidate {
                file: file_path.to_owned(),
                line,
                owner: owner.to_owned(),
                name: name.to_owned(),
                raw_type: ty.to_owned(),
                kind: NewtypeKind::TypedId,
                suggestion,
            });
        } else if (name == "port" || name.ends_with("_port")) && ty == "u16" {
            emit(NewtypeCandidate {
                file: file_path.to_owned(),
                line,
                owner: owner.to_owned(),
                name: name.to_owned(),
                raw_type: ty.to_owned(),
                kind: NewtypeKind::OpaquePort,
                suggestion: "blaze_newtype::Port".to_owned(),
            });
        } else if name.ends_with("_ms")
            || name.ends_with("_ns")
            || name.ends_with("_us")
            || name.ends_with("_secs")
            || name == "timeout_ms"
        {
            emit(NewtypeCandidate {
                file: file_path.to_owned(),
                line,
                owner: owner.to_owned(),
                name: name.to_owned(),
                raw_type: ty.to_owned(),
                kind: NewtypeKind::DurationUnit,
                suggestion: "core::time::Duration".to_owned(),
            });
        } else if matches!(name, "align" | "alignment") && matches!(ty, "usize" | "u64") {
            emit(NewtypeCandidate {
                file: file_path.to_owned(),
                line,
                owner: owner.to_owned(),
                name: name.to_owned(),
                raw_type: ty.to_owned(),
                kind: NewtypeKind::AlignmentPow2,
                suggestion: "blaze_newtype::Alignment".to_owned(),
            });
        }
    }
}

fn write_pascal_id(snake: &str, out: &mut String) {
    let mut cap = true;
    for c in snake.chars() {
        if c == '_' {
            cap = true;
        } else if cap {
            out.push(c.to_ascii_uppercase());
            cap = false;
        } else {
            out.push(c);
        }
    }
}
