//! Workspace root `[profile.<name>]` settings (`opt-level`, `debug`, `lto`, `overflow-checks`,
//! `codegen-units`, `inherits`) and per-package overrides (`[profile.<name>.package."*"]`,
//! `[profile.<name>.package.<pkg>]`), read sans-IO from the workspace root's manifest text.
//!
//! Cargo's profiles reference ("Profiles"):
//! - Built-in root profiles: `dev` (`opt-level = 0`, `debug = true`, `overflow-checks = true`,
//!   `lto = false`) and `release` (`opt-level = 3`, `debug = false`, `overflow-checks = false`,
//!   `lto = false`). Root profiles must not specify `inherits`.
//! - Built-in derived profiles: `test` inherits `dev` by default; `bench` inherits `release` by
//!   default.
//! - Custom profiles must specify `inherits`, which resolves transitively (cycles and unknown
//!   targets are refused loudly).
//! - Per-package overrides (`[profile.<name>.package.<pkg>]` and `[profile.<name>.package."*"]`)
//!   may override `opt-level`, `debug`, `overflow-checks`, and `codegen-units`; `lto` and
//!   `inherits` are refused inside package overrides.
//! - Profiles in a member's manifest are not read (Cargo: "profiles ... are only read from the
//!   root of the workspace").

use core::num::NonZeroU32;

use blaze_own::{Alloc, BTreeMap, String};
use blaze_toml::{Document, Item, Kind, Limits};

use super::{LayoutError, ManifestId, Span, Text};

/// A built-in root profile a command builds with: `run` and `test` take `Dev`, `export` takes
/// `Release`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BuiltinProfile {
    Dev,
    Release,
}

impl BuiltinProfile {
    /// The table's name under `[profile]`.
    pub const fn name(self) -> &'static str {
        match self {
            BuiltinProfile::Dev => "dev",
            BuiltinProfile::Release => "release",
        }
    }

    /// The profile's `overflow-checks` when the manifest does not set it.
    pub const fn default_overflow_checks(self) -> bool {
        match self {
            BuiltinProfile::Dev => true,
            BuiltinProfile::Release => false,
        }
    }

    /// The profile's `opt-level` when the manifest does not set it.
    pub const fn default_opt_level(self) -> OptLevel {
        match self {
            BuiltinProfile::Dev => OptLevel::Zero,
            BuiltinProfile::Release => OptLevel::Three,
        }
    }

    /// The profile's `debug` setting when the manifest does not set it.
    pub const fn default_debug(self) -> DebugInfo {
        match self {
            BuiltinProfile::Dev => DebugInfo::Full,
            BuiltinProfile::Release => DebugInfo::None,
        }
    }

    /// The profile's `lto` setting when the manifest does not set it.
    pub const fn default_lto(self) -> Lto {
        Lto::ThinLocal
    }
}

/// Typed `opt-level` setting (`0 | 1 | 2 | 3 | "0" | "1" | "2" | "3" | "s" | "z"`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OptLevel {
    Zero,
    One,
    Two,
    Three,
    Size,
    MinSize,
}

impl OptLevel {
    /// Cargo's canonical spelling (`"0"`, `"1"`, `"2"`, `"3"`, `"s"`, `"z"`).
    pub const fn as_str(self) -> &'static str {
        match self {
            OptLevel::Zero => "0",
            OptLevel::One => "1",
            OptLevel::Two => "2",
            OptLevel::Three => "3",
            OptLevel::Size => "s",
            OptLevel::MinSize => "z",
        }
    }

    /// Parses an integer `opt-level` (`0..=3`).
    pub const fn from_int(value: i64) -> Option<OptLevel> {
        match value {
            0 => Some(OptLevel::Zero),
            1 => Some(OptLevel::One),
            2 => Some(OptLevel::Two),
            3 => Some(OptLevel::Three),
            _ => None,
        }
    }

    /// Parses a string `opt-level` (`"0"`, `"1"`, `"2"`, `"3"`, `"s"`, `"z"`).
    pub fn parse_str(value: &str) -> Option<OptLevel> {
        match value {
            "0" => Some(OptLevel::Zero),
            "1" => Some(OptLevel::One),
            "2" => Some(OptLevel::Two),
            "3" => Some(OptLevel::Three),
            "s" => Some(OptLevel::Size),
            "z" => Some(OptLevel::MinSize),
            _ => None,
        }
    }
}

/// Typed `debug` setting (`false | 0 | "none"`, `"line-directives-only"`, `"line-tables-only"`,
/// `1 | "limited"`, `true | 2 | "full"`).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum DebugInfo {
    None,
    LineDirectivesOnly,
    LineTablesOnly,
    Limited,
    Full,
}

/// Typed `lto` setting (`"off"`, `false` -> thin-local, `"thin"`, `true | "fat"` -> fat).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Lto {
    Off,
    ThinLocal,
    Thin,
    Fat,
}

/// Whether a package being resolved is an external/dependency package or a workspace member.
/// Cargo applies `[profile.<name>.package."*"]` to non-workspace-member dependencies, whereas
/// named `[profile.<name>.package.<pkg>]` overrides apply to any matching package.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum PackageScope {
    Dependency,
    WorkspaceMember,
}

/// Per-package override settings under `[profile.<name>.package.<spec>]`.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub struct PackageProfile {
    pub opt_level: Option<OptLevel>,
    pub debug: Option<DebugInfo>,
    pub overflow_checks: Option<bool>,
    pub codegen_units: Option<NonZeroU32>,
}

/// One `[profile.<name>]` table as parsed from the workspace root manifest.
#[derive(Clone, PartialEq, Eq)]
pub struct ProfileTable<'a> {
    pub name: Text<'a>,
    pub inherits: Option<Text<'a>>,
    pub opt_level: Option<OptLevel>,
    pub debug: Option<DebugInfo>,
    pub lto: Option<Lto>,
    pub overflow_checks: Option<bool>,
    pub codegen_units: Option<NonZeroU32>,
    /// `[profile.<name>.package."*"]`, if written.
    pub wildcard_package: Option<PackageProfile>,
    /// `[profile.<name>.package.<pkg>]` overrides, sorted by package spec.
    pub packages: BTreeMap<Text<'a>, PackageProfile, Alloc<'a>>,
    pub span: Span,
}

/// Why parsing or validating `[profile.*]` tables failed.
pub enum ProfileError<'a> {
    /// The manifest is no TOML, or a table/value has the wrong TOML type.
    Layout(LayoutError<'a>),
    /// An `opt-level` integer or string outside `0..=3`, `"s"`, `"z"`.
    InvalidOptLevel { manifest: Text<'a>, profile: Text<'a>, package: Option<Text<'a>>, written: Text<'a>, at: Span },
    /// A `debug` value outside Cargo's valid forms.
    InvalidDebug { manifest: Text<'a>, profile: Text<'a>, package: Option<Text<'a>>, written: Text<'a>, at: Span },
    /// An `lto` value outside `bool`, `"off"`, `"thin"`, `"fat"`.
    InvalidLto { manifest: Text<'a>, profile: Text<'a>, written: Text<'a>, at: Span },
    /// A `codegen-units` integer that is `<= 0` or overflows `u32`.
    InvalidCodegenUnits { manifest: Text<'a>, profile: Text<'a>, package: Option<Text<'a>>, written: i64, at: Span },
    /// `inherits` specified in a root profile (`dev` or `release`).
    InheritsInRoot { manifest: Text<'a>, profile: Text<'a>, at: Span },
    /// A custom profile (not `dev`, `release`, `test`, `bench`) missing `inherits`.
    MissingInherits { manifest: Text<'a>, profile: Text<'a>, at: Span },
    /// `inherits` names a profile that is neither built-in nor defined in `[profile]`.
    UnknownInherits { manifest: Text<'a>, profile: Text<'a>, target: Text<'a>, at: Span },
    /// A cycle in `inherits` links.
    InheritsCycle { manifest: Text<'a>, profile: Text<'a>, at: Span },
    /// A setting (`lto`, `inherits`) forbidden inside `[profile.<name>.package.<spec>]`.
    ForbiddenInPackageOverride { manifest: Text<'a>, profile: Text<'a>, package: Text<'a>, key: &'static str, at: Span },
    /// An empty package override key (`[profile.<name>.package.""]`).
    EmptyPackageSpec { manifest: Text<'a>, profile: Text<'a>, at: Span },
}

impl ProfileError<'_> {
    /// Renders this profile error as text in `alloc`.
    pub fn describe_in<'b>(&self, alloc: Alloc<'b>) -> Text<'b> {
        let prefix = |manifest: &Text<'_>, span: &Span| {
            blaze_own::format_in!(alloc, "{} bytes {}..{}: ", manifest.as_str(), span.start, span.end)
        };
        let push_key_prefix = |out: &mut Text<'b>, profile: &Text<'_>, package: Option<&Text<'_>>| {
            out.push_str("profile.");
            out.push_str(profile.as_str());
            if let Some(pkg) = package {
                out.push_str(".package.");
                out.push_str(pkg.as_str());
            }
        };
        match self {
            ProfileError::Layout(error) => blaze_own::format_in!(alloc, "{error}"),
            ProfileError::InvalidOptLevel { manifest, profile, package, written, at: span } => {
                let mut out = prefix(manifest, span);
                out.push('`');
                push_key_prefix(&mut out, profile, package.as_ref());
                out.push_str(".opt-level = ");
                out.push_str(written.as_str());
                out.push_str("` is invalid: expected `0`, `1`, `2`, `3`, `\"s\"`, or `\"z\"`");
                out
            }
            ProfileError::InvalidDebug { manifest, profile, package, written, at: span } => {
                let mut out = prefix(manifest, span);
                out.push('`');
                push_key_prefix(&mut out, profile, package.as_ref());
                out.push_str(".debug = ");
                out.push_str(written.as_str());
                out.push_str("` is invalid: expected `bool`, `0..=2`, `\"none\"`, `\"line-directives-only\"`, `\"line-tables-only\"`, `\"limited\"`, or `\"full\"`");
                out
            }
            ProfileError::InvalidLto { manifest, profile, written, at: span } => {
                let mut out = prefix(manifest, span);
                out.push_str("`profile.");
                out.push_str(profile.as_str());
                out.push_str(".lto = ");
                out.push_str(written.as_str());
                out.push_str("` is invalid: expected `bool`, `\"off\"`, `\"thin\"`, or `\"fat\"`");
                out
            }
            ProfileError::InvalidCodegenUnits { manifest, profile, package, written, at: span } => {
                let mut out = prefix(manifest, span);
                out.push('`');
                push_key_prefix(&mut out, profile, package.as_ref());
                let tail = blaze_own::format_in!(alloc, ".codegen-units = {written}` is invalid: expected an integer in `1..={}`", u32::MAX);
                out.push_str(tail.as_str());
                out
            }
            ProfileError::InheritsInRoot { manifest, profile, at: span } => {
                let mut out = prefix(manifest, span);
                out.push_str("`profile.");
                out.push_str(profile.as_str());
                out.push_str(".inherits`: `");
                out.push_str(profile.as_str());
                out.push_str("` is a root profile and inherits from none");
                out
            }
            ProfileError::MissingInherits { manifest, profile, at: span } => {
                let mut out = prefix(manifest, span);
                out.push_str("`profile.");
                out.push_str(profile.as_str());
                out.push_str("`: custom profiles must specify `inherits`");
                out
            }
            ProfileError::UnknownInherits { manifest, profile, target, at: span } => {
                let mut out = prefix(manifest, span);
                out.push_str("`profile.");
                out.push_str(profile.as_str());
                out.push_str(".inherits = \"");
                out.push_str(target.as_str());
                out.push_str("\"` names an unknown profile");
                out
            }
            ProfileError::InheritsCycle { manifest, profile, at: span } => {
                let mut out = prefix(manifest, span);
                out.push_str("`profile.");
                out.push_str(profile.as_str());
                out.push_str(".inherits` forms a cycle");
                out
            }
            ProfileError::ForbiddenInPackageOverride { manifest, profile, package, key, at: span } => {
                let mut out = prefix(manifest, span);
                out.push_str("`profile.");
                out.push_str(profile.as_str());
                out.push_str(".package.");
                out.push_str(package.as_str());
                out.push('.');
                out.push_str(key);
                out.push_str("` may not be set in a package override");
                out
            }
            ProfileError::EmptyPackageSpec { manifest, profile, at: span } => {
                let mut out = prefix(manifest, span);
                out.push_str("`profile.");
                out.push_str(profile.as_str());
                out.push_str(".package.\"\"`: package override key must not be empty");
                out
            }
        }
    }
}

/// Why resolving a profile on a validated [`Profiles`] failed.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum UnknownProfileError<'p> {
    UnknownProfile { profile: &'p str },
}

impl UnknownProfileError<'_> {
    /// Renders this lookup error as text in `alloc`.
    pub fn describe_in<'b>(&self, alloc: Alloc<'b>) -> Text<'b> {
        match self {
            UnknownProfileError::UnknownProfile { profile } => {
                let mut out = String::from_str_in("unknown profile `", alloc);
                out.push_str(profile);
                out.push_str("`: not a built-in profile (`dev`, `release`, `test`, `bench`) or defined under `[profile]`");
                out
            }
        }
    }
}

/// All `[profile.*]` tables parsed and validated from a workspace root manifest.
#[derive(Clone, PartialEq, Eq)]
pub struct Profiles<'a> {
    tables: BTreeMap<Text<'a>, ProfileTable<'a>, Alloc<'a>>,
}

impl<'a> Profiles<'a> {
    /// Parses and validates all `[profile.*]` tables in the workspace root manifest `text`.
    pub fn parse(text: &str, id: ManifestId, path: &str, alloc: Alloc<'a>) -> Result<Profiles<'a>, ProfileError<'a>> {
        Document::with_parsed(text, Limits::CARGO, alloc, |doc| {
            let parser = ProfileParser { id, path, alloc };
            let mut tables: BTreeMap<Text<'a>, ProfileTable<'a>, Alloc<'a>> = BTreeMap::new_in(alloc);
            let mut inherits_spans: BTreeMap<Text<'a>, Span, Alloc<'a>> = BTreeMap::new_in(alloc);

            let Some(profiles) = doc.root().get("profile") else {
                return Ok(Profiles { tables });
            };
            if profiles.kind() != Kind::Table {
                return Err(ProfileError::Layout(LayoutError::Expected {
                    at: parser.span(profiles.span()),
                    key: "profile",
                    kind: "a table",
                }));
            }
            for entry in profiles.children() {
                let (table, inherits_span) = parser.parse_profile_table(entry)?;
                let name = table.name.clone_in(alloc);
                if let Some(span) = inherits_span {
                    inherits_spans.insert(name.clone_in(alloc), span);
                }
                tables.insert(name, table);
            }

            let parsed = Profiles { tables };
            // Verify-once: check that every `inherits` target exists and forms no cycle.
            // Each profile has one parent. A revisit during this walk is a cycle,
            // while a previous walk already exhausted the shared suffix.
            let mut visited = BTreeMap::new_in(alloc);
            for (name, table) in parsed.tables.iter() {
                let at = inherits_spans.get(name.as_str()).copied().unwrap_or(table.span);
                if let Some(target) = table.inherits.as_ref().filter(|target| !parsed.is_known(target.as_str())) {
                    return Err(ProfileError::UnknownInherits {
                        manifest: String::from_str_in(path, alloc),
                        profile: name.clone_in(alloc),
                        target: target.clone_in(alloc),
                        at,
                    });
                }
                let mut cur = name.as_str();
                loop {
                    if let Some(previous) = visited.insert(cur, name.as_str()) {
                        if previous != name.as_str() {
                            break;
                        }
                        return Err(ProfileError::InheritsCycle {
                            manifest: String::from_str_in(path, alloc),
                            profile: name.clone_in(alloc),
                            at,
                        });
                    }
                    match parsed.parent_of(cur) {
                        Some(next) => cur = next,
                        None => break,
                    }
                }
            }
            drop(visited);
            Ok(parsed)
        })
        .map_err(|error| ProfileError::Layout(LayoutError::Toml { manifest: String::from_str_in(path, alloc), error }))?
    }

    /// Returns the parsed `[profile.<name>]` table if explicitly written in the manifest.
    pub fn table(&self, profile: &str) -> Option<&ProfileTable<'a>> {
        self.tables.get(profile)
    }

    /// Resolves the effective [`OptLevel`] for `pkg_name` under `profile` (treating `pkg_name`
    /// as a dependency so `[profile.<name>.package."*"]` applies when no exact override exists).
    ///
    /// Precedence (deterministic, walking the `inherits` chain within each tier):
    /// 1. `[profile.<name>.package.<pkg_name>]` `opt-level`
    /// 2. `[profile.<name>.package."*"]` `opt-level`
    /// 3. `[profile.<name>]` `opt-level`
    /// 4. Root built-in default (`dev` -> `0`, `release` -> `3`).
    pub fn resolve_opt_level<'p>(&self, profile: &'p str, pkg_name: &str) -> Result<OptLevel, UnknownProfileError<'p>> {
        self.resolve_opt_level_for(profile, pkg_name, PackageScope::Dependency)
    }

    /// Resolves the effective [`OptLevel`] for `pkg_name` under `profile`, respecting `scope`
    /// (`PackageScope::WorkspaceMember` skips `[profile.<name>.package."*"]` per Cargo's rule).
    pub fn resolve_opt_level_for<'p>(
        &self,
        profile: &'p str,
        pkg_name: &str,
        scope: PackageScope,
    ) -> Result<OptLevel, UnknownProfileError<'p>> {
        let root = self.root_builtin(profile).ok_or(UnknownProfileError::UnknownProfile { profile })?;
        if let Some(opt) = self.walk_chain(profile, |t| t.packages.get(pkg_name).and_then(|p| p.opt_level)) {
            return Ok(opt);
        }
        if scope == PackageScope::Dependency {
            if let Some(opt) = self.walk_chain(profile, |t| t.wildcard_package.and_then(|p| p.opt_level)) {
                return Ok(opt);
            }
        }
        if let Some(opt) = self.walk_chain(profile, |t| t.opt_level) {
            return Ok(opt);
        }
        Ok(root.default_opt_level())
    }

    /// Resolves the effective [`DebugInfo`] for `pkg_name` under `profile` (as a dependency).
    pub fn resolve_debug<'p>(&self, profile: &'p str, pkg_name: &str) -> Result<DebugInfo, UnknownProfileError<'p>> {
        self.resolve_debug_for(profile, pkg_name, PackageScope::Dependency)
    }

    /// Resolves the effective [`DebugInfo`] for `pkg_name` under `profile`, respecting `scope`.
    pub fn resolve_debug_for<'p>(
        &self,
        profile: &'p str,
        pkg_name: &str,
        scope: PackageScope,
    ) -> Result<DebugInfo, UnknownProfileError<'p>> {
        let root = self.root_builtin(profile).ok_or(UnknownProfileError::UnknownProfile { profile })?;
        if let Some(d) = self.walk_chain(profile, |t| t.packages.get(pkg_name).and_then(|p| p.debug)) {
            return Ok(d);
        }
        if scope == PackageScope::Dependency {
            if let Some(d) = self.walk_chain(profile, |t| t.wildcard_package.and_then(|p| p.debug)) {
                return Ok(d);
            }
        }
        if let Some(d) = self.walk_chain(profile, |t| t.debug) {
            return Ok(d);
        }
        Ok(root.default_debug())
    }

    /// Resolves the effective `overflow-checks` for `pkg_name` under `profile` (as a dependency).
    pub fn resolve_overflow_checks<'p>(&self, profile: &'p str, pkg_name: &str) -> Result<bool, UnknownProfileError<'p>> {
        self.resolve_overflow_checks_for(profile, pkg_name, PackageScope::Dependency)
    }

    /// Resolves the effective `overflow-checks` for `pkg_name` under `profile`, respecting `scope`.
    pub fn resolve_overflow_checks_for<'p>(
        &self,
        profile: &'p str,
        pkg_name: &str,
        scope: PackageScope,
    ) -> Result<bool, UnknownProfileError<'p>> {
        let root = self.root_builtin(profile).ok_or(UnknownProfileError::UnknownProfile { profile })?;
        if let Some(v) = self.walk_chain(profile, |t| t.packages.get(pkg_name).and_then(|p| p.overflow_checks)) {
            return Ok(v);
        }
        if scope == PackageScope::Dependency {
            if let Some(v) = self.walk_chain(profile, |t| t.wildcard_package.and_then(|p| p.overflow_checks)) {
                return Ok(v);
            }
        }
        if let Some(v) = self.walk_chain(profile, |t| t.overflow_checks) {
            return Ok(v);
        }
        Ok(root.default_overflow_checks())
    }

    /// Resolves the effective `codegen-units` for `pkg_name` under `profile` (`None` when unset).
    pub fn resolve_codegen_units<'p>(&self, profile: &'p str, pkg_name: &str) -> Result<Option<NonZeroU32>, UnknownProfileError<'p>> {
        self.resolve_codegen_units_for(profile, pkg_name, PackageScope::Dependency)
    }

    /// Resolves the effective `codegen-units` for `pkg_name` under `profile`, respecting `scope`.
    pub fn resolve_codegen_units_for<'p>(
        &self,
        profile: &'p str,
        pkg_name: &str,
        scope: PackageScope,
    ) -> Result<Option<NonZeroU32>, UnknownProfileError<'p>> {
        let _root = self.root_builtin(profile).ok_or(UnknownProfileError::UnknownProfile { profile })?;
        if let Some(cgu) = self.walk_chain(profile, |t| t.packages.get(pkg_name).and_then(|p| p.codegen_units)) {
            return Ok(Some(cgu));
        }
        if scope == PackageScope::Dependency {
            if let Some(cgu) = self.walk_chain(profile, |t| t.wildcard_package.and_then(|p| p.codegen_units)) {
                return Ok(Some(cgu));
            }
        }
        Ok(self.walk_chain(profile, |t| t.codegen_units))
    }

    /// Resolves the effective [`Lto`] setting for `profile`.
    pub fn resolve_lto<'p>(&self, profile: &'p str) -> Result<Lto, UnknownProfileError<'p>> {
        let root = self.root_builtin(profile).ok_or(UnknownProfileError::UnknownProfile { profile })?;
        if let Some(lto) = self.walk_chain(profile, |t| t.lto) {
            return Ok(lto);
        }
        Ok(root.default_lto())
    }

    fn is_known(&self, name: &str) -> bool {
        matches!(name, "dev" | "release" | "test" | "bench") || self.tables.contains_key(name)
    }

    fn parent_of<'s>(&'s self, name: &str) -> Option<&'s str> {
        if let Some(inherits) = self.tables.get(name).and_then(|table| table.inherits.as_ref()) {
            return Some(inherits.as_str());
        }
        match name {
            "dev" | "release" => None,
            "test" => Some("dev"),
            "bench" => Some("release"),
            _ => None,
        }
    }

    fn root_builtin(&self, profile: &str) -> Option<BuiltinProfile> {
        if !self.is_known(profile) {
            return None;
        }
        let mut cur = profile;
        let max_steps = self.tables.len().saturating_add(4);
        for _ in 0..=max_steps {
            match cur {
                "dev" => return Some(BuiltinProfile::Dev),
                "release" => return Some(BuiltinProfile::Release),
                _ => match self.parent_of(cur) {
                    Some(next) => cur = next,
                    None => return None,
                },
            }
        }
        None
    }

    fn walk_chain<T>(&self, profile: &str, mut f: impl FnMut(&ProfileTable<'a>) -> Option<T>) -> Option<T> {
        let mut cur = profile;
        let max_steps = self.tables.len().saturating_add(4);
        for _ in 0..=max_steps {
            if let Some(table) = self.tables.get(cur) {
                if let Some(val) = f(table) {
                    return Some(val);
                }
            }
            match self.parent_of(cur) {
                Some(next) => cur = next,
                None => return None,
            }
        }
        None
    }
}

struct ProfileParser<'p, 'a> {
    id: ManifestId,
    path: &'p str,
    alloc: Alloc<'a>,
}

impl<'p, 'a> ProfileParser<'p, 'a> {
    fn span(&self, range: core::ops::Range<usize>) -> Span {
        Span::new(self.id, range.start, range.end)
    }

    fn manifest(&self) -> Text<'a> {
        String::from_str_in(self.path, self.alloc)
    }

    fn text(&self, s: &str) -> Text<'a> {
        String::from_str_in(s, self.alloc)
    }

    fn parse_profile_table(&self, entry: Item<'_, '_, '_>) -> Result<(ProfileTable<'a>, Option<Span>), ProfileError<'a>> {
        let name = entry.key();
        let table_span = self.span(entry.span());
        if entry.kind() != Kind::Table {
            return Err(ProfileError::Layout(LayoutError::Expected {
                at: table_span,
                key: "profile.<name>",
                kind: "a table",
            }));
        }
        let is_root = matches!(name, "dev" | "release");
        let is_builtin = is_root || matches!(name, "test" | "bench");

        let mut inherits_span = None;
        let inherits = match entry.get("inherits") {
            None => {
                if !is_builtin {
                    return Err(ProfileError::MissingInherits {
                        manifest: self.manifest(),
                        profile: self.text(name),
                        at: table_span,
                    });
                }
                None
            }
            Some(item) => {
                let at = self.span(item.span());
                if is_root {
                    return Err(ProfileError::InheritsInRoot {
                        manifest: self.manifest(),
                        profile: self.text(name),
                        at,
                    });
                }
                let Some(parent) = item.as_str() else {
                    return Err(ProfileError::Layout(LayoutError::Expected {
                        at,
                        key: "profile.<name>.inherits",
                        kind: "a string",
                    }));
                };
                inherits_span = Some(at);
                Some(self.text(parent))
            }
        };

        let opt_level = match entry.get("opt-level") {
            Some(item) => Some(self.parse_opt_level(item, name, None)?),
            None => None,
        };
        let debug = match entry.get("debug") {
            Some(item) => Some(self.parse_debug(item, name, None)?),
            None => None,
        };
        let lto = match entry.get("lto") {
            Some(item) => Some(self.parse_lto(item, name)?),
            None => None,
        };
        let overflow_checks = match entry.get("overflow-checks") {
            Some(item) => match item.as_bool() {
                Some(on) => Some(on),
                None => {
                    return Err(ProfileError::Layout(LayoutError::Expected {
                        at: self.span(item.span()),
                        key: "profile.<name>.overflow-checks",
                        kind: "a bool",
                    }));
                }
            },
            None => None,
        };
        let codegen_units = match entry.get("codegen-units") {
            Some(item) => Some(self.parse_codegen_units(item, name, None)?),
            None => None,
        };

        let mut wildcard_package = None;
        let mut packages: BTreeMap<Text<'a>, PackageProfile, Alloc<'a>> = BTreeMap::new_in(self.alloc);
        if let Some(pkg_table) = entry.get("package") {
            if pkg_table.kind() != Kind::Table {
                return Err(ProfileError::Layout(LayoutError::Expected {
                    at: self.span(pkg_table.span()),
                    key: "profile.<name>.package",
                    kind: "a table",
                }));
            }
            for pkg_entry in pkg_table.children() {
                let pkg_spec = pkg_entry.key();
                if pkg_spec.is_empty() {
                    return Err(ProfileError::EmptyPackageSpec {
                        manifest: self.manifest(),
                        profile: self.text(name),
                        at: self.span(pkg_entry.span()),
                    });
                }
                let parsed_pkg = self.parse_package_override(pkg_entry, name, pkg_spec)?;
                if pkg_spec == "*" {
                    wildcard_package = Some(parsed_pkg);
                } else {
                    packages.insert(self.text(pkg_spec), parsed_pkg);
                }
            }
        }

        Ok((
            ProfileTable {
                name: self.text(name),
                inherits,
                opt_level,
                debug,
                lto,
                overflow_checks,
                codegen_units,
                wildcard_package,
                packages,
                span: table_span,
            },
            inherits_span,
        ))
    }

    fn parse_package_override(
        &self,
        entry: Item<'_, '_, '_>,
        profile: &str,
        package: &str,
    ) -> Result<PackageProfile, ProfileError<'a>> {
        if entry.kind() != Kind::Table {
            return Err(ProfileError::Layout(LayoutError::Expected {
                at: self.span(entry.span()),
                key: "profile.<name>.package.<spec>",
                kind: "a table",
            }));
        }
        if let Some(item) = entry.get("lto") {
            return Err(ProfileError::ForbiddenInPackageOverride {
                manifest: self.manifest(),
                profile: self.text(profile),
                package: self.text(package),
                key: "lto",
                at: self.span(item.span()),
            });
        }
        if let Some(item) = entry.get("inherits") {
            return Err(ProfileError::ForbiddenInPackageOverride {
                manifest: self.manifest(),
                profile: self.text(profile),
                package: self.text(package),
                key: "inherits",
                at: self.span(item.span()),
            });
        }
        let opt_level = match entry.get("opt-level") {
            Some(item) => Some(self.parse_opt_level(item, profile, Some(package))?),
            None => None,
        };
        let debug = match entry.get("debug") {
            Some(item) => Some(self.parse_debug(item, profile, Some(package))?),
            None => None,
        };
        let overflow_checks = match entry.get("overflow-checks") {
            Some(item) => match item.as_bool() {
                Some(on) => Some(on),
                None => {
                    return Err(ProfileError::Layout(LayoutError::Expected {
                        at: self.span(item.span()),
                        key: "profile.<name>.package.<spec>.overflow-checks",
                        kind: "a bool",
                    }));
                }
            },
            None => None,
        };
        let codegen_units = match entry.get("codegen-units") {
            Some(item) => Some(self.parse_codegen_units(item, profile, Some(package))?),
            None => None,
        };
        Ok(PackageProfile { opt_level, debug, overflow_checks, codegen_units })
    }

    fn parse_opt_level(
        &self,
        item: Item<'_, '_, '_>,
        profile: &str,
        package: Option<&str>,
    ) -> Result<OptLevel, ProfileError<'a>> {
        let at = self.span(item.span());
        if let Some(n) = item.as_integer() {
            return OptLevel::from_int(n).ok_or_else(|| ProfileError::InvalidOptLevel {
                manifest: self.manifest(),
                profile: self.text(profile),
                package: package.map(|p| self.text(p)),
                written: blaze_own::format_in!(self.alloc, "{n}"),
                at,
            });
        }
        if let Some(s) = item.as_str() {
            return OptLevel::parse_str(s).ok_or_else(|| ProfileError::InvalidOptLevel {
                manifest: self.manifest(),
                profile: self.text(profile),
                package: package.map(|p| self.text(p)),
                written: blaze_own::format_in!(self.alloc, "\"{s}\""),
                at,
            });
        }
        Err(ProfileError::Layout(LayoutError::Expected {
            at,
            key: if package.is_some() {
                "profile.<name>.package.<spec>.opt-level"
            } else {
                "profile.<name>.opt-level"
            },
            kind: "an integer `0..=3` or a string (`\"0\"`, `\"1\"`, `\"2\"`, `\"3\"`, `\"s\"`, `\"z\"`)",
        }))
    }

    fn parse_debug(
        &self,
        item: Item<'_, '_, '_>,
        profile: &str,
        package: Option<&str>,
    ) -> Result<DebugInfo, ProfileError<'a>> {
        let at = self.span(item.span());
        if let Some(b) = item.as_bool() {
            return Ok(if b { DebugInfo::Full } else { DebugInfo::None });
        }
        if let Some(n) = item.as_integer() {
            return match n {
                0 => Ok(DebugInfo::None),
                1 => Ok(DebugInfo::Limited),
                2 => Ok(DebugInfo::Full),
                _ => Err(ProfileError::InvalidDebug {
                    manifest: self.manifest(),
                    profile: self.text(profile),
                    package: package.map(|p| self.text(p)),
                    written: blaze_own::format_in!(self.alloc, "{n}"),
                    at,
                }),
            };
        }
        if let Some(s) = item.as_str() {
            return match s {
                "none" => Ok(DebugInfo::None),
                "line-directives-only" => Ok(DebugInfo::LineDirectivesOnly),
                "line-tables-only" => Ok(DebugInfo::LineTablesOnly),
                "limited" => Ok(DebugInfo::Limited),
                "full" => Ok(DebugInfo::Full),
                _ => Err(ProfileError::InvalidDebug {
                    manifest: self.manifest(),
                    profile: self.text(profile),
                    package: package.map(|p| self.text(p)),
                    written: blaze_own::format_in!(self.alloc, "\"{s}\""),
                    at,
                }),
            };
        }
        Err(ProfileError::Layout(LayoutError::Expected {
            at,
            key: if package.is_some() {
                "profile.<name>.package.<spec>.debug"
            } else {
                "profile.<name>.debug"
            },
            kind: "a bool, integer `0..=2`, or debug-info string",
        }))
    }

    fn parse_lto(&self, item: Item<'_, '_, '_>, profile: &str) -> Result<Lto, ProfileError<'a>> {
        let at = self.span(item.span());
        if let Some(b) = item.as_bool() {
            return Ok(if b { Lto::Fat } else { Lto::ThinLocal });
        }
        if let Some(s) = item.as_str() {
            return match s {
                "off" => Ok(Lto::Off),
                "thin" => Ok(Lto::Thin),
                "fat" => Ok(Lto::Fat),
                _ => Err(ProfileError::InvalidLto {
                    manifest: self.manifest(),
                    profile: self.text(profile),
                    written: blaze_own::format_in!(self.alloc, "\"{s}\""),
                    at,
                }),
            };
        }
        Err(ProfileError::Layout(LayoutError::Expected {
            at,
            key: "profile.<name>.lto",
            kind: "a bool or `\"off\"`, `\"thin\"`, `\"fat\"`",
        }))
    }

    fn parse_codegen_units(
        &self,
        item: Item<'_, '_, '_>,
        profile: &str,
        package: Option<&str>,
    ) -> Result<NonZeroU32, ProfileError<'a>> {
        let at = self.span(item.span());
        let Some(n) = item.as_integer() else {
            return Err(ProfileError::Layout(LayoutError::Expected {
                at,
                key: if package.is_some() {
                    "profile.<name>.package.<spec>.codegen-units"
                } else {
                    "profile.<name>.codegen-units"
                },
                kind: "a positive integer (`>= 1`)",
            }));
        };
        let invalid = || ProfileError::InvalidCodegenUnits {
            manifest: self.manifest(),
            profile: self.text(profile),
            package: package.map(|p| self.text(p)),
            written: n,
            at,
        };
        let u = match u32::try_from(n) {
            Ok(u) => u,
            Err(_) => return Err(invalid()),
        };
        NonZeroU32::new(u).ok_or_else(invalid)
    }
}

/// Whether integer overflow is checked in `profile`, by the workspace root's manifest `text`
/// (whose path, for an error, is `path`; its id `id`): the table's `overflow-checks` when it
/// is there, else the profile's built-in value. A value that is not a bool, or a `profile` or
/// `profile.<name>` that is not a table, is refused naming its line.
pub fn overflow_checks<'a>(text: &str, id: ManifestId, path: &str, profile: BuiltinProfile, alloc: Alloc<'a>) -> Result<bool, LayoutError<'a>> {
    Document::with_parsed(text, Limits::CARGO, alloc, |doc| {
        let at = |span: core::ops::Range<usize>| Span::new(id, span.start, span.end);
        let Some(profiles) = doc.root().get("profile") else {
            return Ok(profile.default_overflow_checks());
        };
        if profiles.kind() != Kind::Table {
            return Err(LayoutError::Expected { at: at(profiles.span()), key: "profile", kind: "a table" });
        }
        let Some(table) = profiles.get(profile.name()) else {
            return Ok(profile.default_overflow_checks());
        };
        if table.kind() != Kind::Table {
            return Err(LayoutError::Expected { at: at(table.span()), key: "profile.<name>", kind: "a table" });
        }
        match table.get("overflow-checks") {
            None => Ok(profile.default_overflow_checks()),
            Some(item) => match item.as_bool() {
                Some(on) => Ok(on),
                None => Err(LayoutError::Expected { at: at(item.span()), key: "profile.<name>.overflow-checks", kind: "a bool" }),
            },
        }
    })
    .map_err(|error| LayoutError::Toml { manifest: String::from_str_in(path, alloc), error })?
}
