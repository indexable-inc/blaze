//! Exact semantic unused-dependency detection for `blaze check`, `blaze build`, `blaze run`,
//! `blaze test`, and `blaze ci`.
//!
//! Driven by Blaze's exact semantic resolution graph (`CrateList` + `CrateScope` + `Heads` +
//! `Bodies` + `ItemsRecord::langs` + `native_links`) rather than syntactic/regex text heuristics:
//!
//! - **Deny by default:** an unused dependency is reported as `error[unused-dependency]`
//!   ([`UNUSED_DEPENDENCY`], `Kind::Error`) and fails the build unless explicitly downgraded or
//!   allowed via `[lints]` / `[workspace.lints]` in `Cargo.toml` or crate-root
//!   `#![allow|expect|warn(unused_dependencies | unused_crate_dependencies | blaze::unused_dependency)]`.
//! - **Zero false positives:**
//!   - Resolves exact extern crate names and target `CrateItemKey`s directly from `CrateList::deps_named`
//!     so `[lib] name` aliases (e.g. `blaze-std` -> `bstd`), `package = "..."` renames, proc-macro
//!     crates, dev-deps, and build-deps are matched with 100% accuracy.
//!   - Aggregates semantic crate-prefix references (`BSD1` per-task CAS records) across:
//!     1. `CrateScope` (resolved `extern crate` incl. `as _`, `#[macro_use]`, `use` incl. `as _` and
//!        globs, declarative & proc-macro invocations, and macro-expanded `extern crate` items),
//!     2. `Heads` (`Kind::Signature` — qualified paths, trait bounds, impl headers, const evals),
//!     3. `Bodies` (`Kind::BodyCheck` — qualified paths, body macros, trait/blanket/inherent method
//!        impl resolutions; speculative `TableRead::Impls` probes excluded).
//!   - Automatically exempts optional deps, feature-referenced deps (`dep:foo`, `foo/bar`, `foo?/bar`,
//!     `foo`), target-specific `[target.'cfg(..)'.dependencies]`, artifact deps, toolchain lines
//!     (`TOOLCHAIN_NAMED`), `links = "..."` / `*-sys` crates, and runtime/link-only providers
//!     (`#[panic_handler]`, `#[global_allocator]`, `#[alloc_error_handler]`, `#[lang = ...]`,
//!     `#[link(...)]`, `.init_array` constructors, and `#[no_mangle]`/`#[export_name]` exports).
//!   - Skips any member with incomplete resolution, failed scripts/macros, refused/skipped targets,
//!     syntax errors, or missing `BSD1` semantic records.
//! - **Zero false negatives:**
//!   - Comments, doc comments, string literals, `#[cfg(false)]` dead code, and local modules/types
//!     shadowing a dependency name produce zero semantic references to the dependency crate's
//!     `CrateItemKey` prefix and are caught and denied by default.

use blaze_drive::{Key, Kind, Name};
use blaze_engine::LastAnswer;
use blaze_ids::ContentId;
use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};
use blaze_manifest::layout;
#[cfg(test)]
use blaze_own::Vec;
// Layout and decoded members borrow different frames. Their nested vectors
// must be covariant so collect can borrow either table for the same walk.
use blaze_build_script::guarded::GuardedVec;
use bstd::Cx;
use bstd::fs::{Dir, ReadWrite};
use bstd::mem::{Bytes, Frame};
use bstd::path::Path;

use crate::CliError;
use crate::engine_lines::Lines;
use crate::engine_names::NamesStage;
use crate::engine_tasks::Outlined;

/// Finding rule number in `blaze_report::frame::words::WORDINGS` (`Area::Cli`, `Kind::Error`).
pub(crate) const UNUSED_DEPENDENCY: u16 = 48;

/// Finding rule number when explicitly downgraded to a warning via `#![warn(...)]` or `[lints]`
/// (`Area::Cli`, `Kind::Warning`).
pub(crate) const UNUSED_DEPENDENCY_WARN: u16 = 51;

/// Whether `rule` is either the deny-by-default or warn-downgraded unused-dependency finding.
pub(crate) const fn is_unused_dep_rule(rule: u16) -> bool {
    rule == UNUSED_DEPENDENCY || rule == UNUSED_DEPENDENCY_WARN
}

/// Scratch frame reserve for reading crate root files when checking `#![allow(...)]` attributes.
const ROOT_ATTR_FRAME: usize = 8 << 20;

/// BLAKE3 domain for content-addressed `BSD1` semantic dependency-prefix records (v2: keyed by
/// the encoded `BSD1` bytes themselves, Rule 21 + Rule 25, so two different prefix sets can
/// never collide under one key and identical sets deduplicate globally across the store).
const SEMANTIC_DEPS_DOMAIN: &str = "blaze-cli semantic dep prefixes 2";
const SEMANTIC_DEPS_MAGIC: &[u8; 4] = b"BSD1";

/// BLAKE3 domain for the synthetic `BDR4` `Part::name` carrying a `CrateScope` or `Signature`
/// task's content-addressed `BSD1` CAS key.
const SEMANTIC_DEPS_PART_DOMAIN: &str = "blaze-cli semantic deps part 1";

/// BLAKE3 domain for workspace `MemberDeps` summary records (`BMD1`), keyed by `Name::units()`'s
/// full input task key (`row.key` = `tools.key(Name::units(), &units_source)`, Rule 21) so every
/// manifest edit, byte span shift, and `[lints]` change produces a distinct key.
const MEMBER_DEPS_DOMAIN: &str = "blaze-cli member deps 2";
const MEMBER_DEPS_MAGIC: &[u8; 4] = b"BMD1";

/// Effective lint level for `unused-dependency` on a workspace member.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum UnusedDepLevel {
    Allow,
    Warn,
    Deny,
    Forbid,
}

impl UnusedDepLevel {
    /// Applies `next` over `self`, preserving `Forbid` (Rust E0453: `forbid` cannot be lowered).
    pub(crate) const fn override_with(self, next: UnusedDepLevel) -> UnusedDepLevel {
        match self {
            UnusedDepLevel::Forbid => UnusedDepLevel::Forbid,
            UnusedDepLevel::Allow | UnusedDepLevel::Warn | UnusedDepLevel::Deny => next,
        }
    }

    fn from_toml_level(s: &str) -> Option<UnusedDepLevel> {
        match s {
            "allow" | "expect" => Some(UnusedDepLevel::Allow),
            "warn" => Some(UnusedDepLevel::Warn),
            "deny" => Some(UnusedDepLevel::Deny),
            "forbid" => Some(UnusedDepLevel::Forbid),
            _ => None,
        }
    }
}

/// Computes the content-addressed CAS record key for an encoded `BSD1` semantic dependency-prefix
/// payload (Rule 21 + Rule 25: keyed by its own bytes, so two
/// different prefix sets can never collide under one key across target/bin switches or edits).
pub(crate) fn semantic_deps_key(bytes: &[u8]) -> Key {
    let mut h = blaze_ids::Hasher::new(SEMANTIC_DEPS_DOMAIN);
    h.update(&(bstd::int::Cast::<usize, u64>::widen(bytes.len())).to_le_bytes());
    h.update(bytes);
    Key(h.finish())
}

/// Deterministic `BDR4` `Part::name` carrying a `CrateScope` or `Signature` task's
/// content-addressed `BSD1` CAS key (`Locate::Source(bsd1_key.0)`).
pub(crate) fn semantic_deps_part_name(task_name: Name) -> Name {
    let mut h = blaze_ids::Hasher::new(SEMANTIC_DEPS_PART_DOMAIN);
    h.update(&[task_name.kind.wire_byte()]);
    h.update(&task_name.subject.0);
    Name::new(task_name.kind, h.finish())
}

/// Extracts the content-addressed `BSD1` CAS key from a `CrateScope` or `Signature` drive
/// record's listed `WholeView::parts()`.
pub(crate) fn semantic_deps_key_from_parts(
    task_name: Name,
    whole: &blaze_drive::record::WholeView<'_>,
) -> Option<Key> {
    let wanted = semantic_deps_part_name(task_name);
    for part in whole.parts() {
        if part.name == wanted {
            if let blaze_drive::Locate::Source(id) = part.locate {
                return Some(Key(id));
            }
        }
    }
    None
}

/// Encodes a sorted, deduplicated list of 8-byte foreign crate prefixes into a `BSD1` CAS record:
/// `"BSD1" | count u32 LE | count x [u8; 8]`.
pub(crate) fn encode_semantic_deps<A: core::alloc::Allocator>(
    prefixes: &[[u8; 8]],
    alloc: A,
) -> std::vec::Vec<u8, A> {
    let count = u32::try_from(prefixes.len()).unwrap_or(u32::MAX);
    let usable = usize::try_from(count).unwrap_or(0);
    let mut out = std::vec::Vec::with_capacity_in(8 + usable.saturating_mul(8), alloc);
    out.extend_from_slice(SEMANTIC_DEPS_MAGIC);
    out.extend_from_slice(&count.to_le_bytes());
    for prefix in prefixes.iter().take(usable) {
        out.extend_from_slice(prefix);
    }
    out
}

/// Decodes a `BSD1` record in place and marks matching sorted, unique `targets` in `used`.
/// Returns `true` iff `bytes` is a valid whole `BSD1` record.
pub(crate) fn match_semantic_deps(bytes: &[u8], targets: &[[u8; 8]], used: &mut [bool]) -> bool {
    if bytes.get(..4) != Some(SEMANTIC_DEPS_MAGIC.as_slice()) {
        return false;
    }
    let Some(count_bytes) = bytes.get(4..8).and_then(|s| <[u8; 4]>::try_from(s).ok()) else {
        return false;
    };
    let Ok(count) = usize::try_from(u32::from_le_bytes(count_bytes)) else {
        return false;
    };
    let Some(expected_len) = count.checked_mul(8).and_then(|n| n.checked_add(8)) else {
        return false;
    };
    if bytes.len() != expected_len {
        return false;
    }
    // The code and build target lists are sorted and deduplicated once per member.
    if used.len() != targets.len() {
        return false;
    }
    for bytes in bytes[8..].chunks_exact(8) {
        let mut prefix = [0u8; 8];
        prefix.copy_from_slice(bytes);
        if let Ok(slot) = targets.binary_search(&prefix) {
            used[slot] = true;
        }
    }
    true
}

/// Whether all entries in `used` are already `true`.
fn all_used(used: &[bool]) -> bool {
    used.iter().all(|&u| u)
}

/// Computes the CAS record key for the workspace `MemberDeps` snapshot (`BMD1`), keyed by
/// `Name::units()`'s full input task key (`row.key`, covering every manifest file, byte span,
/// `[lints]` table, and directory listing; Rule 21).
pub(crate) fn member_deps_key(units_key: Key) -> Key {
    let mut h = blaze_ids::Hasher::new(MEMBER_DEPS_DOMAIN);
    h.update(MEMBER_DEPS_MAGIC);
    h.update(&units_key.0.0);
    Key(h.finish())
}

fn push_u32(out: &mut GuardedVec<'_, u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn push_str(out: &mut GuardedVec<'_, u8>, s: &str) {
    let len = u32::try_from(s.len()).unwrap_or(u32::MAX);
    push_u32(out, len);
    out.extend_from_slice(&s.as_bytes()[..usize::try_from(len).unwrap_or(0)]);
}

fn push_opt_str(out: &mut GuardedVec<'_, u8>, s: Option<&str>) {
    match s {
        Some(v) => {
            out.push(1);
            push_str(out, v);
        }
        None => out.push(0),
    }
}

fn read_u8<'a>(bytes: &mut &'a [u8]) -> Option<u8> {
    let (&b, rest) = bytes.split_first()?;
    *bytes = rest;
    Some(b)
}

fn read_u32<'a>(bytes: &mut &'a [u8]) -> Option<u32> {
    let head = bytes.get(..4)?.try_into().ok()?;
    *bytes = bytes.get(4..)?;
    Some(u32::from_le_bytes(head))
}

fn read_str<'a, 'f>(bytes: &mut &'a [u8], frame: &'f Frame) -> Option<&'f str> {
    let len = usize::try_from(read_u32(bytes)?).ok()?;
    let head = bytes.get(..len)?;
    *bytes = bytes.get(len..)?;
    let s = core::str::from_utf8(head).ok()?;
    Some(frame.alloc_str(s))
}

fn read_opt_str<'a, 'f>(bytes: &mut &'a [u8], frame: &'f Frame) -> Option<Option<&'f str>> {
    match read_u8(bytes)? {
        0 => Some(None),
        1 => Some(Some(read_str(bytes, frame)?)),
        _ => None,
    }
}

/// Encodes `members` into a deterministic `BMD1` CAS record.
fn encode_member_deps<'f>(
    members: &[MemberDeps<'_>],
    frame: &'f Frame,
) -> GuardedVec<'f, u8> {
    let mut out = GuardedVec::new_in(frame.arena().alloc());
    out.extend_from_slice(MEMBER_DEPS_MAGIC);
    push_u32(&mut out, u32::try_from(members.len()).unwrap_or(u32::MAX));
    for m in members.iter() {
        push_str(&mut out, m.manifest_path);
        out.extend_from_slice(&m.manifest_name.subject.0);
        push_str(&mut out, m.dir);
        push_str(&mut out, m.package);
        push_opt_str(&mut out, m.lib_root);
        push_u32(&mut out, u32::try_from(m.bin_roots.len()).unwrap_or(u32::MAX));
        for &bin in m.bin_roots.iter() {
            push_str(&mut out, bin);
        }
        out.push(u8::from(m.has_build_script));
        push_opt_str(&mut out, m.build_script_path);
        out.push(u8::from(m.has_refused_targets));
        push_u32(&mut out, u32::try_from(m.dev_roots.len()).unwrap_or(u32::MAX));
        for &dr in m.dev_roots.iter() {
            push_str(&mut out, dr);
        }
        out.push(match m.manifest_lint_level {
            None => 0,
            Some(UnusedDepLevel::Allow) => 1,
            Some(UnusedDepLevel::Warn) => 2,
            Some(UnusedDepLevel::Deny) => 3,
            Some(UnusedDepLevel::Forbid) => 4,
        });
        push_u32(&mut out, u32::try_from(m.deps.len()).unwrap_or(u32::MAX));
        for d in m.deps.iter() {
            push_str(&mut out, d.key);
            push_str(&mut out, d.package);
            out.push(u8::from(d.renamed));
            push_str(&mut out, d.key_ident);
            out.push(table_tag(d.kind));
            push_u32(&mut out, d.span.0);
            push_u32(&mut out, d.span.1);
        }
    }
    out
}

/// Decodes a `BMD1` CAS record into `frame`, rejecting malformed or trailing bytes.
pub(crate) fn decode_member_deps<'f>(
    mut bytes: &[u8],
    frame: &'f Frame,
) -> Option<GuardedVec<'f, MemberDeps<'f>>> {
    let magic = bytes.get(..4)?;
    if magic != MEMBER_DEPS_MAGIC {
        return None;
    }
    bytes = bytes.get(4..)?;
    let count = usize::try_from(read_u32(&mut bytes)?).ok()?;
    // Even empty strings have a four-byte length. Bound each reservation by
    // the minimum encoded row width before trusting a persisted count.
    if count > bytes.len() / 61 {
        return None;
    }
    let mut out = GuardedVec::with_capacity_in(count, frame.arena().alloc());
    for _ in 0..count {
        let manifest_path = read_str(&mut bytes, frame)?;
        let subj = bytes.get(..32)?.try_into().ok()?;
        bytes = bytes.get(32..)?;
        let manifest_name = Name::new(Kind::Units, ContentId(subj));
        let dir = read_str(&mut bytes, frame)?;
        let package = read_str(&mut bytes, frame)?;
        let lib_root = read_opt_str(&mut bytes, frame)?;
        let bin_len = usize::try_from(read_u32(&mut bytes)?).ok()?;
        if bin_len > bytes.len() / 4 {
            return None;
        }
        let mut bin_roots = GuardedVec::with_capacity_in(bin_len, frame.arena().alloc());
        for _ in 0..bin_len {
            bin_roots.push(read_str(&mut bytes, frame)?);
        }
        let has_build_script = match read_u8(&mut bytes)? {
            0 => false,
            1 => true,
            _ => return None,
        };
        let build_script_path = read_opt_str(&mut bytes, frame)?;
        let has_refused_targets = match read_u8(&mut bytes)? {
            0 => false,
            1 => true,
            _ => return None,
        };
        let dev_len = usize::try_from(read_u32(&mut bytes)?).ok()?;
        if dev_len > bytes.len() / 4 {
            return None;
        }
        let mut dev_roots = GuardedVec::with_capacity_in(dev_len, frame.arena().alloc());
        for _ in 0..dev_len {
            dev_roots.push(read_str(&mut bytes, frame)?);
        }
        let manifest_lint_level = match read_u8(&mut bytes)? {
            0 => None,
            1 => Some(UnusedDepLevel::Allow),
            2 => Some(UnusedDepLevel::Warn),
            3 => Some(UnusedDepLevel::Deny),
            4 => Some(UnusedDepLevel::Forbid),
            _ => return None,
        };
        let dep_len = usize::try_from(read_u32(&mut bytes)?).ok()?;
        if dep_len > bytes.len() / 22 {
            return None;
        }
        let mut deps = GuardedVec::with_capacity_in(dep_len, frame.arena().alloc());
        for _ in 0..dep_len {
            let key = read_str(&mut bytes, frame)?;
            let package = read_str(&mut bytes, frame)?;
            let renamed = match read_u8(&mut bytes)? {
                0 => false,
                1 => true,
                _ => return None,
            };
            let key_ident = read_str(&mut bytes, frame)?;
            let kind = match read_u8(&mut bytes)? {
                0 => layout::DepKind::Normal,
                1 => layout::DepKind::Dev,
                2 => layout::DepKind::Build,
                _ => return None,
            };
            let start = read_u32(&mut bytes)?;
            let end = read_u32(&mut bytes)?;
            deps.push(DeclaredDep { key, package, renamed, key_ident, kind, span: (start, end) });
        }
        out.push(MemberDeps {
            manifest_path,
            manifest_name,
            dir,
            package,
            lib_root,
            bin_roots,
            has_build_script,
            build_script_path,
            has_refused_targets,
            dev_roots,
            manifest_lint_level,
            deps,
        });
    }
    if !bytes.is_empty() {
        return None;
    }
    Some(out)
}

/// One candidate dependency declared in a workspace member's `Cargo.toml`.
pub(crate) struct DeclaredDep<'f> {
    /// The TOML key as written (e.g. `"blaze-std"` or `"my_alias"`).
    pub(crate) key: &'f str,
    /// The target package's own name (`package = "..."`, else `key`).
    pub(crate) package: &'f str,
    /// Whether this dependency was renamed via `package = "..."` (`key != package`).
    pub(crate) renamed: bool,
    /// Normalized Rust crate identifier of `key` (`-` -> `_`), used to match renamed deps.
    pub(crate) key_ident: &'f str,
    /// Dependency table kind (`Normal`, `Dev`, `Build`).
    pub(crate) kind: layout::DepKind,
    /// Exact byte span of the dependency entry in `Cargo.toml`.
    pub(crate) span: (u32, u32),
}

/// Stable BMD1 table identity, also used to index dependency edges.
fn table_tag(kind: layout::DepKind) -> u8 {
    match kind {
        layout::DepKind::Normal => 0,
        layout::DepKind::Dev => 1,
        layout::DepKind::Build => 2,
    }
}

impl DeclaredDep<'_> {
    pub(crate) fn section(&self) -> &'static str {
        match self.kind {
            layout::DepKind::Normal => "[dependencies]",
            layout::DepKind::Dev => "[dev-dependencies]",
            layout::DepKind::Build => "[build-dependencies]",
        }
    }
}

/// Summary of one workspace member's declared candidate dependencies, extracted once during
/// `units::lay`.
pub(crate) struct MemberDeps<'f> {
    pub(crate) manifest_path: &'f str,
    pub(crate) manifest_name: Name,
    pub(crate) dir: &'f str,
    pub(crate) package: &'f str,
    pub(crate) lib_root: Option<&'f str>,
    pub(crate) bin_roots: GuardedVec<'f, &'f str>,
    pub(crate) has_build_script: bool,
    pub(crate) build_script_path: Option<&'f str>,
    pub(crate) has_refused_targets: bool,
    pub(crate) dev_roots: GuardedVec<'f, &'f str>,
    /// Lint level configured via `[lints]` (and `[workspace.lints]` when `lints.workspace = true`).
    pub(crate) manifest_lint_level: Option<UnusedDepLevel>,
    pub(crate) deps: GuardedVec<'f, DeclaredDep<'f>>,
}

/// Normalize a Cargo dependency key to its Rust crate identifier (`-` -> `_`) in `frame`.
pub(crate) fn crate_ident_in<'f>(key: &str, frame: &'f Frame) -> &'f str {
    if !key.as_bytes().contains(&b'-') {
        return frame.alloc_str(key);
    }
    let mut out = blaze_own::String::with_capacity_in(key.len(), frame);
    for ch in key.chars() {
        out.push(if ch == '-' { '_' } else { ch });
    }
    frame.alloc_str(out.as_str())
}

/// Whether `name` (in `[lints.rust]`, `[lints.blaze]`, or `#![allow(...)]`) names Blaze's
/// unused-dependency lint.
fn is_unused_dep_lint_name(tool: Option<&str>, name: &str) -> bool {
    match tool {
        None => matches!(
            name,
            "unused_crate_dependencies"
                | "unused_dependencies"
                | "unused-dependencies"
                | "unused_dependency"
                | "unused-dependency"
        ),
        Some("blaze") => matches!(
            name,
            "unused_dependency"
                | "unused-dependency"
                | "unused_dependencies"
                | "unused-dependencies"
                | "unused_crate_dependencies"
        ),
        Some(_) => false,
    }
}

/// Reads an unused-dependency lint override from a TOML `[lints]` or `[workspace.lints]` table.
fn read_lints_table(lints: blaze_toml::Item<'_, '_, '_>) -> Option<UnusedDepLevel> {
    let mut level: Option<UnusedDepLevel> = None;
    let mut apply = |next: UnusedDepLevel| {
        level = Some(match level {
            Some(prev) => prev.override_with(next),
            None => next,
        });
    };
    let read_entry = |entry: blaze_toml::Item<'_, '_, '_>| -> Option<UnusedDepLevel> {
        if let Some(s) = entry.as_str() {
            return UnusedDepLevel::from_toml_level(s);
        }
        entry.get("level").and_then(|v| v.as_str()).and_then(UnusedDepLevel::from_toml_level)
    };
    for (tool, table_name) in [(None, "rust"), (Some("blaze"), "blaze")] {
        let Some(table) = lints.get(table_name) else {
            continue;
        };
        for key_name in [
            "unused_crate_dependencies",
            "unused_dependencies",
            "unused-dependencies",
            "unused_dependency",
            "unused-dependency",
        ] {
            if !is_unused_dep_lint_name(tool, key_name) {
                continue;
            }
            if let Some(parsed) = table.get(key_name).and_then(read_entry) {
                apply(parsed);
            }
        }
    }
    level
}

/// Parses `[lints]` from a member's `Cargo.toml` (inheriting `[workspace.lints]` when
/// `lints.workspace = true`).
pub(crate) fn parse_manifest_lint_level(
    manifest_text: &str,
    root_manifest_text: &str,
) -> Option<UnusedDepLevel> {
    let mut inherit_workspace = false;
    let member_level = blaze_toml::Document::with_parsed(
        manifest_text,
        blaze_toml::Limits::CARGO,
        std::alloc::Global,
        |doc| {
            let lints = doc.root().get("lints")?;
            if lints.get("workspace").and_then(|v| v.as_bool()) == Some(true) {
                inherit_workspace = true;
            }
            read_lints_table(lints)
        },
    )
    .ok()
    .flatten();

    let workspace_level = if inherit_workspace && !root_manifest_text.is_empty() {
        blaze_toml::Document::with_parsed(
            root_manifest_text,
            blaze_toml::Limits::CARGO,
            std::alloc::Global,
            |doc| {
                let ws_lints = doc.root().get("workspace")?.get("lints")?;
                read_lints_table(ws_lints)
            },
        )
        .ok()
        .flatten()
    } else {
        None
    };

    match (workspace_level, member_level) {
        (Some(ws), Some(m)) => Some(ws.override_with(m)),
        (Some(ws), None) => Some(ws),
        (None, Some(m)) => Some(m),
        (None, None) => None,
    }
}

/// Parses leading crate-root inner lint attributes (`#![allow(...)]`, `#![expect(...)]`,
/// `#![warn(...)]`, `#![deny(...)]`, `#![forbid(...)]`) for unused-dependency lints.
pub(crate) fn parse_crate_root_lint_level(text: &str) -> Option<UnusedDepLevel> {
    struct Sig<'t> {
        text: &'t str,
        pos: usize,
        tokens: blaze_lex::Tokens<'t>,
    }
    impl<'t> Iterator for Sig<'t> {
        type Item = (TokenKind, &'t str);
        fn next(&mut self) -> Option<Self::Item> {
            loop {
                let token = self.tokens.next()?;
                let start = self.pos;
                self.pos = start.saturating_add(bstd::int::idx(token.len));
                match token.kind {
                    TokenKind::Whitespace
                    | TokenKind::LineComment { .. }
                    | TokenKind::BlockComment { .. } => continue,
                    TokenKind::Eof => return None,
                    kind => return Some((kind, self.text.get(start..self.pos).unwrap_or(""))),
                }
            }
        }
    }

    let depth_of = |kind: TokenKind, depth: usize| -> usize {
        if matches!(kind, TokenKind::OpenBracket | TokenKind::OpenParen | TokenKind::OpenBrace) {
            depth.saturating_add(1)
        } else if matches!(kind, TokenKind::CloseBracket | TokenKind::CloseParen | TokenKind::CloseBrace) {
            depth.saturating_sub(1)
        } else {
            depth
        }
    };

    let mut sig =
        Sig { text, pos: 0, tokens: tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) }
            .peekable();
    let mut level: Option<UnusedDepLevel> = None;

    loop {
        if !matches!(sig.next(), Some((TokenKind::Pound, _)))
            || !matches!(sig.next(), Some((TokenKind::Bang, _)))
            || !matches!(sig.next(), Some((TokenKind::OpenBracket, _)))
        {
            return level;
        }
        let mut depth = 1usize;
        let head = match sig.next() {
            Some((TokenKind::Ident, word)) => word,
            Some((kind, _)) => {
                depth = depth_of(kind, depth);
                while depth > 0 {
                    let Some((k, _)) = sig.next() else { break };
                    depth = depth_of(k, depth);
                }
                continue;
            }
            None => return level,
        };
        let attr_level = match head {
            "allow" | "expect" => Some(UnusedDepLevel::Allow),
            "warn" => Some(UnusedDepLevel::Warn),
            "deny" => Some(UnusedDepLevel::Deny),
            "forbid" => Some(UnusedDepLevel::Forbid),
            _ => None,
        };
        if let Some(next_level) = attr_level.filter(|_| matches!(sig.peek(), Some(&(TokenKind::OpenParen, _)))) {
            sig.next();
            depth = depth.saturating_add(1);
            let mut paren_depth = 1usize;
            while paren_depth > 0 {
                let Some((kind, word)) = sig.next() else {
                    return level;
                };
                depth = depth_of(kind, depth);
                paren_depth = depth_of(kind, paren_depth);
                if paren_depth == 0 {
                    break;
                }
                if paren_depth == 1 && kind == TokenKind::Ident {
                    let mut matched = false;
                    if matches!(sig.peek(), Some(&(TokenKind::Colon, _))) {
                        sig.next();
                        if matches!(sig.peek(), Some(&(TokenKind::Colon, _))) {
                            sig.next();
                            if let Some((TokenKind::Ident, second)) = sig.next() {
                                matched = is_unused_dep_lint_name(Some(word), second);
                            }
                        }
                    } else if !matches!(sig.peek(), Some(&(TokenKind::Eq, _))) {
                        matched = is_unused_dep_lint_name(None, word);
                    }
                    if matched {
                        level = Some(match level {
                            Some(prev) => prev.override_with(next_level),
                            None => next_level,
                        });
                    }
                }
            }
        }
        while depth > 0 {
            let Some((kind, _)) = sig.next() else {
                return level;
            };
            depth = depth_of(kind, depth);
        }
    }
}

/// Whether `key` is referenced by any entry of `[features]` in `member`.
fn is_feature_referenced(member: &layout::Member<'_>, key: &str) -> bool {
    for feat in member.features.iter() {
        for item in feat.enables.iter() {
            let s = item.as_str();
            if s == key {
                return true;
            }
            if s.strip_prefix("dep:") == Some(key)
                || s.strip_prefix(key).map_or(false, |rest| rest.starts_with('/') || rest.starts_with("?/"))
            {
                return true;
            }
        }
    }
    false
}

/// Whether `dep` looks like a link-only native sys crate from manifest metadata (`links = ...` or
/// `*-sys` / `*_sys`). Semantic lang/link checks in [`dep_is_link_or_runtime_provider`] cover
/// `#[panic_handler]`, `#[global_allocator]`, `#[link]`, `.init_array`, and C exports too.
fn is_link_only_manifest(dep: &layout::Dependency<'_>, members: &[layout::Member<'_>]) -> bool {
    if let layout::Source::Member(idx) = dep.source {
        if members.get(idx).map_or(false, |m| m.links.is_some()) {
            return true;
        }
    }
    let pkg = dep.package.as_str();
    pkg.ends_with("-sys") || pkg.ends_with("_sys")
}

/// Extract candidate declared dependencies for every workspace member from `units`.
pub(crate) fn extract_from_layout<'f>(
    units: &layout::Units<'_>,
    paths: &crate::sweep::CapTexts<'_>,
    texts: &crate::sweep::CapTexts<'_>,
    root_manifest_text: &str,
    frame: &'f Frame,
) -> Result<GuardedVec<'f, MemberDeps<'f>>, CliError> {
    let mut out = GuardedVec::with_capacity_in(units.members.len(), frame.arena().alloc());
    for member in units.members.iter() {
        let id = bstd::int::idx(member.manifest.0);
        let invalid = || CliError::Text { what: "invalid manifest index while checking unused dependencies" };
        let manifest_path = frame.alloc_str(paths.get(id).ok_or_else(invalid)?);
        let manifest_text = texts.get(id).ok_or_else(invalid)?;
        let manifest_name = Name::manifest(manifest_path.as_bytes());
        let dir = frame.alloc_str(member.dir.as_str());
        let package = frame.alloc_str(member.name.as_str());
        let lib_root: Option<&'f str> =
            member.lib.as_ref().map(|t| &*frame.alloc_str(t.root.as_str()));
        let mut bin_roots: GuardedVec<'f, &'f str> =
            GuardedVec::with_capacity_in(member.bins.len(), frame.arena().alloc());
        for bin in member.bins.iter() {
            bin_roots.push(&*frame.alloc_str(bin.root.as_str()));
        }
        let build_script_path: Option<&'f str> =
            member.build.as_ref().map(|t| &*frame.alloc_str(t.root.as_str()));
        let mut dev_roots: GuardedVec<'f, &'f str> =
            GuardedVec::with_capacity_in(member.extras.len(), frame.arena().alloc());
        for extra in member.extras.iter() {
            dev_roots.push(&*frame.alloc_str(extra.root.as_str()));
        }
        let manifest_lint_level = parse_manifest_lint_level(manifest_text, root_manifest_text);
        let mut deps = GuardedVec::new_in(frame.arena().alloc());
        let blaze_ed = member.edition.blaze.is_some();
        for dep in member.dependencies.iter() {
            // Skip toolchain lines (`bstd` / `blaze-std` in blaze editions): `TOOLCHAIN_NAMED` owns those.
            if !matches!(dep.source, layout::Source::Member(_))
                && crate::graph::toolchain_line(blaze_ed, dep.name.as_str(), dep.package.as_str())
            {
                continue;
            }
            // Soundness: skip optional deps, target-specific deps, artifact deps, feature-referenced
            // deps, and manifest-level link-only deps.
            if dep.optional
                || dep.target.is_some()
                || dep.artifact.is_some()
                || is_feature_referenced(member, dep.name.as_str())
                || is_link_only_manifest(dep, &units.members)
            {
                continue;
            }
            let key = frame.alloc_str(dep.name.as_str());
            let package_name = frame.alloc_str(dep.package.as_str());
            let renamed = dep.name.as_str() != dep.package.as_str();
            let key_ident = crate_ident_in(key, frame);
            deps.push(DeclaredDep {
                key,
                package: package_name,
                renamed,
                key_ident,
                kind: dep.kind,
                span: (dep.span.start, dep.span.end),
            });
        }
        out.push(MemberDeps {
            manifest_path,
            manifest_name,
            dir,
            package,
            lib_root,
            bin_roots,
            has_build_script: member.build.is_some(),
            build_script_path,
            has_refused_targets: !member.refused_targets.is_empty(),
            dev_roots,
            manifest_lint_level,
            deps,
        });
    }
    Ok(out)
}

/// Search parent directories deepest first. Ties keep the first manifest in layout order.
fn owner_member(path: &str, dirs: &[(&str, usize)]) -> Option<usize> {
    let mut rest = path;
    loop {
        let dir = rest.rsplit_once('/').map_or("", |(dir, _)| dir);
        let i = dirs.partition_point(|&(candidate, _)| candidate < dir);
        if let Some(&(candidate, idx)) = dirs.get(i) {
            if candidate == dir {
                return Some(idx);
            }
        }
        if dir.is_empty() {
            return None;
        }
        rest = dir;
    }
}

/// Inspects a dependency crate's stored `CrateScope` record to determine whether it is a link-only
/// or runtime-provider crate (`#[panic_handler]`, `#[global_allocator]`, `#[alloc_error_handler]`,
/// `#[lang = ...]`, `#[link(...)]`, `.init_array` constructors, or `#[no_mangle]`/`#[export_name]`
/// C symbol exports).
fn dep_is_link_or_runtime_provider(
    cx: &Cx,
    store: &mut dyn crate::store::Store<'_>,
    names: &NamesStage<'_>,
    records: &crate::engine_check::RecordKeys<'_>,
    dep_row: usize,
    frame: &Frame,
) -> Result<bool, CliError> {
    let Some(world) = names.names.as_ref() else {
        return Ok(true);
    };
    let list = world.list();
    let scope_name = blaze_drive::key::crate_scope_name(&list.key(dep_row));
    // Consult the same overlay as the member itself. Missing or unreadable
    // facts cannot prove absence of runtime hooks.
    let Some(record_key) = records.get(scope_name)? else {
        // If the dependency's own `CrateScope` did not succeed (e.g. failed proc-macro),
        // never falsely claim it is unused.
        return Ok(true);
    };
    let Some(held_scope) = store.get(cx, record_key)? else {
        return Ok(true);
    };
    let Ok(blaze_drive::record::Stored::Whole(view)) = blaze_drive::record::open(held_scope.bytes)
    else {
        return Ok(true);
    };
    let Ok(parts) = crate::names::sections::sections(view.payload) else {
        return Ok(true);
    };
    let erased = blaze_own::Erased::new(frame);
    // 1. Check `ItemsRecord::langs()` for runtime hooks (`panic_handler`, `global_allocator`, etc.).
    if !parts.items.is_empty() {
        let Ok(items) = blaze_scope::items_record::ItemsRecord::open(parts.items, erased.handle()) else {
            return Ok(true);
        };
        for i in 0..items.langs() {
            let Ok(Some((lang, _))) = items.lang_at(i) else { return Ok(true) };
            if matches!(
                lang,
                "panic_handler"
                    | "panic_impl"
                    | "global_allocator"
                    | "alloc_error_handler"
                    | "oom"
                    | "eh_personality"
                    | "start"
            ) {
                return Ok(true);
            }
        }
    }
    // 2. Check `native_links` table for `#[link(...)]`, `.init_array` constructors, or exported C symbols.
    if !parts.links.is_empty() {
        let Ok(blaze_ladder::native_links::Table::Links(links)) =
            blaze_ladder::native_links::open_table(parts.links, erased.handle())
        else {
            return Ok(true);
        };
        if !links.decls.is_empty() || !links.inits.is_empty() || !links.exports.is_empty() {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Checks a content-addressed `BSD1` semantic dependency-prefix CAS record by key and marks
/// matching `targets` in `used`. Returns `Ok(true)` if the `BSD1` record was present and valid,
/// `Ok(false)` if absent or malformed.
fn check_semantic_deps_by_key(
    cx: &Cx,
    store: &mut dyn crate::store::Store<'_>,
    key: Key,
    targets: &[[u8; 8]],
    used: &mut [bool],
    kept_keys: &mut blaze_engine::SVec<'_, Key>,
) -> Result<bool, CliError> {
    let Some(held) = store.get(cx, key)? else {
        return Ok(false);
    };
    if match_semantic_deps(held.bytes, targets, used) {
        kept_keys.push(key);
        Ok(true)
    } else {
        Ok(false)
    }
}

/// Resolves a `CrateScope` or `Signature` task's content-addressed `BSD1` CAS key from its stored
/// listed `BDR4` record (`record_key`) and marks matching `targets` in `used`.
fn check_bdr4_part_semantic_deps(
    cx: &Cx,
    store: &mut dyn crate::store::Store<'_>,
    task_name: Name,
    record_key: Key,
    targets: &[[u8; 8]],
    used: &mut [bool],
    kept_keys: &mut blaze_engine::SVec<'_, Key>,
) -> Result<bool, CliError> {
    let bsd1_key = {
        let Some(held) = store.get(cx, record_key)? else {
            return Ok(false);
        };
        let Ok(blaze_drive::record::Stored::Whole(view)) = blaze_drive::record::open(held.bytes)
        else {
            return Ok(false);
        };
        let Some(bsd1_key) = semantic_deps_key_from_parts(task_name, &view) else {
            return Ok(false);
        };
        bsd1_key
    };
    check_semantic_deps_by_key(cx, store, bsd1_key, targets, used, kept_keys)
}

/// Resolves a `BodyCheck` task's content-addressed `BSD1` CAS key from its stored `BRF2` Form 5
/// run-facts record (`facts_record_key`) and marks matching `targets` in `used`.
fn check_body_facts_semantic_deps(
    cx: &Cx,
    store: &mut dyn crate::store::Store<'_>,
    facts_record_key: Key,
    targets: &[[u8; 8]],
    used: &mut [bool],
    kept_keys: &mut blaze_engine::SVec<'_, Key>,
) -> Result<bool, CliError> {
    let bsd1_key = {
        let Some(held) = store.get(cx, facts_record_key)? else {
            return Ok(false);
        };
        let Ok(blaze_drive::record::Stored::Whole(view)) = blaze_drive::record::open(held.bytes)
        else {
            return Ok(false);
        };
        let Ok(facts) = crate::engine_body_facts::read(view.payload) else {
            return Ok(false);
        };
        let Some(bsd1_key) = facts.semantic_deps else {
            return Ok(false);
        };
        bsd1_key
    };
    check_semantic_deps_by_key(cx, store, bsd1_key, targets, used, kept_keys)
}

/// Check whether a member's targets in the engine answer completed cleanly enough to report
/// unused dependencies without false positives.
fn member_checked_completely(
    member: &MemberDeps<'_>,
    rows: &[(&str, usize)],
    names: &NamesStage<'_>,
    finished: &blaze_engine::Finished<'_>,
    scoped: Option<&crate::engine_check::ScopedUnits>,
    eager_bodies: Option<&crate::engine_check::ScopedUnits>,
) -> bool {
    // Check that every CrateScope (and any Script) for this member's crates succeeded.
    let Some(world) = names.names.as_ref() else {
        return false;
    };
    let list = world.list();
    let mut saw_member_crate = false;
    let mut saw_lib_non_test = false;
    let mut saw_test_unit = false;
    let mut seen_bins = 0usize;
    let mut seen_devs = 0usize;
    for &(_, r) in rows {
        // Under a scoped check (`CheckScope::Test` / `CheckScope::Bin`) or demand-driven dependency
        // body checking (`eager_bodies`), any member unit outside strict `scoped` / `eager_bodies`
        // did NOT run `Stage::Heads` / `Stage::Bodies` (even if `preserve_standing_sibling_names`
        // kept its `CrateScope` row from a prior or cross-worktree whole-workspace answer in the
        // shared store!). Without every unit's `Heads`/`Bodies` `BSD1` semantic-dep sidecars,
        // unused-dependency detection would false-positive on body-only dependencies (e.g.
        // `[dependencies]` or `[dev-dependencies]` used in `#[cfg(test)]` unit tests when running
        // `blaze test -p <other>` or `blaze test --test <name>`).
        if scoped.map_or(false, |s| !s.allows(r)) || eager_bodies.map_or(false, |eb| !eb.allows(r)) {
            return false;
        }
        saw_member_crate = true;
        if list.test(r) {
            saw_test_unit = true;
        }
        if let Some(rel_root) = list.root(r).strip_prefix("/0/") {
            if !list.test(r) && member.lib_root == Some(rel_root) {
                saw_lib_non_test = true;
            }
            if !list.test(r) && member.bin_roots.iter().any(|&b| b == rel_root) {
                seen_bins = seen_bins.saturating_add(1);
            }
            if member.dev_roots.iter().any(|&d| d == rel_root) {
                seen_devs = seen_devs.saturating_add(1);
            }
        }
        let scope_name = blaze_drive::key::crate_scope_name(&list.key(r));
        match finished.answer.row_facts(scope_name) {
            Ok(Some(row)) if !row.failed => {}
            Ok(Some(_)) | Ok(None) | Err(_) => return false,
        }
        // If the crate reads a build script, ensure that script succeeded.
        if let Some(script_bytes) = list.script(r) {
            let Some(raw_subject) = script_bytes.get(1..33) else { return false };
            let mut id = [0u8; 32];
            id.copy_from_slice(raw_subject);
            let script_name = Name::new(Kind::Script, blaze_ids::ContentId(id));
            match finished.answer.row_facts(script_name) {
                Ok(Some(row)) if !row.failed => {}
                Ok(Some(_)) | Ok(None) | Err(_) => return false,
            }
        }
    }
    if !saw_member_crate {
        return false;
    }
    // Under a scoped check (`blaze test -p <other>`, `blaze test --test <name>`, `blaze build
    // --bin <name>`), `CheckScope` can prune a workspace dependency's `#[cfg(test)]`, `bin`, or
    // `tests/*.rs` units out of `CrateList` completely while still compiling its `lib` unit.
    // Because `[dependencies]` may be referenced exclusively in `#[cfg(test)]` or `tests/*.rs`,
    // only evaluate members whose full target set (including test units) is present in `CrateList`.
    if scoped.is_some() {
        if member.lib_root.is_some() && !saw_lib_non_test {
            return false;
        }
        if seen_bins < member.bin_roots.len() || seen_devs < member.dev_roots.len() {
            return false;
        }
        if (member.lib_root.is_some() || !member.bin_roots.is_empty()) && !saw_test_unit {
            return false;
        }
    }
    true
}

/// Checks once across the workspace whether any `Kind::MacroModule` task failed (an unexpanded
/// proc macro could generate references to declared dependencies). Hoisted out of the per-member
/// loop so the check is O(F) instead of O(M × F).
fn any_macro_module_failed(finished: &blaze_engine::Finished<'_>) -> bool {
    for &with_f in finished.answer.with_findings.iter() {
        if with_f.kind == Kind::MacroModule {
            if !matches!(finished.answer.row_facts(with_f), Ok(Some(row)) if !row.failed) {
                return true;
            }
        }
    }
    false
}

/// Reads the effective lint level for `member` (combining `[workspace.lints]`, member `[lints]`,
/// and crate-root inner attributes on `root_paths`), defaulting to [`UnusedDepLevel::Deny`].
fn resolve_member_lint_level(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    base_level: Option<UnusedDepLevel>,
    root_paths: &[&str],
    scratch: &mut Option<Frame>,
) -> Result<UnusedDepLevel, CliError> {
    let mut level = base_level;
    for &path_str in root_paths {
        let frame: &Frame = match scratch {
            Some(f) => {
                f.reset();
                f
            }
            None => {
                let made =
                    Frame::with_reserve(ROOT_ATTR_FRAME, bstd::mem::Tag::Other).map_err(|_| {
                        CliError::Text { what: "unused_deps: could not reserve root attr frame" }
                    })?;
                scratch.insert(made)
            }
        };
        let Ok(path_obj) = Path::new(path_str) else {
            continue;
        };
        let mut bytes = Bytes::new_in(frame, "unused_deps root attr");
        if root.read_all(cx, &path_obj, &mut bytes).is_err() {
            continue;
        }
        let Ok(text) = core::str::from_utf8(bytes.as_slice()) else {
            continue;
        };
        if let Some(root_level) = parse_crate_root_lint_level(text) {
            level = Some(match level {
                Some(prev) => prev.override_with(root_level),
                None => root_level,
            });
        }
    }
    Ok(level.unwrap_or(UnusedDepLevel::Deny))
}

/// Format the 3-argument finding message for `UNUSED_DEPENDENCY` / `UNUSED_DEPENDENCY_WARN`:
/// `<key>\x1F<section>\x1F<package>`.
fn format_finding_words<'f>(
    key: &str,
    section: &str,
    package: &str,
    frame: &'f Frame,
) -> blaze_own::String<&'f Frame> {
    let cap = key.len() + section.len() + package.len() + 2;
    let mut words = blaze_own::String::with_capacity_in(cap, frame);
    words.push_str(key);
    words.push('\x1f');
    words.push_str(section);
    words.push('\x1f');
    words.push_str(package);
    words
}

/// Kind of crate unit belonging to a workspace member in `CrateList`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum MemberUnitKind {
    Normal,
    Dev,
    Build,
}

/// Collect unused-dependency diagnostics for all completely-checked workspace members using
/// Blaze's exact semantic resolution graph (`CrateList` + `CrateScope` + `Heads` + `Bodies`),
/// appending them into `lines` under each member's manifest `Kind::Units` block.
///
/// When `laid` is `Some`, persists the workspace's `MemberDeps` snapshot as a `BMD1` CAS record
/// keyed by `Name::units()`'s output digest. When `laid` is `None` (incremental `Ready` /
/// standing-layout edits), loads `BMD1` from `store` with zero manifest I/O.
/// Returns `Ok(true)` if semantic evaluation ran, or `Ok(false)` if `MemberDeps` was unavailable.
#[expect(
    clippy::too_many_arguments,
    reason = "check-end semantic analysis: each argument one engine stage input"
)]
pub(crate) fn collect<'a>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    store: &mut dyn crate::store::Store<'_>,
    laid: Option<&crate::units::Laid<'_>>,
    names: Option<&NamesStage<'_>>,
    finished: &blaze_engine::Finished<'_>,
    records: &crate::engine_check::RecordKeys<'_>,
    outlined: &[Outlined<'_>],
    skipped_roots: &[&str],
    scoped: Option<&crate::engine_check::ScopedUnits>,
    eager_bodies: Option<&crate::engine_check::ScopedUnits>,
    last_lines: Option<&crate::engine_lines::Last<'a, '_>>,
    lines: &mut Lines<'a>,
    kept_keys: &mut blaze_engine::SVec<'_, Key>,
    frame: &Frame,
) -> Result<bool, CliError> {
    let units_key = finished.answer.row_facts(Name::units())
        .map_err(blaze_engine::EngineError::from)
        .map_err(crate::engine_check::EngineCheckError::Engine)?
        .map(|r| r.key);
    let decoded: Option<GuardedVec<'_, MemberDeps<'_>>> = match laid {
        Some(laid) => {
            if let Some(ukey) = units_key {
                let key = member_deps_key(ukey);
                let bytes = encode_member_deps(laid.member_deps.as_slice(), frame);
                store.put(cx, key, &bytes)?;
                kept_keys.push(key);
            }
            None
        }
        None => {
            let Some(ukey) = units_key else {
                return Ok(false);
            };
            let key = member_deps_key(ukey);
            let Some(held) = store.get(cx, key)? else {
                return Ok(false);
            };
            let Some(members) = decode_member_deps(held.bytes, frame) else {
                return Ok(false);
            };
            kept_keys.push(key);
            Some(members)
        }
    };
    let members: &[MemberDeps<'_>] = match (&laid, &decoded) {
        (Some(laid), _) => laid.member_deps.as_slice(),
        (None, Some(members)) => members.as_slice(),
        (None, None) => return Ok(false),
    };
    let Some(names) = names else {
        return Ok(false);
    };
    let Some(world) = names.names.as_ref() else {
        return Ok(false);
    };
    if members.is_empty() || !members.iter().any(|m| !m.deps.is_empty()) {
        return Ok(true);
    }
    if any_macro_module_failed(finished) {
        return Ok(true);
    }

    let list = world.list();
    let crate_count = blaze_world::crate_list::CrateGraph::len(list);
    let mut attr_scratch: Option<Frame> = None;

    // On standing-layout incremental edits (`laid.is_none()`) where only leaf tasks
    // (`FileItems`/`Lint`/`BodyCheck`/`Signature`/`ImplBucket`) entered, restrict evaluation to
    // the members whose files actually changed so a 1-file Ready edit stays O(1) in workspace
    // size instead of querying every standing member's `CrateScope`/`Signature`/`BodyCheck` rows.
    let leaf_only_incremental = laid.is_none()
        && !finished.entered.iter().any(|name| {
            matches!(
                name.kind,
                Kind::Units | Kind::UnitGraph | Kind::CrateScope | Kind::Script | Kind::MacroModule
            )
        });
    let mut dirs: GuardedVec<'_, (&str, usize)> = GuardedVec::with_capacity_in(members.len(), frame.arena().alloc());
    dirs.extend_from_iter(members.iter().enumerate().map(|(i, m)| (m.dir, i)));
    dirs.sort_unstable();
    let mut dirty_members: Option<GuardedVec<'_, usize>> = None;
    if leaf_only_incremental {
        let mut dirty: GuardedVec<'_, usize> = GuardedVec::new_in(frame.arena().alloc());
        for &name in finished.entered.iter() {
            if name.kind != Kind::FileItems {
                continue;
            }
            let Ok(at) = outlined.binary_search_by(|one| one.name.cmp(&name)) else { continue };
            let Some(one) = outlined.get(at) else { continue };
            let Ok(path) = core::str::from_utf8(&one.path) else { continue };
            if let Some(idx) = owner_member(path, &dirs) {
                dirty.push(idx);
            }
        }
        if dirty.is_empty() {
            return Ok(false);
        }
        dirty.sort_unstable();
        dirty.dedup();
        dirty_members = Some(dirty);
    }

    // Partition once. Formerly each member scanned every outlined file, and
    // every such lookup in turn scanned every member to find the owner.
    let mut incomplete: GuardedVec<'_, bool> = GuardedVec::with_capacity_in(members.len(), frame.arena().alloc());
    incomplete.extend_from_iter(members.iter().map(|m| m.has_refused_targets));
    let invalid_owner = || CliError::Text { what: "invalid member index while checking unused dependencies" };
    for &path in skipped_roots {
        if let Some(owner) = owner_member(path, &dirs) {
            *incomplete.get_mut(owner).ok_or_else(invalid_owner)? = true;
        }
    }
    let mut files = GuardedVec::with_capacity_in(outlined.len(), frame.arena().alloc());
    for (i, one) in outlined.iter().enumerate() {
        let Ok(path) = core::str::from_utf8(&one.path) else { return Ok(false) };
        let Some(owner) = owner_member(path, &dirs) else { continue };
        let flag = incomplete.get_mut(owner).ok_or_else(invalid_owner)?;
        match &one.made {
            Err(_) => *flag = true,
            Ok(rec) => {
                if rec.findings.iter().any(|&(rule, ..)| {
                    rule == crate::work::SYNTAX || rule == crate::work::FILE_NOT_TEXT
                }) {
                    *flag = true;
                }
            }
        }
        if edition::is_source_path(path) {
            files.push((owner, i, path));
        }
    }
    files.sort_unstable();
    let mut rows = GuardedVec::with_capacity_in(crate_count, frame.arena().alloc());
    for r in 0..crate_count {
        if list.member(r) {
            rows.push((list.package(r), r));
        }
    }
    rows.sort_unstable();

    for (member_idx, member) in members.iter().enumerate() {
        if dirty_members.as_ref().map_or(false, |dirty| dirty.binary_search(&member_idx).is_err()) {
            // Preserve standing `unused-dependency` findings for untouched members when
            // `leaf_only_incremental` skips re-evaluating them (`lines_of` stripped them from
            // standing `Kind::Units` blocks before calling `collect`).
            if let Some(block) = last_lines.filter(|_| scoped.is_none()).and_then(|last| last.block(member.manifest_name)) {
                lines
                    .keep_split_rule(member.manifest_name, block, is_unused_dep_rule, true)
                    .map_err(crate::engine_check::EngineCheckError::Lines)?;
            }
            continue;
        }
        if member.deps.is_empty() {
            continue;
        }
        // Fast early skip when the manifest explicitly allows `unused_dependency` (and crate roots
        // do not re-enable it), avoiding any `finished.answer` row queries for allowed members.
        let mut code_level_cache: Option<UnusedDepLevel> = None;
        let mut build_level_cache: Option<UnusedDepLevel> = None;
        if member.manifest_lint_level == Some(UnusedDepLevel::Allow) {
            let has_code_deps = member
                .deps
                .iter()
                .any(|d| matches!(d.kind, layout::DepKind::Normal | layout::DepKind::Dev));
            let has_build_deps = member.deps.iter().any(|d| d.kind == layout::DepKind::Build);
            let code_allowed = if has_code_deps {
                let mut code_roots: GuardedVec<'_, &str> = GuardedVec::new_in(frame.arena().alloc());
                if let Some(lib) = member.lib_root {
                    code_roots.push(lib);
                }
                for &bin in member.bin_roots.iter() {
                    code_roots.push(bin);
                }
                let resolved = resolve_member_lint_level(
                    cx,
                    root,
                    member.manifest_lint_level,
                    &code_roots,
                    &mut attr_scratch,
                )?;
                code_level_cache = Some(resolved);
                resolved == UnusedDepLevel::Allow
            } else {
                true
            };
            let build_allowed = if has_build_deps {
                let mut build_roots: GuardedVec<'_, &str> = GuardedVec::new_in(frame.arena().alloc());
                if let Some(bp) = member.build_script_path {
                    build_roots.push(bp);
                }
                let resolved = resolve_member_lint_level(
                    cx,
                    root,
                    member.manifest_lint_level,
                    &build_roots,
                    &mut attr_scratch,
                )?;
                build_level_cache = Some(resolved);
                resolved == UnusedDepLevel::Allow
            } else {
                true
            };
            if code_allowed && build_allowed {
                continue;
            }
        }

        let start = rows.partition_point(|&(pkg, _)| pkg < member.package);
        let end = rows.partition_point(|&(pkg, _)| pkg <= member.package);
        let member_rows = rows.get(start..end).ok_or_else(invalid_owner)?;
        if *incomplete.get(member_idx).ok_or_else(invalid_owner)? || !member_checked_completely(
            member,
            member_rows,
            names,
            finished,
            scoped,
            eager_bodies,
        ) {
            continue;
        }

        // Partition this member's checked crates in `CrateList` into Normal, Dev, and Build units.
        let mut member_units: GuardedVec<'_, (usize, MemberUnitKind)> = GuardedVec::new_in(frame.arena().alloc());
        let mut has_dev_unit = false;
        let mut has_build_unit = false;
        for &(_, r) in member_rows {
            let rel_root = list.root(r).strip_prefix("/0/");
            let unit_kind =
                if member.build_script_path.is_some() && rel_root == member.build_script_path {
                    has_build_unit = true;
                    MemberUnitKind::Build
                } else if list.test(r)
                    || rel_root.map_or(false, |p| member.dev_roots.iter().any(|&dr| dr == p))
                {
                    has_dev_unit = true;
                    MemberUnitKind::Dev
                } else {
                    MemberUnitKind::Normal
                };
            member_units.push((r, unit_kind));
        }
        if member_units.is_empty() {
            continue;
        }

        // Map each declared dependency to its exact target crate prefix(es) and crate-list rows
        // via `list.deps_named(r)` (deferring `dep_is_link_or_runtime_provider` to Step 3 so used
        // dependencies never trigger extra `CrateScope` header probes).
        let mut dep_prefixes: GuardedVec<'_, GuardedVec<'_, [u8; 8]>> =
            GuardedVec::with_capacity_in(member.deps.len(), frame.arena().alloc());
        let mut dep_rows: GuardedVec<'_, GuardedVec<'_, usize>> =
            GuardedVec::with_capacity_in(member.deps.len(), frame.arena().alloc());
        let mut dep_unmapped: GuardedVec<'_, bool> = GuardedVec::with_capacity_in(member.deps.len(), frame.arena().alloc());

        // Index each edge once per applicable table. An explicit alias claims the
        // edge before the unrenamed dependency in the same package and table.
        let mut renamed = blaze_own::BTreeSet::new_in(frame);
        for dep in member.deps.iter().filter(|dep| dep.renamed) {
            renamed.insert((table_tag(dep.kind), dep.package, dep.key_ident));
        }
        let mut edges = blaze_own::BTreeMap::new_in(frame);
        for &(r, unit_kind) in member_units.iter() {
            let tables: &[layout::DepKind] = match unit_kind {
                MemberUnitKind::Normal => &[layout::DepKind::Normal],
                MemberUnitKind::Dev => &[layout::DepKind::Normal, layout::DepKind::Dev],
                MemberUnitKind::Build => &[layout::DepKind::Build],
            };
            for (extern_name, row) in list.deps_named(r) {
                let package = list.package(row);
                for &kind in tables {
                    let table = table_tag(kind);
                    let alias = renamed.contains(&(table, package, extern_name)).then_some(extern_name);
                    edges.entry((table, package, alias)).or_insert_with(|| GuardedVec::new_in(frame.arena().alloc())).push(row);
                }
            }
        }
        let mut code_count = 0;
        let mut build_count = 0;
        for dep in member.deps.iter() {
            let key = (table_tag(dep.kind), dep.package, dep.renamed.then_some(dep.key_ident));
            let hits = edges.get(&key).map_or(&[][..], |rows| rows.as_slice());
            let mut rows = GuardedVec::from_slice_in(hits, frame.arena().alloc());
            rows.sort_unstable();
            rows.dedup();
            let mut prefixes = GuardedVec::with_capacity_in(rows.len(), frame.arena().alloc());
            for &row in rows.iter() {
                prefixes.push(list.key(row).prefix());
            }
            prefixes.sort_unstable();
            prefixes.dedup();

            let unmapped = if dep.kind == layout::DepKind::Build && !member.has_build_script {
                // Declared `[build-dependencies]` with no `build.rs` at all -> genuinely unused.
                false
            } else if dep.kind == layout::DepKind::Dev && !has_dev_unit {
                // No test/extra unit checked for this member -> do not guess.
                true
            } else if dep.kind == layout::DepKind::Build && !has_build_unit {
                true
            } else {
                // A dependency not linked into any checked unit (e.g. bin-only package with no [lib]).
                prefixes.is_empty()
            };

            if !unmapped {
                match dep.kind {
                    layout::DepKind::Normal | layout::DepKind::Dev => code_count += prefixes.len(),
                    layout::DepKind::Build => build_count += prefixes.len(),
                }
            }
            dep_prefixes.push(prefixes);
            dep_rows.push(rows);
            dep_unmapped.push(unmapped);
        }

        // Build deduplicated target prefix lists for code (Normal + Dev) and build (Build) crates.
        let mut code_targets: GuardedVec<'_, [u8; 8]> = GuardedVec::with_capacity_in(code_count, frame.arena().alloc());
        let mut build_targets: GuardedVec<'_, [u8; 8]> = GuardedVec::with_capacity_in(build_count, frame.arena().alloc());
        for (dep, (&unmapped, prefixes)) in
            member.deps.iter().zip(dep_unmapped.iter().zip(dep_prefixes.iter()))
        {
            if unmapped {
                continue;
            }
            match dep.kind {
                layout::DepKind::Normal | layout::DepKind::Dev => code_targets.extend_from_slice(prefixes.as_slice()),
                layout::DepKind::Build => build_targets.extend_from_slice(prefixes.as_slice()),
            }
        }
        code_targets.sort_unstable();
        code_targets.dedup();
        build_targets.sort_unstable();
        build_targets.dedup();

        let mut code_used: GuardedVec<'_, bool> = GuardedVec::with_capacity_in(code_targets.len(), frame.arena().alloc());
        code_used.resize(code_targets.len(), false);
        let mut build_used: GuardedVec<'_, bool> = GuardedVec::with_capacity_in(build_targets.len(), frame.arena().alloc());
        build_used.resize(build_targets.len(), false);

        // 1. Check `CrateScope` `BSD1` semantic records for every crate unit of this member,
        //    and record the member's `CrateScope` record keys so Step 2 can enumerate ALL files
        //    of standing crates even when `outlined` holds only newly-edited files.
        let mut code_complete = true;
        let mut build_complete = true;
        let mut member_scope_keys: GuardedVec<'_, (usize, MemberUnitKind, Key)> =
            GuardedVec::with_capacity_in(member_units.len(), frame.arena().alloc());
        for &(r, unit_kind) in member_units.iter() {
            let (targets, used, complete) = match unit_kind {
                MemberUnitKind::Normal | MemberUnitKind::Dev => {
                    if code_targets.is_empty() || all_used(&code_used) {
                        continue;
                    }
                    (code_targets.as_slice(), code_used.as_mut_slice(), &mut code_complete)
                }
                MemberUnitKind::Build => {
                    if build_targets.is_empty() || all_used(&build_used) {
                        continue;
                    }
                    (build_targets.as_slice(), build_used.as_mut_slice(), &mut build_complete)
                }
            };
            let scope_name = blaze_drive::key::crate_scope_name(&list.key(r));
            match finished.answer.row_facts(scope_name) {
                Ok(Some(row)) if !row.failed => {}
                Ok(Some(_)) | Ok(None) | Err(_) => {
                    *complete = false;
                    continue;
                }
            }
            let Some(scope_record_key) = records.get(scope_name)? else {
                *complete = false;
                continue;
            };
            member_scope_keys.push((r, unit_kind, scope_record_key));
            if !check_bdr4_part_semantic_deps(
                cx,
                store,
                scope_name,
                scope_record_key,
                targets,
                used,
                kept_keys,
            )? {
                *complete = false;
            }
        }

        // 2. If any candidate dep is STILL unmarked after `CrateScope`, check `Kind::Signature`
        //    (Heads) and `Kind::BodyCheck` (Bodies) `BSD1` records for every file owned by this
        //    member. Enumerate files from each unit's `CrateScope` `ItemsRecord` (plus `outlined`)
        //    so standing unchanged crates on incremental edits are NEVER skipped.
        let need_code_tasks = !code_targets.is_empty() && !all_used(&code_used);
        let need_build_tasks = !build_targets.is_empty() && !all_used(&build_used);
        if need_code_tasks || need_build_tasks {
            let erased = blaze_own::Erased::new(frame);
            let mut member_files: GuardedVec<'_, (Name, bool)> = GuardedVec::new_in(frame.arena().alloc());
            for &(r, unit_kind, scope_record_key) in member_scope_keys.iter() {
                let is_build_unit = unit_kind == MemberUnitKind::Build;
                if is_build_unit {
                    if build_targets.is_empty() || all_used(&build_used) {
                        continue;
                    }
                } else if code_targets.is_empty() || all_used(&code_used) {
                    continue;
                }
                let complete = if is_build_unit { &mut build_complete } else { &mut code_complete };
                let Some(held_scope) = store.get(cx, scope_record_key)? else {
                    *complete = false;
                    continue;
                };
                let Ok(blaze_drive::record::Stored::Whole(view)) =
                    blaze_drive::record::open(held_scope.bytes)
                else {
                    *complete = false;
                    continue;
                };
                let Ok(parts) = crate::names::sections::sections(view.payload) else {
                    *complete = false;
                    continue;
                };
                if parts.items.is_empty() {
                    *complete = false;
                    continue;
                }
                let Ok(items) =
                    blaze_scope::items_record::ItemsRecord::open(parts.items, erased.handle())
                else {
                    *complete = false;
                    continue;
                };
                let shown_from = list.shown_from(r);
                for file_idx in 0..items.files() {
                    let Ok(file_idx) = u32::try_from(file_idx) else { break };
                    let Ok(Some(row)) = items.file_surface(file_idx) else {
                        *complete = false;
                        continue;
                    };
                    let Some(full_path) = row.path.in_package(shown_from, erased.handle()) else {
                        continue;
                    };
                    let Some(rel_path) = full_path.strip_prefix("/0/") else {
                        continue;
                    };
                    if !edition::is_source_path(rel_path) {
                        continue;
                    }
                    let is_build_file = is_build_unit || member.build_script_path == Some(rel_path);
                    let entry = (Name::file(rel_path.as_bytes()), is_build_file);
                    member_files.push(entry);
                }
            }
            let start = files.partition_point(|&(owner, ..)| owner < member_idx);
            let end = files.partition_point(|&(owner, ..)| owner <= member_idx);
            for &(_, i, path) in files.get(start..end).ok_or_else(invalid_owner)? {
                let one = outlined.get(i).ok_or(CliError::Text { what: "invalid outline index while checking unused dependencies" })?;
                let is_build_file = member.build_script_path == Some(path);
                let entry = (one.name, is_build_file);
                member_files.push(entry);
            }
            member_files.sort_unstable();
            member_files.dedup();
            for &(file_name, is_build_file) in member_files.iter() {
                if all_used(&code_used) && all_used(&build_used) {
                    break;
                }
                let (targets, used, complete) = if is_build_file {
                    if build_targets.is_empty() || all_used(&build_used) {
                        continue;
                    }
                    (build_targets.as_slice(), build_used.as_mut_slice(), &mut build_complete)
                } else {
                    if code_targets.is_empty() || all_used(&code_used) {
                        continue;
                    }
                    (code_targets.as_slice(), code_used.as_mut_slice(), &mut code_complete)
                };
                let task_alloc = erased.handle();
                let result = with alloc = task_alloc { finished.answer.file_tasks(file_name) };
                let Ok(tasks) = result else {
                    *complete = false;
                    continue;
                };
                let tasks = crate::guarded::guard(tasks, task_alloc);
                for &task_name in tasks.0.iter() {
                    if all_used(used) {
                        break;
                    }
                    match task_name.kind {
                        Kind::Signature => {
                            let row_out = match finished.answer.row_facts(task_name) {
                                Ok(Some(row)) if !row.failed => row.out,
                                Ok(Some(_)) | Ok(None) | Err(_) => {
                                    *complete = false;
                                    continue;
                                }
                            };
                            if row_out == crate::engine_heads::no_units_out(task_name) {
                                continue;
                            }
                            let Some(head_record_key) = records.get(task_name)? else {
                                *complete = false;
                                continue;
                            };
                            if !check_bdr4_part_semantic_deps(
                                cx,
                                store,
                                task_name,
                                head_record_key,
                                targets,
                                used,
                                kept_keys,
                            )? {
                                *complete = false;
                            }
                        }
                        Kind::BodyCheck => {
                            match finished.answer.row_facts(task_name) {
                                Ok(Some(row)) if !row.failed => {}
                                Ok(Some(_)) | Ok(None) | Err(_) => {
                                    *complete = false;
                                    continue;
                                }
                            }
                            let Some(facts_record_key) = records.get(task_name)? else {
                                *complete = false;
                                continue;
                            };
                            if !check_body_facts_semantic_deps(
                                cx,
                                store,
                                facts_record_key,
                                targets,
                                used,
                                kept_keys,
                            )? {
                                *complete = false;
                            }
                        }
                        Kind::Units | Kind::UnitGraph | Kind::Fetch | Kind::FileItems
                        | Kind::ModuleScope | Kind::Group | Kind::Expansion | Kind::ImplBucket
                        | Kind::Code | Kind::Test | Kind::CrateScope | Kind::MacroModule
                        | Kind::Surface | Kind::Owners | Kind::Script | Kind::Links
                        | Kind::Native | Kind::Given | Kind::Lint => continue,
                    }
                }
            }
        }

        // 3. Emit findings for unused dependencies in deterministic manifest order, respecting
        //    `[workspace.lints]`, member `[lints]`, and crate-root `#![allow|warn|deny|forbid(...)]`.
        for ((dep, &unmapped), (prefixes, dep_hit_rows)) in member
            .deps
            .iter()
            .zip(dep_unmapped.iter())
            .zip(dep_prefixes.iter().zip(dep_rows.iter()))
        {
            if unmapped {
                continue;
            }
            let (is_used, complete) = match dep.kind {
                layout::DepKind::Normal | layout::DepKind::Dev => {
                    let any_used = prefixes.iter().any(|p| {
                        code_targets.binary_search(p).is_ok_and(|slot| code_used.get(slot).copied().unwrap_or(false))
                    });
                    (any_used, code_complete)
                }
                layout::DepKind::Build => {
                    if !member.has_build_script {
                        (false, true)
                    } else {
                        let any_used = prefixes.iter().any(|p| {
                            build_targets.binary_search(p).is_ok_and(|slot| build_used.get(slot).copied().unwrap_or(false))
                        });
                        (any_used, build_complete)
                    }
                }
            };
            if is_used || !complete {
                continue;
            }

            let mut exempt = false;
            for &dep_row in dep_hit_rows.iter() {
                if dep_is_link_or_runtime_provider(cx, store, names, records, dep_row, frame)? {
                    exempt = true;
                    break;
                }
            }
            if exempt {
                continue;
            }

            let level = match dep.kind {
                layout::DepKind::Normal | layout::DepKind::Dev => {
                    if let Some(cached) = code_level_cache {
                        cached
                    } else {
                        let mut roots: GuardedVec<'_, &str> = GuardedVec::new_in(frame.arena().alloc());
                        if let Some(lib) = member.lib_root {
                            roots.push(lib);
                        }
                        for &bin in member.bin_roots.iter() {
                            roots.push(bin);
                        }
                        let resolved = resolve_member_lint_level(
                            cx,
                            root,
                            member.manifest_lint_level,
                            &roots,
                            &mut attr_scratch,
                        )?;
                        code_level_cache = Some(resolved);
                        resolved
                    }
                }
                layout::DepKind::Build => {
                    if let Some(cached) = build_level_cache {
                        cached
                    } else {
                        let mut roots: GuardedVec<'_, &str> = GuardedVec::new_in(frame.arena().alloc());
                        if let Some(bp) = member.build_script_path {
                            roots.push(bp);
                        }
                        let resolved = resolve_member_lint_level(
                            cx,
                            root,
                            member.manifest_lint_level,
                            &roots,
                            &mut attr_scratch,
                        )?;
                        build_level_cache = Some(resolved);
                        resolved
                    }
                }
            };

            let rule = match level {
                UnusedDepLevel::Allow => continue,
                UnusedDepLevel::Warn => UNUSED_DEPENDENCY_WARN,
                UnusedDepLevel::Deny | UnusedDepLevel::Forbid => UNUSED_DEPENDENCY,
            };
            let words = format_finding_words(dep.key, dep.section(), member.package, frame);
            lines.finding(
                member.manifest_name,
                rule,
                dep.span.0,
                dep.span.1,
                Some(member.manifest_path.as_bytes()),
                words.as_bytes(),
            );
        }
    }
    Ok(true)
}

/// Compute a safe single-line deletion edit for an `UNUSED_DEPENDENCY` finding in `Cargo.toml`.
///
/// Returns `Some((line_start, line_end, dep_key))` when the span sits on a single key-value line
/// (`foo = ...`) rather than a multi-line `[dependencies.foo]` table header.
pub(crate) fn line_deletion_fix<'a>(
    text: &str,
    start: u32,
    end: u32,
    words: &'a [u8],
) -> Option<(u32, u32, &'a str)> {
    let words_str = core::str::from_utf8(words).ok()?;
    let dep_key = words_str.split('\x1f').next()?;
    let bytes = text.as_bytes();
    let s = usize::try_from(start).ok()?;
    let e = usize::try_from(end).ok()?;
    if text.get(s..e)?.is_empty() || dep_key.is_empty() {
        return None;
    }
    let line_start = bytes.get(..s)?.iter().rposition(|&b| b == b'\n').map_or(0, |at| at + 1);
    let line_end_no_nl =
        bytes.get(e..)?.iter().position(|&b| b == b'\n').map_or(bytes.len(), |at| e + at);
    let snippet = text.get(line_start..line_end_no_nl)?.trim();
    // An old span must never delete a different key or a table header.
    let (key, value) = snippet.split_once('=')?;
    let key = key.trim();
    let unquoted = key.strip_prefix('"').and_then(|s| s.strip_suffix('"'))
        .or_else(|| key.strip_prefix('\'').and_then(|s| s.strip_suffix('\'')))
        .unwrap_or(key);
    if unquoted != dep_key || value.trim().is_empty() {
        return None;
    }
    // Only auto-delete when the entry spans a single line (inline table or version string).
    if bytes.get(s..e).map_or(false, |slice| slice.contains(&b'\n')) {
        return None;
    }
    let line_end =
        if bytes.get(line_end_no_nl) == Some(&b'\n') { line_end_no_nl + 1 } else { line_end_no_nl };
    Some((u32::try_from(line_start).ok()?, u32::try_from(line_end).ok()?, dep_key))
}

#[cfg(test)]
mod tests {
    use super::{
        CliError, ContentId, DeclaredDep, Frame, GuardedVec, Key, Kind, MemberDeps, Name,
        SEMANTIC_DEPS_MAGIC, UnusedDepLevel, Vec, check_bdr4_part_semantic_deps,
        check_body_facts_semantic_deps, decode_member_deps, encode_member_deps,
        encode_semantic_deps, layout, line_deletion_fix, match_semantic_deps, member_deps_key,
        owner_member, parse_crate_root_lint_level, parse_manifest_lint_level, semantic_deps_key,
        semantic_deps_part_name,
    };

    #[test]
    fn bsd1_semantic_deps_round_trip_and_rejects_corrupt_bytes() {
        let p1 = [1u8; 8];
        let p2 = [2u8; 8];
        let p3 = [3u8; 8];
        let encoded = encode_semantic_deps(&[p1, p3], std::alloc::Global);
        assert_eq!(encoded.len(), 8 + 16);

        let targets = [p1, p2, p3];
        let mut used = [false; 3];
        assert!(match_semantic_deps(&encoded, &targets, &mut used));
        assert_eq!(used, [true, false, true]);

        // Empty record is valid and marks nothing used.
        let empty = encode_semantic_deps(&[], std::alloc::Global);
        assert_eq!(empty.as_slice(), b"BSD1\0\0\0\0");
        let mut used_empty = [false; 2];
        assert!(match_semantic_deps(&empty, &[p1, p2], &mut used_empty));
        assert_eq!(used_empty, [false, false]);

        // Wrong magic or truncated record returns false.
        let mut bad = [false; 3];
        assert!(!match_semantic_deps(b"BAD1\0\0\0\0", &targets, &mut bad));
        assert!(!match_semantic_deps(&encoded[..encoded.len() - 1], &targets, &mut bad));
    }

    #[test]
    fn crate_root_lint_attribute_parsing_covers_allow_warn_deny_forbid_and_aliases() {
        assert_eq!(parse_crate_root_lint_level("pub fn main() {}"), None);
        assert_eq!(
            parse_crate_root_lint_level("#![allow(unused_dependencies)]\npub fn f() {}"),
            Some(UnusedDepLevel::Allow)
        );
        assert_eq!(
            parse_crate_root_lint_level("#![allow(unused_crate_dependencies)]\npub fn f() {}"),
            Some(UnusedDepLevel::Allow)
        );
        assert_eq!(
            parse_crate_root_lint_level(
                "#![allow(blaze::unused_dependency, reason = \"compat\")]\n"
            ),
            Some(UnusedDepLevel::Allow)
        );
        assert_eq!(
            parse_crate_root_lint_level("#![expect(blaze::unused_dependencies)]\n"),
            Some(UnusedDepLevel::Allow)
        );
        assert_eq!(
            parse_crate_root_lint_level("// leading comment\n#![warn(unused_dependencies)]\n"),
            Some(UnusedDepLevel::Warn)
        );
        // Forbid cannot be lowered by a later allow.
        assert_eq!(
            parse_crate_root_lint_level(
                "#![forbid(unused_dependencies)]\n#![allow(unused_dependencies)]\n"
            ),
            Some(UnusedDepLevel::Forbid)
        );
        // Comments / strings after items do not count as inner attributes.
        assert_eq!(
            parse_crate_root_lint_level("pub fn f() {}\n#![allow(unused_dependencies)]\n"),
            None
        );
    }

    #[test]
    fn manifest_lint_level_parsing_supports_member_and_workspace_inheritance() {
        let ws = "[workspace.lints.rust]\nunused_crate_dependencies = \"allow\"\n";
        let member_inherit = "[package]\nname = \"a\"\n\n[lints]\nworkspace = true\n";
        assert_eq!(parse_manifest_lint_level(member_inherit, ws), Some(UnusedDepLevel::Allow));

        let member_blaze = "[package]\nname = \"a\"\n\n[lints.blaze]\nunused_dependency = { level = \"warn\", priority = 1 }\n";
        assert_eq!(parse_manifest_lint_level(member_blaze, ""), Some(UnusedDepLevel::Warn));

        let ws_forbid = "[workspace.lints.blaze]\nunused_dependency = \"forbid\"\n";
        let member_try_allow = "[package]\nname = \"a\"\n\n[lints]\nworkspace = true\n[lints.blaze]\nunused_dependency = \"allow\"\n";
        assert_eq!(
            parse_manifest_lint_level(member_try_allow, ws_forbid),
            Some(UnusedDepLevel::Forbid)
        );
    }

    #[test]
    fn deepest_workspace_directory_owns_each_source() {
        let dirs = [("", 0), ("a", 1), ("a/b", 2)];
        assert_eq!(owner_member("a/b/src/lib.rs", &dirs), Some(2));
        assert_eq!(owner_member("a/beta/lib.rs", &dirs), Some(1));
        assert_eq!(owner_member("abc/lib.rs", &dirs), Some(0));
        assert_eq!(owner_member("abc/lib.rs", &dirs[1..]), None);
    }

    #[test]
    fn line_deletion_handles_inline_and_skips_subtable_header() {
        let toml = "[package]\nname = \"a\"\n\n[dependencies]\nfoo = \"1.0\"\n[dependencies.bar]\nversion = \"1\"\n";
        let foo_start = toml.find("foo = ").map_or(0, |i| u32::try_from(i).unwrap_or(0));
        let foo_end = foo_start + 11;
        let words = b"foo\x1f[dependencies]\x1fa";
        let fix = line_deletion_fix(toml, foo_start, foo_end, words);
        assert!(fix.is_some());
        if let Some((s, e, key)) = fix {
            assert_eq!(key, "foo");
            let s_idx = usize::try_from(s).unwrap_or(0);
            let e_idx = usize::try_from(e).unwrap_or(0);
            assert_eq!(&toml[s_idx..e_idx], "foo = \"1.0\"\n");
        }

        let bar_start =
            toml.find("[dependencies.bar]").map_or(0, |i| u32::try_from(i).unwrap_or(0));
        let bar_end = bar_start + 18;
        let bar_words = b"bar\x1f[dependencies]\x1fa";
        assert!(line_deletion_fix(toml, bar_start, bar_end, bar_words).is_none());
        assert!(line_deletion_fix(toml, foo_start, foo_end, bar_words).is_none());
        assert!(line_deletion_fix(toml, foo_start, u32::MAX, words).is_none());
    }

    #[test]
    fn member_deps_bmd1_round_trips_and_rejects_corrupt_bytes() {
        let frame = bstd::test::expect_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other));
        let mut bin_roots = GuardedVec::new_in(frame.arena().alloc());
        bin_roots.push("app/src/main.rs");
        let mut dev_roots = GuardedVec::new_in(frame.arena().alloc());
        dev_roots.push("app/tests/it.rs");
        let mut deps = GuardedVec::new_in(frame.arena().alloc());
        deps.push(DeclaredDep {
            key: "blaze-std",
            package: "blaze-std",
            renamed: false,
            key_ident: "blaze_std",
            kind: layout::DepKind::Normal,
            span: (42, 64),
        });
        deps.push(DeclaredDep {
            key: "aliased",
            package: "real-pkg",
            renamed: true,
            key_ident: "aliased",
            kind: layout::DepKind::Dev,
            span: (70, 110),
        });
        let mut members = GuardedVec::new_in(frame.arena().alloc());
        members.push(MemberDeps {
            manifest_path: "app/Cargo.toml",
            manifest_name: Name::new(Kind::Units, ContentId([7u8; 32])),
            dir: "app",
            package: "app",
            lib_root: Some("app/src/lib.rs"),
            bin_roots,
            has_build_script: true,
            build_script_path: Some("app/build.rs"),
            has_refused_targets: false,
            dev_roots,
            manifest_lint_level: Some(UnusedDepLevel::Warn),
            deps,
        });
        let bytes = encode_member_deps(members.as_slice(), &frame);
        let decoded = decode_member_deps(bytes.as_slice(), &frame).expect("valid BMD1 must decode");
        assert_eq!(decoded.len(), 1);
        let m = &decoded[0];
        assert_eq!(m.manifest_path, "app/Cargo.toml");
        assert_eq!(m.manifest_name, Name::new(Kind::Units, ContentId([7u8; 32])));
        assert_eq!(m.dir, "app");
        assert_eq!(m.package, "app");
        assert_eq!(m.lib_root, Some("app/src/lib.rs"));
        assert_eq!(m.bin_roots.as_slice(), &["app/src/main.rs"]);
        assert!(m.has_build_script);
        assert_eq!(m.build_script_path, Some("app/build.rs"));
        assert!(!m.has_refused_targets);
        assert_eq!(m.dev_roots.as_slice(), &["app/tests/it.rs"]);
        assert_eq!(m.manifest_lint_level, Some(UnusedDepLevel::Warn));
        assert_eq!(m.deps.len(), 2);
        assert_eq!(m.deps[0].key, "blaze-std");
        assert!(!m.deps[0].renamed);
        assert_eq!(m.deps[1].key, "aliased");
        assert_eq!(m.deps[1].package, "real-pkg");
        assert!(m.deps[1].renamed);
        assert_eq!(m.deps[1].kind, layout::DepKind::Dev);
        assert_eq!(m.deps[1].span, (70, 110));

        // Truncated or trailing bytes must fail decode.
        assert!(decode_member_deps(&bytes[..bytes.len() - 1], &frame).is_none());
        let mut extra = GuardedVec::new_in(frame.arena().alloc());
        extra.extend_from_slice(bytes.as_slice());
        extra.push(0);
        assert!(decode_member_deps(extra.as_slice(), &frame).is_none());
    }

    /// Rule-21 + Rule-23 regression test: switching targets (`-p scripts` -> `-p scripts-release`,
    /// `--bin docs` -> `--bin homes`) and editing a clean body (`3 deps -> 1 dep`) in the SAME
    /// store must produce ZERO `TwoValues` collisions across `CrateScope`, `Signature` (`Heads`),
    /// `BodyCheck` (`Bodies`), and `BMD1` (`Units`), while the planted legacy `(task_name, task_out)`
    /// key MUST trigger `TwoValues` on the exact same store.
    #[test]
    fn bsd1_and_bmd1_prevent_two_values_across_target_switches_and_edits() -> Result<(), blaze_drive::record::EncodeError> {
        use blaze_cas::plain::Settings;
        use bstd::io::{Io, Limits, SimWorld};
        use bstd::mem::TASK_FRAME;
        use bstd::test::BUDGET;

        use crate::store::{CommandStore, Facts, Home, Store};

        fn ok_must<T, E: core::fmt::Debug>(result: Result<T, E>, message: &str) -> T {
            result.expect(message)
        }

        let io = Io::simulated(SimWorld::new(41, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root context");
        let fs = io.need_fs().expect("fs");
        let err = io.need_err().expect("err");
        let clock = io.need_clock().expect("clock");
        let home =
            ok_must(Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome("/h"))), "home");
        let heap = blaze_own::testing::heap();
        let lent = ok_must(
            home.open_store(&Settings::default(), Facts { boot: Some(1), nonce: 41 }, heap.alloc()),
            "open store"
        );
        let frame = cx.frame();
        let erased = blaze_own::Erased::new(frame);
        let mut store = ok_must(
            CommandStore::new(&cx, &lent, false, 0, None, clock, &err, erased.handle()),
            "command store"
        );

        let mk_prefix = |i: u8| [i, i.wrapping_mul(3), i.wrapping_mul(7), 0, 0, 0, 0, i];

        // --- 1. Heads (`Kind::Signature`): same (task_name, task_key, task_out), different
        //        semantic_deps (40 B = 4 prefixes vs 160 B = 19 prefixes vs 184 B = 22 prefixes).
        let sig_name = Name::new(Kind::Signature, ContentId([0x11; 32]));
        let sig_task_key = Key(ContentId([0x12; 32]));
        let sig_out = ContentId([0x13; 32]);
        let sig_payload = b"BZFZ-same-frozen-signature";

        let p4: std::vec::Vec<[u8; 8]> = (1u8..=4).map(mk_prefix).collect();
        let p19: std::vec::Vec<[u8; 8]> = (1u8..=19).map(mk_prefix).collect();
        let p22: std::vec::Vec<[u8; 8]> = (1u8..=22).map(mk_prefix).collect();

        let bsd_40 = encode_semantic_deps(&p4, std::alloc::Global);
        let bsd_160 = encode_semantic_deps(&p19, std::alloc::Global);
        let bsd_184 = encode_semantic_deps(&p22, std::alloc::Global);
        assert_eq!((bsd_40.len(), bsd_160.len(), bsd_184.len()), (40, 160, 184));

        let k_40 = semantic_deps_key(&bsd_40);
        let k_160 = semantic_deps_key(&bsd_160);
        let k_184 = semantic_deps_key(&bsd_184);
        assert_ne!(k_40, k_160, "different BSD1 payloads must get distinct keys (Rule 21)");
        assert_ne!(k_40, k_184, "different BSD1 payloads must get distinct keys (Rule 21)");
        assert_ne!(k_160, k_184, "different BSD1 payloads must get distinct keys (Rule 21)");

        // Put all three BSD1 records and their listed Signature BDR4 records into the SAME store.
        let mut head_record_keys = std::vec::Vec::new();
        for (k, bytes) in [(k_40, &bsd_40), (k_160, &bsd_160), (k_184, &bsd_184)] {
            ok_must(store.put(&cx, k, bytes.as_slice()), "put BSD1 without TwoValues");
            let part = blaze_drive::Part {
                name: semantic_deps_part_name(sig_name),
                locate: blaze_drive::Locate::Source(k.0),
                place: 0,
            };
            let listed = blaze_drive::record::Listed {
                parts: core::slice::from_ref(&part),
                paths: &[],
                findings: &[],
            };
            let head = blaze_drive::record::write_listed_head(
                sig_name,
                sig_task_key.0,
                sig_out,
                &[],
                &listed,
                sig_payload.len(),
                heap.alloc(),
            );
            let rec_key = crate::engine_store::listed_record_key(
                sig_task_key,
                sig_out,
                &[],
                core::slice::from_ref(&part),
                sig_payload,
            );
            ok_must(
                store.put_parts(&cx, rec_key, &[head.try_as_slice()?, sig_payload]),
                "put listed Signature BDR4 without TwoValues"
            );
            head_record_keys.push((rec_key, k));
        }
        ok_must(store.commit_puts(), "commit Heads wave 0");
        assert_ne!(head_record_keys[0].0, head_record_keys[1].0);
        assert_ne!(head_record_keys[0].0, head_record_keys[2].0);

        // Verify each Signature BDR4 record resolves back to its exact BSD1 payload.
        let mut kept: blaze_engine::SVec<'_, Key> = blaze_engine::SVec::new_in(heap.shared());
        let mut used_22 = [false; 22];
        assert!(ok_must(
            check_bdr4_part_semantic_deps(
                &cx,
                &mut store,
                sig_name,
                head_record_keys[2].0,
                &p22,
                &mut used_22,
                &mut kept
            ),
            "read Signature BSD1"
        ));
        assert!(used_22.iter().all(|&u| u));

        // --- 2. Bodies (`Kind::BodyCheck`): clean body edit (32 B = 3 deps -> 16 B = 1 dep)
        //        with identical (body_name, clean_verdict_out) and Form 5 BRF2 run facts.
        let body_name = Name::new(Kind::BodyCheck, ContentId([0x21; 32]));
        let body_task_key = Key(ContentId([0x22; 32]));
        let clean_verdict_out = ContentId([0x23; 32]);

        let b3: std::vec::Vec<[u8; 8]> = (1u8..=3).map(mk_prefix).collect();
        let b1: std::vec::Vec<[u8; 8]> = (1u8..=1).map(mk_prefix).collect();
        let bsd_32 = encode_semantic_deps(&b3, std::alloc::Global);
        let bsd_16 = encode_semantic_deps(&b1, std::alloc::Global);
        assert_eq!((bsd_32.len(), bsd_16.len()), (32, 16));
        let k_32 = semantic_deps_key(&bsd_32);
        let k_16 = semantic_deps_key(&bsd_16);
        assert_ne!(k_32, k_16);

        let mut body_rec_keys = std::vec::Vec::new();
        for (k, bytes) in [(k_32, &bsd_32), (k_16, &bsd_16)] {
            ok_must(store.put(&cx, k, bytes.as_slice()), "put body BSD1 without TwoValues");
            let mut brf2 = Vec::new_in(heap.alloc());
            crate::engine_body_facts::write_with_body_ir(
                crate::engine_body_facts::Class::Clean,
                &[],
                None,
                None,
                Some(k),
                &mut brf2,
            )
            .expect("write BRF2 Form 5");
            let rec_key = crate::engine_store::record_key(
                body_task_key,
                clean_verdict_out,
                &[],
                brf2.as_slice(),
            );
            let head = blaze_drive::record::write_plain_head(
                body_name,
                body_task_key.0,
                clean_verdict_out,
                &[],
                brf2.len(),
                heap.alloc(),
            );
            ok_must(
                store.put_parts(&cx, rec_key, &[head.try_as_slice()?, brf2.as_slice()]),
                "put BRF2 Form 5 without TwoValues"
            );
            body_rec_keys.push(rec_key);
        }
        ok_must(store.commit_puts(), "commit Bodies wave 0");
        assert_ne!(body_rec_keys[0], body_rec_keys[1]);

        let mut used_b3 = [false; 3];
        assert!(ok_must(
            check_body_facts_semantic_deps(
                &cx,
                &mut store,
                body_rec_keys[0],
                &b3,
                &mut used_b3,
                &mut kept
            ),
            "read body 3-dep BSD1"
        ));
        assert_eq!(used_b3, [true, true, true]);
        let mut used_b1 = [false; 3];
        assert!(ok_must(
            check_body_facts_semantic_deps(
                &cx,
                &mut store,
                body_rec_keys[1],
                &b3,
                &mut used_b1,
                &mut kept
            ),
            "read body 1-dep BSD1"
        ));
        assert_eq!(used_b1, [true, false, false]);

        // --- 3. Rule-25 deduplication: identical BSD1 payload re-put under same key succeeds.
        let bsd_16_dup = encode_semantic_deps(&b1, std::alloc::Global);
        assert_eq!(semantic_deps_key(&bsd_16_dup), k_16);
        ok_must(store.put(&cx, k_16, bsd_16_dup.as_slice()), "idempotent duplicate BSD1 put");
        ok_must(store.commit_puts(), "commit idempotent duplicate BSD1");

        // --- 4. BMD1 (`Units`): editing Cargo.toml changes `units_key` even with same `units_out`.
        let units_key_before = Key(ContentId([0x31; 32]));
        let units_key_after = Key(ContentId([0x32; 32]));
        assert_ne!(member_deps_key(units_key_before), member_deps_key(units_key_after));

        // --- 5. Rule-23 planted-bug control: the old `(task_name, task_out)` key WOULD collide
        //        and fail with `TwoValues` in this exact store.
        let legacy_key = {
            let mut h = blaze_ids::Hasher::new("blaze-cli semantic dep prefixes 1");
            h.update(SEMANTIC_DEPS_MAGIC);
            h.update(&[sig_name.kind.wire_byte()]);
            h.update(&sig_name.subject.0);
            h.update(&sig_out.0);
            Key(h.finish())
        };
        ok_must(store.put(&cx, legacy_key, bsd_40.as_slice()), "legacy first put");
        ok_must(store.flush_puts(), "legacy commit");
        let conflict = match store.put(&cx, legacy_key, bsd_184.as_slice()) {
            Ok(()) => store.flush_puts(),
            Err(e) => Err(e),
        };
        #[derive(Clone, Copy)]
        enum TestIgnore {
            ExpectedTwoValuesControl,
        }
        impl bstd::error::Why for TestIgnore {
            fn id(self) -> &'static str {
                "expected-two-values-control: Rule-23 planted-bug control asserts legacy key refuses with TwoValues"
            }
        }
        match conflict {
            Err(e @ CliError::Store(crate::store::StoreFailure::TwoValues { .. })) => {
                bstd::error::ignored(e, TestIgnore::ExpectedTwoValuesControl);
            }
            other => panic!(
                "Rule-23 control: legacy (task_name, task_out) key MUST refuse TwoValues when 184 B collides with committed 40 B, got: {other:?}"
            ),
        }
        Ok(())
    }
}
