//! Supply-chain battery auditor: maps every reachable crates.io dependency in a `Cargo.lock`
//! graph against the single declarative [`BATTERY_REPLACEMENTS`] registry
//! (`blaze-lint-defs::batteries`, rule 30), quantifies exact transitive supply-chain reduction
//! via graph cut-reachability, and renders one typed [`BatteryAuditReport`] as `blaze-tab`,
//! deterministic JSON, or concise human text.
//!
//! Strictly `#![no_std]`, `#![forbid(unsafe_code)]`, sans-IO, and callable directly from
//! `blaze-repl`, `blaze-shell`, or CLI drivers.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use alloc::alloc::Global;
use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::{String, ToString};
use core::fmt;

use blaze_data::{Map, ToValue, Value};
pub use blaze_lint_defs::batteries::{BATTERY_REPLACEMENTS, BatteryCategory, BatteryReplacement};
use blaze_lint_defs::batteries::lookup_external_crate;
use blaze_manifest::lock::{Lock, LockPackage, LockSource};
use blaze_own::{Alloc, DropWith, Erased, LinearGuard, cap::{Vec as CapVec, VecDeque}};

/// Schema version of [`BatteryAuditReport`]'s structured `blaze-tab` and JSON outputs.
pub const BATTERY_REPORT_VERSION: u32 = 1;

/// Exact stack-buffer bound derived at compile time from [`BATTERY_REPLACEMENTS`].
const MAX_BATTERY_NAME_LEN: usize = {
    let mut max = 0usize;
    let mut remaining = BATTERY_REPLACEMENTS;
    while let Some((first, rest)) = remaining.split_first() {
        let len = first.external_crate.len();
        if len > max {
            max = len;
        }
        remaining = rest;
    }
    max
};

/// Looks up a Cargo package name (kebab-case or snake_case, e.g. `"ed25519-dalek"`,
/// `"pulldown-cmark"`, `"totp-rs"`, `"serde_json"`) in [`BATTERY_REPLACEMENTS`] with zero heap
/// allocation by normalizing `'-'` to `'_'` in a fixed stack buffer.
pub fn lookup_cargo_package(name: &str) -> Option<&'static BatteryReplacement> {
    let bytes = name.as_bytes();
    if bytes.is_empty() || bytes.len() > MAX_BATTERY_NAME_LEN {
        return None;
    }
    if !bytes.contains(&b'-') {
        return lookup_external_crate(name);
    }
    let mut buf = [0u8; MAX_BATTERY_NAME_LEN];
    bytes
        .iter()
        .zip(buf.iter_mut())
        .for_each(|(&byte, slot)| *slot = if byte == b'-' { b'_' } else { byte });
    let normalized = core::str::from_utf8(buf.get(..bytes.len())?).ok()?;
    lookup_external_crate(normalized)
}

/// One replaceable crates.io dependency matched against [`BATTERY_REPLACEMENTS`].
#[blaze::linear]
#[derive(PartialEq, Eq, Debug)]
pub struct BatteryFinding {
    /// Cargo package name as written in `Cargo.lock` (e.g. `"ed25519-dalek"`, `"serde_json"`).
    pub package_name: String,
    /// Locked package version string (e.g. `"1.0.132"`).
    pub version: String,
    /// `true` when at least one workspace root directly depends on this package.
    pub is_direct: bool,
    /// Audited first-party `bstd` module path (e.g. `"bstd::json"`).
    pub bstd_path: &'static str,
    /// Underlying `#![no_std]` leaf crate when standalone (e.g. `"blaze_json"`, or `"bstd"`).
    pub leaf_crate: &'static str,
    /// Domain grouping from the canonical battery registry.
    pub category: BatteryCategory,
    /// `true` when usable directly from an existing `std` crate without capability threading.
    pub std_drop_in: bool,
    /// Concise security/performance rationale and replacement hint.
    pub note: &'static str,
    /// Exact number of transitive third-party packages reachable ONLY through this package.
    pub exclusive_transitive_count: usize,
    /// Direct dependents (`"name version"`) within the reachable graph, sorted deterministically.
    pub required_by: CapVec<String>,
}

impl DropWith<Alloc<'_>> for BatteryFinding {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.required_by.drop_with(alloc);
    }
}

/// Typed, deterministic supply-chain battery audit report over a `Cargo.lock` dependency graph.
#[blaze::linear]
#[derive(PartialEq, Eq, Debug)]
pub struct BatteryAuditReport {
    /// Total reachable third-party (non-path) packages in the audited dependency graph.
    pub total_third_party_crates: usize,
    /// Count of matched replaceable direct crates.io dependencies.
    pub replaceable_direct: usize,
    /// Count of matched replaceable transitive-only crates.io dependencies.
    pub replaceable_transitive: usize,
    /// Total unique transitive third-party crates eliminated by swapping all matched direct deps.
    pub eliminable_transitive_crates: usize,
    /// Total unique third-party crates (direct + transitive) eliminated by swapping all matched direct deps.
    pub eliminable_total_crates: usize,
    /// Findings sorted by `(is_direct desc, exclusive_transitive_count desc, package_name asc, version asc)`.
    pub findings: CapVec<BatteryFinding>,
}

impl DropWith<Alloc<'_>> for BatteryAuditReport {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.findings.drop_with_alloc_elems(alloc);
    }
}

fn named(package: &LockPackage<'_>) -> String {
    format!("{} {}", package.name, package.version)
}

fn is_third_party(package: &LockPackage<'_>) -> bool {
    package.source != LockSource::Path
}

/// Breadth-first reachability from `roots`.
///
/// - When `skip_node` is `Some(u)`, node `u` cannot be entered (used to compute the exact set
///   of transitive packages strictly dominated by `u`).
/// - When `skip_root_targets` is `Some(mask)`, direct edges `(root -> target)` where
///   `mask[target]` is `true` are cut (used to simulate swapping all matched direct workspace
///   dependencies without falsely removing packages still required by unreplaceable crates).
fn reachable_from(
    lock: &Lock<'_>,
    roots: &[usize],
    is_root_mask: &[bool],
    skip_node: Option<usize>,
    skip_root_targets: Option<&[bool]>,
    visited: &mut [bool],
    queue: &mut VecDeque<usize>,
) using alloc: Alloc<'_> {
    visited.fill(false);

    for &root in roots {
        if skip_node == Some(root) {
            continue;
        }
        if let Some(slot) = visited.get_mut(root) {
            if !*slot {
                *slot = true;
                queue.push_back(root);
            }
        }
    }

    // Bounded: every package enters `queue` at most once.
    while let Some(at) = queue.pop_front() {
        let Some(pkg) = lock.packages.get(at) else {
            continue;
        };
        let at_is_root = is_root_mask.get(at).copied().unwrap_or(false);
        for dep_id in pkg.deps.iter() {
            let dep = dep_id.index();
            if skip_node == Some(dep) {
                continue;
            }
            if at_is_root && skip_root_targets.and_then(|mask| mask.get(dep)).copied().unwrap_or(false) {
                continue;
            }
            if let Some(slot) = visited.get_mut(dep) {
                if !*slot {
                    *slot = true;
                    queue.push_back(dep);
                }
            }
        }
    }
}

/// Audits `lock` for direct and transitive crates.io dependencies replaceable by audited
/// first-party `bstd::*` batteries.
///
/// `members` names the workspace root packages to audit from; when empty, every
/// [`LockSource::Path`] package in `lock` is treated as a root (matching [`crate::audit`]).
pub fn audit_batteries(lock: &Lock<'_>, members: &[&str]) -> BatteryAuditReport using alloc: Alloc<'_> {
    let pkg_count = lock.packages.len();

    let mut is_root_mask = crate::scratch(alloc);
    is_root_mask.resize(pkg_count, false);
    let mut roots = crate::scratch(alloc);

    for ((idx, pkg), root_slot) in lock.packages.iter().enumerate().zip(is_root_mask.iter_mut()) {
        let is_root = pkg.source == LockSource::Path
            && (members.is_empty() || members.iter().any(|&member| member == pkg.name.as_str()));
        if is_root {
            *root_slot = true;
            roots.push(idx);
        }
    }

    // Every traversal drains its queue. Reuse its backing block and one exclusion mask
    // across every candidate, including when the caller supplies a bump allocator.
    let mut queue = LinearGuard::new(VecDeque::new(), |q: VecDeque<usize>| q.drop_with(alloc));
    let mut reachable_all = crate::scratch(alloc);
    reachable_all.resize(pkg_count, false);
    reachable_from(lock, &roots, &is_root_mask, None, None, &mut reachable_all, &mut queue);
    let mut remaining = crate::scratch(alloc);
    remaining.resize(pkg_count, false);

    // Direct dependency mask (edges out of any workspace root) and reverse-dependent adjacency.
    let mut is_direct_mask = crate::scratch(alloc);
    is_direct_mask.resize(pkg_count, false);
    let mut reverse_deps = LinearGuard::new(CapVec::with_capacity(pkg_count), |rows: CapVec<CapVec<usize>>| {
        rows.drop_with_alloc_elems(alloc);
    });
    for _ in 0..pkg_count {
        reverse_deps.push(CapVec::new());
    }

    for ((idx, pkg), (&is_reachable, &is_root)) in
        lock.packages.iter().enumerate().zip(reachable_all.iter().zip(is_root_mask.iter()))
    {
        if !is_reachable {
            continue;
        }
        for dep_id in pkg.deps.iter() {
            let dep = dep_id.index();
            if is_root {
                if let Some(slot) = is_direct_mask.get_mut(dep) {
                    *slot = true;
                }
            }
            if let Some(rev) = reverse_deps.get_mut(dep) {
                rev.push(idx);
            }
        }
    }

    let total_third_party_crates = lock
        .packages
        .iter()
        .zip(reachable_all.iter())
        .filter(|&(pkg, &is_reachable)| is_reachable && is_third_party(pkg))
        .count();

    let mut matched_direct_mask = crate::scratch(alloc);
    matched_direct_mask.resize(pkg_count, false);
    let mut findings = LinearGuard::new(CapVec::new(), |v: CapVec<BatteryFinding>| {
        v.drop_with_alloc_elems(alloc);
    });
    let mut replaceable_direct = 0usize;
    let mut replaceable_transitive = 0usize;

    for ((((idx, pkg), &is_reachable), &is_direct), direct_matched_slot) in lock
        .packages
        .iter()
        .enumerate()
        .zip(reachable_all.iter())
        .zip(is_direct_mask.iter())
        .zip(matched_direct_mask.iter_mut())
    {
        if !is_reachable || !pkg.source.is_crates_io() {
            continue;
        }
        let Some(replacement) = lookup_cargo_package(pkg.name.as_str()) else {
            continue;
        };

        if is_direct {
            *direct_matched_slot = true;
            replaceable_direct += 1;
        } else {
            replaceable_transitive += 1;
        }

        // Exact exclusive transitive count: third-party packages `v != idx` reachable in the
        // full graph that become unreachable when `idx` is removed.
        reachable_from(lock, &roots, &is_root_mask, Some(idx), None, &mut remaining, &mut queue);
        let exclusive_transitive_count = lock
            .packages
            .iter()
            .enumerate()
            .zip(reachable_all.iter().zip(remaining.iter()))
            .filter(|&((other_idx, other_pkg), (&was_reachable, &still_reachable))| {
                other_idx != idx && was_reachable && !still_reachable && is_third_party(other_pkg)
            })
            .count();

        let mut required_by = crate::scratch(alloc);
        if let Some(parents) = reverse_deps.get(idx) {
            required_by.extend_from_iter(
                parents
                    .iter()
                    .filter_map(|&parent_idx| lock.packages.get(parent_idx))
                    .map(named),
            );
            required_by.sort_unstable();
            required_by.dedup_with(drop);
        }

        // Grow before transferring ownership of the dependent names.
        findings.reserve(1);
        findings.push(BatteryFinding {
            package_name: pkg.name.as_str().to_owned(),
            version: pkg.version.to_string(),
            is_direct,
            bstd_path: replacement.bstd_path,
            leaf_crate: replacement.leaf_crate,
            category: replacement.category,
            std_drop_in: replacement.std_drop_in,
            note: replacement.note,
            exclusive_transitive_count,
            required_by: LinearGuard::dismiss(required_by),
        });
    }

    // Exact aggregate reduction when swapping all matched direct workspace dependencies.
    reachable_from(lock, &roots, &is_root_mask, None, Some(&matched_direct_mask), &mut remaining, &mut queue);
    let (eliminable_total_crates, eliminable_transitive_crates) = lock
        .packages
        .iter()
        .zip(reachable_all.iter().zip(remaining.iter().zip(matched_direct_mask.iter())))
        .filter(|&(pkg, (&was_reachable, (&still_reachable, _)))| {
            was_reachable && !still_reachable && is_third_party(pkg)
        })
        .fold((0usize, 0usize), |(total, transitive), (_, (_, (_, &is_matched_direct)))| {
            (total + 1, transitive + usize::from(!is_matched_direct))
        });

    findings.sort_by(|a, b| {
        b.is_direct
            .cmp(&a.is_direct)
            .then_with(|| b.exclusive_transitive_count.cmp(&a.exclusive_transitive_count))
            .then_with(|| a.package_name.cmp(&b.package_name))
            .then_with(|| a.version.cmp(&b.version))
            .then_with(|| a.required_by.cmp(&b.required_by))
    });

    BatteryAuditReport {
        total_third_party_crates,
        replaceable_direct,
        replaceable_transitive,
        eliminable_transitive_crates,
        eliminable_total_crates,
        findings: LinearGuard::dismiss(findings),
    }
}

fn put(map: &mut Map<Global>, key: &str, value: Value<Global>) {
    map.insert(blaze_own::String::from_str_in(key, Global), value);
}

fn text(s: &str) -> Value<Global> {
    s.to_value(Global)
}

impl ToValue<Global> for BatteryFinding {
    fn to_value(&self, _: Global) -> Value<Global> {
        let mut map = Map::with_capacity_in(10, Global);
        put(&mut map, "package_name", text(&self.package_name));
        put(&mut map, "version", text(&self.version));
        put(&mut map, "is_direct", Value::Bool(self.is_direct));
        put(&mut map, "bstd_path", text(self.bstd_path));
        put(&mut map, "leaf_crate", text(self.leaf_crate));
        put(&mut map, "category", text(self.category.as_str()));
        put(&mut map, "std_drop_in", Value::Bool(self.std_drop_in));
        put(&mut map, "note", text(self.note));
        put(&mut map, "exclusive_transitive_count", self.exclusive_transitive_count.to_value(Global));
        put(&mut map, "required_by", crate::report::texts(&self.required_by));
        Value::Map(map)
    }
}

impl ToValue<Global> for BatteryAuditReport {
    fn to_value(&self, _: Global) -> Value<Global> {
        let mut map = Map::with_capacity_in(7, Global);
        put(&mut map, "version", BATTERY_REPORT_VERSION.to_value(Global));
        put(&mut map, "total_third_party_crates", self.total_third_party_crates.to_value(Global));
        put(&mut map, "replaceable_direct", self.replaceable_direct.to_value(Global));
        put(&mut map, "replaceable_transitive", self.replaceable_transitive.to_value(Global));
        put(&mut map, "eliminable_transitive_crates", self.eliminable_transitive_crates.to_value(Global));
        put(&mut map, "eliminable_total_crates", self.eliminable_total_crates.to_value(Global));
        put(&mut map, "findings", self.findings.as_slice().to_value(Global));
        Value::Map(map)
    }
}

impl BatteryAuditReport {
    /// Formats the report in LLM-first `blaze-tab` format (compact tabular rows, zero ANSI
    /// escapes, lossless round-trip via `blaze_tab::read`). A depth refusal returns an error map.
    pub fn format_tab(&self) -> String {
        let alloc = Erased::new(Global);
        let options = blaze_tab::WriteOptions {
            keys: blaze_tab::KeyOrder::Insertion,
            ..blaze_tab::WriteOptions::PRETTY
        };
        match blaze_tab::write_with(&self.to_value(Global), options, alloc.handle()) {
            Ok(rendered) => rendered.as_str().to_owned(),
            Err(why) => format!("{{ok: false error: {:?}}}", why.to_string()),
        }
    }

    /// Formats the report as deterministic, single-line compact JSON (zero ANSI escapes,
    /// insertion-ordered keys matching declaration order), or an `ok: false` error object.
    pub fn format_json(&self) -> String {
        crate::report::report_json(&self.to_value(Global))
    }

    /// Formats a concise, zero-ANSI human summary showing direct replaceable crates, exact
    /// `bstd::*` replacements, and total crates.io packages eliminated.
    pub fn format_human(&self) -> String {
        let mut out = String::new();
        match self.format_human_into(&mut out) {
            Ok(()) => out,
            Err(why) => format!("Cannot format battery audit report: {why}"),
        }
    }

    /// Appends [`Self::format_human`] into any `core::fmt::Write` sink.
    pub fn format_human_into(&self, out: &mut impl fmt::Write) -> fmt::Result {
        let plural = |n: usize, one: &str| if n == 1 { format!("1 {one}") } else { format!("{n} {one}s") };

        if self.findings.is_empty() {
            return writeln!(
                out,
                "blaze audit batteries: 0 replaceable crates across {} third-party {}",
                self.total_third_party_crates,
                if self.total_third_party_crates == 1 { "crate" } else { "crates" }
            );
        }

        let eliminable_direct = self.eliminable_total_crates.saturating_sub(self.eliminable_transitive_crates);
        writeln!(
            out,
            "blaze audit batteries: {} replaceable ({} direct, {} transitive); swapping direct deps eliminates {} of {} third-party {} ({} direct + {} transitive)",
            plural(self.findings.len(), "crate"),
            self.replaceable_direct,
            self.replaceable_transitive,
            self.eliminable_total_crates,
            self.total_third_party_crates,
            if self.total_third_party_crates == 1 { "crate" } else { "crates" },
            eliminable_direct,
            self.eliminable_transitive_crates,
        )?;

        let mut direct_findings = self.findings.iter().filter(|finding| finding.is_direct).peekable();
        if direct_findings.peek().is_some() {
            writeln!(out, "\ndirect replacements:")?;
            for finding in direct_findings {
                write_finding_line(out, finding)?;
            }
        }

        let mut transitive_findings = self.findings.iter().filter(|finding| !finding.is_direct).peekable();
        if transitive_findings.peek().is_some() {
            writeln!(out, "\ntransitive replacements:")?;
            for finding in transitive_findings {
                write_finding_line(out, finding)?;
            }
        }

        Ok(())
    }
}

fn write_finding_line(out: &mut impl fmt::Write, finding: &BatteryFinding) -> fmt::Result {
    write!(
        out,
        "  {} {} -> {} (leaf: {}, {}",
        finding.package_name,
        finding.version,
        finding.bstd_path,
        finding.leaf_crate,
        finding.category.as_str(),
    )?;
    if finding.std_drop_in {
        out.write_str(", std drop-in")?;
    }
    out.write_char(')')?;
    if finding.exclusive_transitive_count > 0 {
        write!(
            out,
            " [eliminates +{} exclusive transitive]",
            finding.exclusive_transitive_count
        )?;
    }
    out.write_char('\n')?;
    if !finding.required_by.is_empty() {
        writeln!(out, "    required by: {}", finding.required_by.join(", "))?;
    }
    writeln!(out, "    {}", finding.note)
}

#[cfg(test)]
mod tests {
    use alloc::vec;
    use alloc::vec::Vec;

    use blaze_manifest::lock::Lock;

    use super::*;

    fn report_for(lock: &Lock<'_>, members: &[&str]) -> LinearGuard<BatteryAuditReport, fn(BatteryAuditReport)> {
        let report = with alloc = blaze_own::testing::heap().alloc() { audit_batteries(lock, members) };
        LinearGuard::new(report, |it: BatteryAuditReport| it.drop_with(blaze_own::testing::heap().alloc()))
    }

    const REGISTRY: &str = "registry+https://github.com/rust-lang/crates.io-index";
    const SPARSE_REGISTRY: &str = "sparse+https://index.crates.io/";
    const SUM: &str = "0000000000000000000000000000000000000000000000000000000000000000";

    fn read_lock(text: &str) -> Lock<'static> {
        Lock::read(text.as_bytes(), blaze_own::testing::heap().alloc()).unwrap()
    }

    fn path_pkg(name: &str, version: &str, deps: &[&str]) -> String {
        with_deps(format!("[[package]]\nname = \"{name}\"\nversion = \"{version}\"\n"), deps)
    }

    fn crates_io_pkg(name: &str, version: &str, deps: &[&str]) -> String {
        crates_io_pkg_with_registry(REGISTRY, name, version, deps)
    }

    fn crates_io_pkg_with_registry(registry: &str, name: &str, version: &str, deps: &[&str]) -> String {
        let s = format!(
            "[[package]]\nname = \"{name}\"\nversion = \"{version}\"\nsource = \"{registry}\"\nchecksum = \"{SUM}\"\n"
        );
        with_deps(s, deps)
    }

    fn with_deps(mut s: String, deps: &[&str]) -> String {
        if !deps.is_empty() {
            s.push_str("dependencies = [\n");
            for dep in deps {
                s.push_str(" \"");
                s.push_str(dep);
                s.push_str("\",\n");
            }
            s.push_str("]\n");
        }
        s
    }

    fn assemble_lock(blocks: &[String], order: &[usize]) -> Lock<'static> {
        let mut text = "version = 4\n".to_owned();
        for &idx in order {
            text.push('\n');
            text.push_str(&blocks[idx]);
        }
        read_lock(&text)
    }

    #[test]
    fn lookup_cargo_package_normalizes_kebab_case_and_rejects_unknown() {
        for (kebab, expected_crate, expected_bstd) in [
            ("ed25519-dalek", "ed25519_dalek", "bstd::crypto::ed25519"),
            ("pulldown-cmark", "pulldown_cmark", "bstd::markdown"),
            ("totp-rs", "totp_rs", "bstd::otp"),
            ("unicode-segmentation", "unicode_segmentation", "bstd::unicode"),
            ("serde-json", "serde_json", "bstd::json"),
            ("serde_json", "serde_json", "bstd::json"),
            ("aho-corasick", "aho_corasick", "bstd::automaton"),
            ("percent-encoding", "percent_encoding", "bstd::query"),
        ] {
            let entry = lookup_cargo_package(kebab)
                .unwrap_or_else(|| panic!("expected battery replacement for `{kebab}`"));
            assert_eq!(entry.external_crate, expected_crate);
            assert_eq!(entry.bstd_path, expected_bstd, "unexpected bstd_path for `{kebab}`");
        }

        // Every entry in the canonical registry resolves in both snake_case and kebab-case.
        for entry in BATTERY_REPLACEMENTS {
            assert_eq!(lookup_cargo_package(entry.external_crate), Some(entry));
            let kebab = entry.external_crate.replace('_', "-");
            assert_eq!(lookup_cargo_package(&kebab), Some(entry));
        }

        for unknown in [
            "",
            "tokio",
            "serde",
            "anyhow",
            "blaze-audit",
            "SERDE-JSON",
            "Ed25519-Dalek",
            "a-package-name-way-longer-than-any-registered-battery-entry",
        ] {
            assert_eq!(lookup_cargo_package(unknown), None, "unexpected match for `{unknown}`");
        }
    }

    fn diamond_blocks() -> Vec<String, Global> {
        let mut blocks = Vec::new_in(Global);
        blocks.extend([
            // 0: root workspace member
            path_pkg("app", "0.1.0", &["serde_json", "flate2", "zip", "custom-parser"]),
            // 1: replaceable direct -> 2 exclusive (itoa, ryu) + 1 shared with unreplaceable (memchr)
            crates_io_pkg("serde_json", "1.0.132", &["itoa", "ryu", "memchr"]),
            // 2, 3: exclusive transitive behind serde_json
            crates_io_pkg("itoa", "1.0.11", &[]),
            crates_io_pkg("ryu", "1.0.18", &[]),
            // 4: shared between serde_json (replaceable) and custom-parser (unreplaceable)
            crates_io_pkg_with_registry(SPARSE_REGISTRY, "memchr", "2.7.4", &[]),
            // 5: replaceable direct -> exclusive chain (miniz_oxide -> adler2) + shared with zip (crc32fast)
            crates_io_pkg("flate2", "1.0.34", &["miniz_oxide", "crc32fast"]),
            // 6: replaceable transitive -> exclusive (adler2)
            crates_io_pkg("miniz_oxide", "0.8.0", &["adler2"]),
            // 7: transitive behind miniz_oxide
            crates_io_pkg("adler2", "2.0.0", &[]),
            // 8: shared ONLY between two replaceable direct deps (flate2 & zip)
            crates_io_pkg("crc32fast", "1.4.2", &[]),
            // 9: replaceable direct -> 1 exclusive (zip-helper) + shared with flate2 (crc32fast)
            crates_io_pkg("zip", "2.2.0", &["crc32fast", "zip-helper"]),
            // 10: exclusive transitive behind zip
            crates_io_pkg("zip-helper", "0.1.0", &[]),
            // 11: unreplaceable direct -> shares memchr + owns custom-leaf
            crates_io_pkg("custom-parser", "0.4.0", &["memchr", "custom-leaf"]),
            // 12: transitive behind unreplaceable custom-parser
            crates_io_pkg("custom-leaf", "0.1.0", &[]),
        ]);
        blocks
    }

    #[test]
    fn diamond_and_exclusive_transitive_counts_are_exact() {
        let blocks = diamond_blocks();
        let order: alloc::vec::Vec<usize> = (0..blocks.len()).collect();
        let lock = assemble_lock(&blocks, &order);
        let report = report_for(&lock, &[]);

        // 12 third-party crates total (everything except path root `app`).
        assert_eq!(report.total_third_party_crates, 12);
        // Direct replaceable: flate2, serde_json, zip.
        assert_eq!(report.replaceable_direct, 3);
        // Transitive replaceable: crc32fast, memchr, miniz_oxide.
        assert_eq!(report.replaceable_transitive, 3);
        assert_eq!(report.findings.len(), 6);

        // Swapping all 3 direct deps eliminates:
        //   direct (3): serde_json, flate2, zip
        //   transitive (6): itoa, ryu, miniz_oxide, adler2, crc32fast, zip-helper
        // Still kept (3): custom-parser, memchr, custom-leaf
        // Notice: crc32fast is counted ONCE (not double-counted), and memchr is NOT falsely counted!
        assert_eq!(report.eliminable_transitive_crates, 6);
        assert_eq!(report.eliminable_total_crates, 9);

        // Exact deterministic order: (is_direct desc, exclusive_transitive_count desc, package_name asc).
        // Direct ties at count=2: "flate2" < "serde_json", then "zip" (count=1).
        // Transitive: "miniz_oxide" (count=1, dominates adler2), then ties at count=0: "crc32fast" < "memchr".
        let summary: alloc::vec::Vec<(&str, bool, usize)> = report
            .findings
            .iter()
            .map(|f| (f.package_name.as_str(), f.is_direct, f.exclusive_transitive_count))
            .collect();
        assert_eq!(
            summary,
            vec![
                ("flate2", true, 2),
                ("serde_json", true, 2),
                ("zip", true, 1),
                ("miniz_oxide", false, 1),
                ("crc32fast", false, 0),
                ("memchr", false, 0),
            ]
        );

        let crc = report.findings.iter().find(|f| f.package_name == "crc32fast").unwrap();
        assert_eq!(crc.required_by, ["flate2 1.0.34", "zip 2.2.0"]);
        let memchr = report.findings.iter().find(|f| f.package_name == "memchr").unwrap();
        assert_eq!(memchr.required_by, ["custom-parser 0.4.0", "serde_json 1.0.132"]);
    }

    #[test]
    fn direct_dep_also_needed_by_unreplaceable_crate_is_not_falsely_eliminable() {
        let mut blocks = Vec::new_in(Global);
        blocks.extend([
            path_pkg("app", "0.1.0", &["ed25519-dalek", "third-party-auth"]),
            crates_io_pkg("ed25519-dalek", "2.1.1", &["curve25519-dalek"]),
            crates_io_pkg("curve25519-dalek", "4.1.3", &[]),
            crates_io_pkg("third-party-auth", "0.5.0", &["ed25519-dalek"]),
        ]);
        let lock = assemble_lock(&blocks, &[0, 1, 2, 3]);
        let report = report_for(&lock, &[]);

        assert_eq!(report.total_third_party_crates, 3);
        assert_eq!(report.replaceable_direct, 1);
        assert_eq!(report.replaceable_transitive, 0);
        // Removing ed25519-dalek as a node would remove curve25519-dalek (strictly dominated).
        assert_eq!(report.findings[0].package_name, "ed25519-dalek");
        assert_eq!(report.findings[0].exclusive_transitive_count, 1);
        assert_eq!(report.findings[0].required_by, ["app 0.1.0", "third-party-auth 0.5.0"]);
        // Swapping ONLY app's direct dep cannot eliminate ed25519-dalek while third-party-auth needs it.
        assert_eq!(report.eliminable_transitive_crates, 0);
        assert_eq!(report.eliminable_total_crates, 0);
    }

    #[test]
    fn formats_are_deterministic_roundtrip_and_ansi_free() {
        let blocks = diamond_blocks();
        let forward: alloc::vec::Vec<usize> = (0..blocks.len()).collect();
        let reverse: alloc::vec::Vec<usize> = (0..blocks.len()).rev().collect();

        let report_a = report_for(&assemble_lock(&blocks, &forward), &[]);
        let report_b = report_for(&assemble_lock(&blocks, &reverse), &[]);
        assert_eq!(*report_a, *report_b);

        let tab_a = report_a.format_tab();
        let tab_b = report_b.format_tab();
        assert_eq!(tab_a, tab_b);
        assert!(!tab_a.contains('\x1b'), "blaze-tab output must contain zero ANSI escapes");
        assert!(tab_a.contains("[[package_name "), "expected blaze-tab table header:\n{tab_a}");

        // Lossless blaze-tab round-trip check.
        let alloc = Erased::new(Global);
        let parsed_tab = blaze_tab::read(tab_a.as_bytes(), blaze_tab::Limits::SHIPPED, alloc.handle())
            .unwrap_or_else(|why| panic!("format_tab produced invalid blaze-tab: {why}\n{tab_a}"));
        let tab_map = parsed_tab.as_map().expect("top-level blaze-tab map");
        assert_eq!(tab_map.get("version").and_then(Value::as_u64), Some(u64::from(BATTERY_REPORT_VERSION)));
        assert_eq!(tab_map.get("total_third_party_crates").and_then(Value::as_u64), Some(12));
        assert_eq!(tab_map.get("replaceable_direct").and_then(Value::as_u64), Some(3));
        assert_eq!(tab_map.get("replaceable_transitive").and_then(Value::as_u64), Some(3));
        assert_eq!(tab_map.get("eliminable_transitive_crates").and_then(Value::as_u64), Some(6));
        assert_eq!(tab_map.get("eliminable_total_crates").and_then(Value::as_u64), Some(9));
        let tab_findings = tab_map.get("findings").and_then(Value::as_list).expect("findings table");
        assert_eq!(tab_findings.len(), 6);
        assert_eq!(
            tab_findings[0].as_map().and_then(|m| m.get("package_name")).and_then(Value::as_str),
            Some("flate2")
        );

        let json_a = report_a.format_json();
        let json_b = report_b.format_json();
        assert_eq!(json_a, json_b);
        assert!(!json_a.contains('\x1b'), "JSON output must contain zero ANSI escapes");
        assert!(!json_a.contains('\n'), "JSON output should be compact single-line");

        // Lossless blaze-json round-trip check.
        let parsed_json = blaze_json::read_in(json_a.as_bytes(), blaze_json::Limits::SHIPPED, Global)
            .unwrap_or_else(|why| panic!("format_json produced invalid JSON: {why}\n{json_a}"));
        let json_map = parsed_json.as_map().expect("top-level JSON object");
        assert_eq!(json_map.get("eliminable_transitive_crates").and_then(Value::as_u64), Some(6));
        assert_eq!(json_map.get("eliminable_total_crates").and_then(Value::as_u64), Some(9));
        assert_eq!(json_map.get("findings").and_then(Value::as_list).map(|l| l.len()), Some(6));

        let human_a = report_a.format_human();
        let human_b = report_b.format_human();
        assert_eq!(human_a, human_b);
        assert!(!human_a.contains('\x1b'), "human output must contain zero ANSI escapes");
        for expected in [
            "6 crates replaceable (3 direct, 3 transitive)",
            "eliminates 9 of 12 third-party crates (3 direct + 6 transitive)",
            "flate2 1.0.34 -> bstd::",
            "serde_json 1.0.132 -> bstd::json",
            "zip 2.2.0 -> bstd::",
            "direct replacements:",
            "transitive replacements:",
        ] {
            assert!(human_a.contains(expected), "missing `{expected}` in:\n{human_a}");
        }
    }

    #[test]
    fn workspace_path_crates_ignored_and_members_filter_subgraph() {
        let mut blocks = Vec::new_in(Global);
        blocks.extend([
            path_pkg("member-a", "0.1.0", &["hex", "pulldown-cmark"]),
            path_pkg("member-b", "0.1.0", &["totp-rs"]),
            // Workspace-local path crate whose name collides with a battery entry: must NOT match.
            path_pkg("hex", "0.1.0", &[]),
            crates_io_pkg("pulldown-cmark", "0.12.2", &[]),
            crates_io_pkg("totp-rs", "5.6.0", &[]),
        ]);
        let lock = assemble_lock(&blocks, &[0, 1, 2, 3, 4]);

        let only_a = report_for(&lock, &["member-a"]);
        assert_eq!(only_a.total_third_party_crates, 1);
        assert_eq!(only_a.replaceable_direct, 1);
        assert_eq!(only_a.findings.len(), 1);
        assert_eq!(only_a.findings[0].package_name, "pulldown-cmark");

        let clean_lock = assemble_lock(&[path_pkg("solo", "0.1.0", &["hex"]), path_pkg("hex", "0.1.0", &[])], &[0, 1]);
        let clean = report_for(&clean_lock, &[]);
        assert_eq!(clean.total_third_party_crates, 0);
        assert!(clean.findings.is_empty());
        assert!(clean.format_human().contains("0 replaceable crates across 0 third-party crates"));
    }
}
