//! Cargo dependency retention and lossless manifest updates.

use alloc::{borrow::ToOwned, collections::BTreeSet, format, string::String, vec::Vec};

use blaze_own::Alloc;
use blaze_toml::{Document, Item, Limits, Origin};

use super::{SpanEdit, try_apply_span_edits};

/// Aliases and optional dependencies have independent local names and feature
/// edges. A package-level path mapping cannot discharge those obligations.
pub(super) fn protected_packages(src: &str, alloc: Alloc<'_>) -> Result<BTreeSet<String>, blaze_toml::Error> {
    Document::with_parsed(src, Limits::CARGO, alloc, |doc| protected_in(doc.root(), "dependencies"))
}

fn protected_in(root: Item<'_, '_, '_>, section: &str) -> BTreeSet<String> {
    let mut protected = BTreeSet::new();
    let mut feature_deps = BTreeSet::new();
    if let Some(features) = root.get("features") {
        for feature in features.children() {
            for entry in feature.children() {
                if let Some(value) = entry.as_str() {
                    let dep = value.split('/').next().unwrap_or(value).trim_end_matches('?');
                    feature_deps.insert(dep.strip_prefix("dep:").unwrap_or(dep).to_owned());
                }
            }
        }
    }
    if let Some(targets) = root.get("target") {
        for target in targets.children() {
            if let Some(deps) = target.get(section) {
                for item in deps.children() {
                    let package = item.get("package").and_then(|p| p.as_str()).unwrap_or(item.key());
                    protected.insert(package.to_owned());
                }
            }
        }
    }
    if let Some(deps) = root.get(section) {
        for item in deps.children() {
            let package = item.get("package").and_then(|p| p.as_str()).unwrap_or(item.key());
            if package != item.key() || feature_deps.contains(item.key())
                || item.get("workspace").and_then(|p| p.as_bool()) == Some(true)
                || item.get("optional").and_then(|p| p.as_bool()) == Some(true)
            {
                protected.insert(package.to_owned());
            }
        }
    }
    protected
}

/// Set the package's Blaze edition and rewrite dependencies using `blaze_toml::Document` spans.
/// The document uses `alloc` for scratch storage only. Virtual workspaces stay unchanged.
#[expect(
    clippy::too_many_arguments,
    reason = "single manifest transformation entry point covering normal deps, build deps, bstd features, and blaze C units"
)]
pub fn rewrite_manifest(
    src: &str,
    remove_deps: &[String],
    remove_build_deps: &[String],
    add_bstd: bool,
    bstd_path: Option<&str>,
    bstd_features: &[String],
    extra_blaze_crates: &[String],
    blaze_c_section: Option<&str>,
    alloc: Alloc<'_>,
) -> String {
    // Validate the fragment in isolation. A comment or root key would attach
    // to the previous table and leave no marker for the next conversion.
    if let Some(section) = blaze_c_section {
        let valid = Document::with_parsed(section, Limits::CARGO, alloc, |doc| {
            let mut node = doc.root();
            for key in ["package", "metadata", "blaze", "c"] {
                if node.len() != 1 {
                    return false;
                }
                let Some(child) = node.get(key) else { return false };
                node = child;
            }
            node.is_table() && node.origin() == blaze_toml::Origin::Header
        });
        if !matches!(valid, Ok(true)) {
            return src.to_owned();
        }
    }
    // Edition and removal spans belong to the original document only.
    let Ok(Some(mut current)) = Document::with_parsed(src, Limits::CARGO, alloc, |doc| {
        if doc.root().get("workspace").is_some() && doc.root().get("package").is_none() {
            return None;
        }
        let mut edits = Vec::new();
        if let Some(package) = doc.root().get("package") {
            set_package_edition(src, package, &mut edits)?;
        }
        for (section, names) in [("dependencies", remove_deps), ("build-dependencies", remove_build_deps)] {
            let Some(table) = doc.root().get(section) else { continue };
            if !table.is_table() {
                return None;
            }
            let mut packages: BTreeSet<&str> = names.iter().map(String::as_str).collect();
            if !packages.is_empty() {
                for package in protected_in(doc.root(), section) {
                    packages.remove(package.as_str());
                }
            }
            let mut inline = Vec::new();
            for item in table.children() {
                if !item.is_table() && item.as_str().is_none() {
                    return None;
                }
                if item.get("package").is_some_and(|p| p.as_str().is_none()) {
                    return None;
                }
                // Decisions are keyed by package. An unrelated package can reuse a
                // removed package's name as its local alias.
                let package = item.get("package").and_then(|p| p.as_str()).unwrap_or(item.key());
                let remove = packages.contains(package);
                if table.origin() == Origin::Inline {
                    inline.push((item, remove));
                } else if remove {
                    remove_item_lines(src, item, &mut edits)?;
                }
            }
            if inline.iter().any(|&(_, remove)| remove) {
                remove_inline_dependencies(src, table, &inline, &mut edits)?;
            }
        }
        try_apply_span_edits(src, edits)
    }) else {
        return src.to_owned();
    };

    let Ok((has_c, features)) = Document::with_parsed(&current, Limits::CARGO, alloc, |doc| {
        let features = doc.root().get("dependencies")
            .and_then(|table| table.get("bstd").or_else(|| table.get("blaze-std")))
            .map(|dep| {
                let mut present = BTreeSet::new();
                let array = dep.get("features").map(|items| {
                    for item in items.children() {
                        if let Some(name) = item.as_str() {
                            present.insert(name.to_owned());
                        }
                    }
                    let valid = items.is_array() && items.origin() == blaze_toml::Origin::Value
                        && items.children().all(|item| item.as_str().is_some());
                    (valid, items.span(), items.is_empty())
                });
                let in_inline = dep.parent().is_some_and(|p| p.origin() == Origin::Inline);
                (dep.origin(), dep.span(), dep.is_empty(), in_inline, array, present)
            });
        let has_c = doc.root().get("package")
            .and_then(|item| item.get("metadata"))
            .and_then(|item| item.get("blaze"))
            .and_then(|item| item.get("c"))
            .is_some();
        (has_c, features)
    }) else {
        return src.to_owned();
    };

    let requested: BTreeSet<&str> = bstd_features.iter().map(String::as_str).collect();
    // Add only missing features, retaining comments and the spelling of
    // existing entries. Subtables can precede their parent's header.
    if let Some((kind, range, empty, in_inline, array, present)) = features {
        let missing: Vec<String> = requested.iter().copied()
            .filter(|name| add_bstd && !present.contains(*name))
            .map(toml_string)
            .collect();
        if !missing.is_empty() {
            let values = missing.join(", ");
            if let Some((valid, span, empty)) = array {
                if !valid {
                    return src.to_owned();
                }
                let comma = if empty { "" } else { ", " };
                let Some(pos) = after_open(&current, span, '[') else { return src.to_owned() };
                current.insert_str(pos, &format!("{values}{comma}"));
            } else {
                let entry = format!("features = [{values}]");
                match kind {
                    Origin::Inline => {
                        let comma = if empty { "" } else { ", " };
                        let Some(pos) = after_open(&current, range, '{') else { return src.to_owned() };
                        current.insert_str(pos, &format!("{entry}{comma}"));
                    }
                    Origin::Header => {
                        let Some(edit) = after_header(&current, range.end, &entry) else { return src.to_owned() };
                        current.insert_str(edit.start, &edit.replacement);
                    }
                    Origin::Dotted if in_inline => {
                        let Some(key) = current.get(range.clone()) else { return src.to_owned() };
                        let addition = format!("{key}.{entry}, ");
                        current.insert_str(range.start, &addition);
                    }
                    Origin::Dotted => {
                        let Some(prefix) = current.get(..range.end) else { return src.to_owned() };
                        let line = prefix.rsplit_once('\n').map_or(prefix, |(_, tail)| tail);
                        let key = line.trim_start_matches('\u{feff}');
                        let Some(pos) = range.end.checked_sub(key.len()) else { return src.to_owned() };
                        let addition = format!("{key}.{entry}\n");
                        current.insert_str(pos, &addition);
                    }
                    Origin::Value => {
                        let Some(version) = current.get(range.clone()) else { return src.to_owned() };
                        let spec = format!("{{ version = {version}, {entry} }}");
                        current.replace_range(range, &spec);
                    }
                    Origin::Implicit => return src.to_owned(),
                }
            }
        }
    }

    let Ok((origin, span, mut keys, bstd_key)) = Document::with_parsed(&current, Limits::CARGO, alloc, |doc| {
        // A workspace root can itself be a package. Inheritance uses the
        // workspace dependency key, even when the library is named bstd.
        let workspace = doc.root().get("workspace").and_then(|ws| ws.get("dependencies"));
        let bstd_key = if bstd_path.is_none() && workspace.is_some_and(|deps| {
            deps.get("blaze-std").is_some() && deps.get("bstd").is_none()
        }) {
            "blaze-std"
        } else {
            "bstd"
        };
        if let Some(table) = doc.root().get("dependencies") {
            let keys: BTreeSet<String> = table.children().map(|item| item.key().to_owned()).collect();
            (table.origin(), table.span(), keys, bstd_key)
        } else {
            (Origin::Implicit, 0..0, BTreeSet::new(), bstd_key)
        }
    }) else {
        return src.to_owned();
    };
    let had_entries = !keys.is_empty();
    let mut additions = Vec::new();
    if add_bstd && !keys.contains("blaze-std") && !keys.contains("bstd") {
        keys.insert(bstd_key.to_owned());
        let mut spec = match bstd_path {
            Some(path) => format!("package = \"blaze-std\", path = {}", toml_string(path)),
            None => "workspace = true".to_owned(),
        };
        if !requested.is_empty() {
            let features: Vec<String> = requested.into_iter().map(toml_string).collect();
            spec.push_str(", features = [");
            spec.push_str(&features.join(", "));
            spec.push(']');
        }
        additions.push(format!("{bstd_key} = {{ {spec} }}"));
    }
    for extra in extra_blaze_crates.iter().collect::<BTreeSet<_>>() {
        if keys.insert(extra.clone()) {
            let key = if !extra.is_empty() && extra.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_')) {
                extra.clone()
            } else {
                toml_string(extra)
            };
            additions.push(format!("{key} = {{ workspace = true }}"));
        }
    }
    if !additions.is_empty() {
        match origin {
            Origin::Header => {
                // Only the parser can tell a header from text in a multiline value.
                // Insert immediately after its physical line, including any comment.
                let Some(edit) = after_header(&current, span.end, &additions.join("\n")) else {
                    return src.to_owned();
                };
                current.insert_str(edit.start, &edit.replacement);
            }
            Origin::Implicit => {
                current.push_str("\n[dependencies]\n");
                current.push_str(&additions.join("\n"));
                current.push('\n');
            }
            Origin::Dotted => {
                let mut entries = String::new();
                for entry in additions {
                    entries.push_str("dependencies.");
                    entries.push_str(&entry);
                    entries.push('\n');
                }
                let pos = current.strip_prefix('\u{feff}').map_or(0, |_| '\u{feff}'.len_utf8());
                current.insert_str(pos, &entries);
            }
            Origin::Inline => {
                let mut entries = additions.join(", ");
                if had_entries {
                    entries.push_str(", ");
                }
                let Some(pos) = after_open(&current, span, '{') else { return src.to_owned() };
                current.insert_str(pos, &entries);
            }
            Origin::Value => return src.to_owned(),
        }
    }

    if let Some(section) = blaze_c_section {
        if !has_c {
            current.push_str("\n\n");
            current.push_str(section);
        }
    }
    // Never publish half a transaction if the final combination is invalid.
    match Document::with_parsed(&current, Limits::CARGO, alloc, |_| ()) {
        Ok(()) => current,
        Err(_) => src.to_owned(),
    }
}

// The apps workspace uses blaze-toml's reader without the optional data/editor feature.
// A dotted table can have unrelated assignments between its fields. Delete only
// physical headers and assignments, using the value end to skip multiline content.
fn remove_item_lines(src: &str, item: Item<'_, '_, '_>, edits: &mut Vec<SpanEdit>) -> Option<()> {
    let mut pending = Vec::from([item]);
    while let Some(node) = pending.pop() {
        match node.origin() {
            Origin::Header | Origin::Dotted | Origin::Implicit => {
                pending.extend(node.children());
                if node.origin() != Origin::Header || node.is_array() {
                    continue;
                }
            }
            Origin::Inline | Origin::Value => {}
        }
        // A subtable may have introduced the key before its own header.
        // Only the header span moves when an implicit table becomes explicit.
        let anchor = if node.origin() == Origin::Header { node.span().start } else { node.key_span().start };
        let prefix = src.get(..anchor)?;
        let start = match prefix.rfind('\n') {
            Some(pos) => pos + 1,
            None if src.starts_with('\u{feff}') => '\u{feff}'.len_utf8(),
            None => 0,
        };
        let after = node.span().end;
        let end = src.get(after..)?.find('\n').map_or(src.len(), |pos| after + pos + 1);
        edits.push(SpanEdit { start, end, replacement: String::new() });
    }
    Some(())
}

// Give each separator to the entry on its left. A kept entry needs its comma
// only if another kept entry follows. Adjacent removals never share a comma.
fn remove_inline_dependencies(
    src: &str,
    table: Item<'_, '_, '_>,
    entries: &[(Item<'_, '_, '_>, bool)],
    edits: &mut Vec<SpanEdit>,
) -> Option<()> {
    let mut next = table.span().end.checked_sub(1)?;
    let mut kept_after = false;
    for &(item, remove) in entries.iter().rev() {
        // Dotted siblings may be interleaved and have no single assignment span.
        if item.origin() == Origin::Dotted {
            return None;
        }
        let start = item.key_span().start;
        let end = item.span().end;
        if remove {
            edits.push(SpanEdit { start, end, replacement: String::new() });
        }
        if remove || !kept_after {
            let mut comment = false;
            for (offset, byte) in src.get(end..next)?.bytes().enumerate() {
                match byte {
                    b'#' => comment = true,
                    b'\n' => comment = false,
                    b',' if !comment => {
                        let comma = end + offset;
                        edits.push(SpanEdit { start: comma, end: comma + 1, replacement: String::new() });
                        break;
                    }
                    _ => {}
                }
            }
        }
        kept_after |= !remove;
        next = start;
    }
    Some(())
}

fn after_open(text: &str, span: core::ops::Range<usize>, open: char) -> Option<usize> {
    let start = span.start;
    text.get(span)?.strip_prefix(open)?;
    start.checked_add(open.len_utf8())
}

fn after_header(text: &str, end: usize, entries: &str) -> Option<SpanEdit> {
    let (pos, prefix) = match text.get(end..)?.find('\n') {
        Some(offset) => (end.checked_add(offset)?.checked_add(1)?, ""),
        None => (text.len(), "\n"),
    };
    Some(SpanEdit { start: pos, end: pos, replacement: format!("{prefix}{entries}\n") })
}

// Override inherited editions locally so unselected workspace members keep their edition.
fn set_package_edition(src: &str, package: Item<'_, '_, '_>, edits: &mut Vec<SpanEdit>) -> Option<()> {
    const EDITION: &str = "\"blaze-2026.11\"";
    if !package.is_table() {
        return None;
    }
    if let Some(edition) = package.get("edition") {
        if edition.as_str().is_some() {
            let span = edition.span();
            if src.get(span.clone())? != EDITION {
                edits.push(SpanEdit { start: span.start, end: span.end, replacement: EDITION.to_owned() });
            }
            return Some(());
        }
        let workspace = edition.get("workspace")?;
        if edition.len() != 1 || workspace.as_bool() != Some(true) {
            return None;
        }
        match edition.origin() {
            Origin::Dotted | Origin::Inline => {
                // A dotted table's own span covers only its first key.
                let end = if edition.origin() == Origin::Dotted { workspace.span().end } else { edition.span().end };
                edits.push(SpanEdit {
                    start: edition.key_span().start, end, replacement: format!("edition = {EDITION}"),
                });
                return Some(());
            }
            Origin::Header => remove_item_lines(src, edition, edits)?,
            Origin::Implicit | Origin::Value => return None,
        }
    }
    let entry = format!("edition = {EDITION}");
    edits.push(match package.origin() {
        Origin::Header => after_header(src, package.span().end, &entry)?,
        Origin::Dotted | Origin::Implicit => {
            let pos = src.strip_prefix('\u{feff}').map_or(0, |_| '\u{feff}'.len_utf8());
            SpanEdit { start: pos, end: pos, replacement: format!("package.{entry}\n") }
        }
        Origin::Inline => {
            let pos = after_open(src, package.span(), '{')?;
            let comma = if package.is_empty() { "" } else { ", " };
            SpanEdit { start: pos, end: pos, replacement: format!("{entry}{comma}") }
        }
        Origin::Value => return None,
    });
    Some(())
}

/// A single TOML basic string, also usable as a quoted key. Rust's debug
/// escaping uses \xNN and \u{...}, which TOML does not accept.
pub(crate) fn toml_string(value: &str) -> String {
    let mut quoted = String::from("\"");
    for ch in value.chars() {
        match ch {
            '"' => quoted.push_str("\\\""),
            '\\' => quoted.push_str("\\\\"),
            '\n' => quoted.push_str("\\n"),
            '\r' => quoted.push_str("\\r"),
            '\t' => quoted.push_str("\\t"),
            '\0'..='\u{8}' | '\u{b}' | '\u{c}' | '\u{e}'..='\u{1f}' | '\u{7f}' => {
                quoted.push_str(&format!("\\u{:04X}", u32::from(ch)));
            }
            other => quoted.push(other),
        }
    }
    quoted.push('"');
    quoted
}
