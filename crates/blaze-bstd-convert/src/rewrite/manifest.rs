//! Cargo dependency retention and lossless manifest updates.

use alloc::{borrow::ToOwned, collections::BTreeSet, format, string::String, vec::Vec};
use core::fmt::Write as _;

use blaze_own::Alloc;
use blaze_toml::{Document, Edit, Limits};

/// Aliases and optional dependencies have independent local names and feature
/// edges. A package-level path mapping cannot discharge those obligations.
pub(super) fn protected_packages(src: &str, alloc: Alloc<'_>) -> Result<BTreeSet<String>, blaze_toml::Error> {
    Document::with_parsed(src, Limits::CARGO, alloc, |doc| {
        let mut protected = BTreeSet::new();
        let mut feature_deps = BTreeSet::new();
        if let Some(features) = doc.root().get("features") {
            for feature in features.children() {
                for entry in feature.children() {
                    if let Some(value) = entry.as_str() {
                        let dep = value.split('/').next().unwrap_or(value).trim_end_matches('?');
                        feature_deps.insert(dep.strip_prefix("dep:").unwrap_or(dep).to_owned());
                    }
                }
            }
        }
        if let Some(targets) = doc.root().get("target") {
            for target in targets.children() {
                if let Some(deps) = target.get("dependencies") {
                    for item in deps.children() {
                        let package = item.get("package").and_then(|p| p.as_str()).unwrap_or(item.key());
                        protected.insert(package.to_owned());
                    }
                }
            }
        }
        if let Some(deps) = doc.root().get("dependencies") {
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
    })
}

/// Losslessly rewrite a crate's `Cargo.toml` using `blaze-toml::Document` + `Edit`, the
/// document parsed and edited in `alloc` (scratch: nothing made in it outlives the call).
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
    // Finish removals first. Their spans belong to the original document only.
    let Ok(Some(mut current)) = Document::with_parsed(src, Limits::CARGO, alloc, |doc| {
        let mut edit = Edit::new_in(doc, alloc);
        for (section, names) in [("dependencies", remove_deps), ("build-dependencies", remove_build_deps)] {
            let Some(table) = doc.root().get(section) else { continue };
            if !table.is_table() {
                return None;
            }
            let packages: BTreeSet<&str> = names.iter().map(String::as_str).collect();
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
                if packages.contains(package) && edit.remove(item).is_err() {
                    return None;
                }
            }
        }
        match edit.finish() {
            Ok(text) => Some(text.as_str().to_owned()),
            Err(_) => None,
        }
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
                (dep.origin(), dep.span(), dep.is_empty(), array, present)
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

    // Add only missing features, retaining comments and the spelling of
    // existing entries. Subtables can precede their parent's header.
    if let Some((kind, range, empty, array, mut present)) = features {
        let missing: Vec<String> = bstd_features.iter()
            .filter(|name| add_bstd && present.insert((*name).clone()))
            .map(|name| toml_string(name))
            .collect();
        if !missing.is_empty() {
            use blaze_toml::Origin;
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
                        if insert_after_header(&mut current, range.end, &entry).is_none() {
                            return src.to_owned();
                        }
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

    let Ok((origin, span, mut keys)) = Document::with_parsed(&current, Limits::CARGO, alloc, |doc| {
        if let Some(table) = doc.root().get("dependencies") {
            let keys: BTreeSet<String> = table.children().map(|item| item.key().to_owned()).collect();
            (table.origin(), table.span(), keys)
        } else {
            (blaze_toml::Origin::Implicit, 0..0, BTreeSet::new())
        }
    }) else {
        return src.to_owned();
    };
    let had_entries = !keys.is_empty();
    let mut additions = Vec::new();
    if add_bstd && !keys.contains("blaze-std") && keys.insert("bstd".to_owned()) {
        let mut spec = match bstd_path {
            Some(path) => format!("package = \"blaze-std\", path = {}", toml_string(path)),
            None => "workspace = true".to_owned(),
        };
        if !bstd_features.is_empty() {
            let mut seen = BTreeSet::new();
            let features: Vec<String> = bstd_features.iter()
                .filter(|name| seen.insert(name.as_str()))
                .map(|name| toml_string(name))
                .collect();
            let _ = write!(spec, ", features = [{}]", features.join(", "));
        }
        additions.push(format!("bstd = {{ {spec} }}"));
    }
    for extra in extra_blaze_crates {
        if keys.insert(extra.clone()) {
            let mut key = blaze_own::String::new_in(alloc);
            blaze_toml::write_key(extra, &mut key);
            additions.push(format!("{} = {{ workspace = true }}", key.as_str()));
        }
    }
    if !additions.is_empty() {
        use blaze_toml::Origin;
        match origin {
            Origin::Header => {
                // Only the parser can tell a header from text in a multiline value.
                // Insert immediately after its physical line, including any comment.
                if insert_after_header(&mut current, span.end, &additions.join("\n")).is_none() {
                    return src.to_owned();
                }
            }
            Origin::Implicit => {
                current.push_str("\n[dependencies]\n");
                current.push_str(&additions.join("\n"));
                current.push('\n');
            }
            Origin::Dotted => {
                let mut entries = String::new();
                for entry in additions {
                    let _ = writeln!(entries, "dependencies.{entry}");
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

fn after_open(text: &str, span: core::ops::Range<usize>, open: char) -> Option<usize> {
    let start = span.start;
    text.get(span)?.strip_prefix(open)?;
    start.checked_add(open.len_utf8())
}

fn insert_after_header(text: &mut String, end: usize, entries: &str) -> Option<()> {
    let pos = match text.get(end..)?.find('\n') {
        Some(offset) => end.checked_add(offset)?.checked_add(1)?,
        None => {
            text.push('\n');
            text.len()
        }
    };
    text.insert_str(pos, &format!("{entries}\n"));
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
                let _ = write!(quoted, "\\u{:04X}", u32::from(ch));
            }
            other => quoted.push(other),
        }
    }
    quoted.push('"');
    quoted
}
