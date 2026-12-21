//! Resolve external module declarations over a snapshot, without probing disk.
#![blaze::sans_io]

use super::{Context, Token, at, attrs, ident, test_attr};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(crate) struct Modules {
    children: Vec<(String, bool)>,
}

fn relative(dir: &str, path: &str) -> Option<String> {
    if path.starts_with('/') {
        return None;
    }
    let mut parts = Vec::new();
    for part in dir.split('/').chain(path.split('/')) {
        match part {
            "" | "." => {}
            ".." => { parts.pop()?; }
            name => parts.push(name),
        }
    }
    Some(parts.join("/"))
}

fn path_attr<'a>(tokens: &[Token<'a>], mut i: usize, end: usize) -> Option<&'a str> {
    while i < end {
        if at(tokens, i + 2) == "path" && at(tokens, i + 3) == "=" {
            let literal = at(tokens, i + 4);
            let (_, rest) = literal.split_once('"')?;
            return rest.rsplit_once('"').map(|(path, _suffix)| path);
        }
        i = tokens.get(i + 1)?.mate + 1;
    }
    None
}

pub(super) fn declarations(path: &str, tokens: &[Token<'_>]) -> Modules {
    let (dir, file) = path.rsplit_once('/').unwrap_or(("", path));
    let (stem, ext) = file.rsplit_once('.').unwrap_or((file, "rs"));
    let base = if matches!(stem, "lib" | "main" | "mod") {
        dir.to_owned()
    } else {
        relative(dir, stem).unwrap_or_default()
    };
    // A #[path] outside an inline module is relative to the containing file.
    let mut pending = vec![(0, tokens.len(), base, dir.to_owned(), false)];
    let mut modules = Modules::default();
    while let Some((mut i, end, base, attr_dir, mut test)) = pending.pop() {
        while i < end {
            if at(tokens, i) == "#" && at(tokens, i + 1) == "!" && at(tokens, i + 2) == "["
                && let Some(group) = tokens.get(i + 2)
            {
                test |= test_attr(tokens, i + 3, group.mate);
                i = group.mate + 1;
                continue;
            }
            let start = i;
            let mut context = Context::default();
            attrs(tokens, &mut i, &mut context);
            let attr_end = i;
            if at(tokens, i) == "pub" {
                i += 1;
                if at(tokens, i) == "(" {
                    i = tokens[i].mate + 1;
                }
            }
            if i >= end {
                break;
            }
            let name = at(tokens, i + 1);
            if at(tokens, i) != "mod" || !ident(name) {
                // Jump over bodies, attributes and opaque macro token trees.
                i = tokens[i].mate.max(i) + 1;
                continue;
            }
            let name = name.strip_prefix("r#").unwrap_or(name);
            let gated = test || context.test;
            let explicit = path_attr(tokens, start, attr_end);
            let Some(body) = tokens.get(i + 2) else { break };
            if body.text == ";" {
                if let Some(path) = explicit {
                    if let Some(child) = relative(&attr_dir, path) {
                        modules.children.push((child, gated));
                    }
                } else {
                    for suffix in [format!("{name}.{ext}"), format!("{name}/mod.{ext}")] {
                        if let Some(child) = relative(&base, &suffix) {
                            modules.children.push((child, gated));
                        }
                    }
                }
            } else if body.text == "{" && body.mate > i + 2
                && let Some(child) = relative(&base, explicit.unwrap_or(name))
            {
                pending.push((i + 3, body.mate, child.clone(), child, gated));
            }
            i = body.mate.max(i + 2) + 1;
        }
    }
    modules
}

/// Propagate test-only ownership to descendants. A file also included by
/// production code (e.g. a second #[path]) and its children stay visible.
pub(crate) fn test_only<'a>(files: impl Iterator<Item = (&'a str, &'a Modules)>) -> BTreeSet<String> {
    let mut graph = BTreeMap::new();
    let mut tests = Vec::new();
    for (path, modules) in files {
        if modules.children.is_empty() {
            continue;
        }
        let mut children = Vec::new();
        for (child, gated) in &modules.children {
            if *gated {
                tests.push(child.as_str());
            } else {
                children.push(child.as_str());
            }
        }
        graph.insert(path, children);
    }
    let mut excluded = BTreeSet::new();
    while let Some(path) = tests.pop() {
        if excluded.insert(path.to_owned()) && let Some(children) = graph.get(path) {
            tests.extend(children.iter().copied());
        }
    }
    let mut visible = Vec::new();
    for (path, children) in &graph {
        if !excluded.contains(*path) {
            visible.extend(children.iter().copied());
        }
    }
    while let Some(path) = visible.pop() {
        if excluded.remove(path) && let Some(children) = graph.get(path) {
            visible.extend(children.iter().copied());
        }
    }
    excluded
}
