//! The content scripts run in a Flecs world (flecs-opinionated's `flecs_snapshot::World`, which calls
//! `ecs_script_run`), the build's pre-rendered HTML set on their entities via a generated Flecs script, and the world
//! written as a snapshot of every root (`World::roots`). Scripts the build generates run with the
//! content's, after it.

use std::collections::BTreeMap;

/// What the build sets on one entity (TS, at build time): highlighted code or a drawing.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Bake {
    /// A Code or Command block's highlighted HTML (highlight.js classes).
    pub highlighted: Option<String>,
    /// HTML drawn at build time (a lesson's glyph, gen/glyphs.ts).
    pub baked: Option<String>,
}

/// One content script: its name in errors and stable ids (`schema.flecs`, `rfcs/capabilities.flecs`), and its code.
pub struct Script {
    pub name: String,
    pub code: String,
}

/// Defines the components the build sets (`Highlighted`, `Baked`): one string field each.
const BAKE_TYPES: &str = "using flecs.meta\n// Set by the build (site/renderer).\nstruct Highlighted(html: string)\nstruct Baked(html: string)\n";

/// Escapes `s` as a Flecs double-quoted string literal (escaping quotes, backslashes, control chars,
/// and interpolation triggers `{` and `$` so `flecs_string_is_interpolated` stays false).
fn flecs_escape_string(s: &str) -> Result<String, String> {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '\0' => return Err("bake: a string contains a NUL byte".into()),
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '{' => out.push_str("\\{"),
            '$' => out.push_str("\\$"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{07}' => out.push_str("\\a"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0b}' => out.push_str("\\v"),
            '\u{0c}' => out.push_str("\\f"),
            c => out.push(c),
        }
    }
    out.push('"');
    Ok(out)
}

/// Renders `bakes` as a Flecs script that reopens each entity path and sets `Highlighted` / `Baked`.
fn bake_script(bakes: &BTreeMap<String, Bake>) -> Result<String, String> {
    let mut code = String::new();
    for (path, b) in bakes {
        let mut stmts = Vec::new();
        if let Some(v) = &b.highlighted {
            stmts.push(format!("Highlighted: {{html: {}}}", flecs_escape_string(v)?));
        }
        if let Some(v) = &b.baked {
            stmts.push(format!("Baked: {{html: {}}}", flecs_escape_string(v)?));
        }
        if stmts.is_empty() {
            continue;
        }
        let segs: Vec<&str> = path.split('.').collect();
        if segs.iter().any(|s| s.is_empty()) {
            return Err(format!("bake: invalid entity path {path:?}"));
        }
        for seg in &segs {
            if seg.bytes().any(|c| matches!(c, 0 | b'"' | b'\\' | b'{' | b'$' | b'\n' | b'\r')) {
                return Err(format!("bake: unsupported character in entity path {path:?}"));
            }
            code.push('"');
            code.push_str(seg);
            code.push_str("\" { ");
        }
        code.push_str(&stmts.join("; "));
        for _ in &segs {
            code.push_str(" }");
        }
        code.push('\n');
    }
    Ok(code)
}

/// Runs the scripts, sets what the build baked, and returns the world as a flecs-snapshot document (DAG-CBOR).
pub fn snapshot(scripts: &[Script], bakes: &BTreeMap<String, Bake>) -> Result<Vec<u8>, String> {
    let mut world = flecs_snapshot::World::new()?;
    for s in scripts {
        world.run(&s.name, &s.code)?;
    }
    world.run("bake.flecs", BAKE_TYPES)?;
    let baked_code = bake_script(bakes)?;
    if !baked_code.is_empty() {
        world.run("bakes.flecs", &baked_code).map_err(|e| format!("bake: {e}"))?;
    }
    let roots = world.roots()?;
    let roots: Vec<&str> = roots.iter().map(String::as_str).collect();
    world.document_bytes(&roots)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn escapes_flecs_strings() {
        assert_eq!(
            flecs_escape_string("a\"b\\c{d}$e\n\r\t").unwrap(),
            "\"a\\\"b\\\\c\\{d}\\$e\\n\\r\\t\""
        );
        assert!(flecs_escape_string("bad\0nul").is_err());
    }

    #[test]
    fn builds_bake_script() {
        let mut bakes = BTreeMap::new();
        bakes.insert(
            "site.rfcs.linear-types.code".into(),
            Bake {
                highlighted: Some("<span class=\"k\">fn</span> { $x }".into()),
                baked: None,
            },
        );
        let script = bake_script(&bakes).unwrap();
        assert_eq!(
            script,
            "\"site\" { \"rfcs\" { \"linear-types\" { \"code\" { Highlighted: {html: \"<span class=\\\"k\\\">fn</span> \\{ \\$x }\"} } } } }\n"
        );
    }
}
