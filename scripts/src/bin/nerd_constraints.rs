//! nerd_constraints: port Ghostty's Nerd Font constraint table (`nerd_font_tables.zig`) to Rust
//! for `crates/harness/harness-native-render/src/text/nerd.rs`.
//!
//! Pure Blaze Rust replacement for
//! `crates/harness/harness-native-render/fonts/nerd-symbols/gen_constraints.py`.
//!
//!     blaze run -q -p scripts --bin nerd_constraints -- '{"input": "nerd_font_tables.zig", "commit": "<sha>"}'
//!     blaze run -q -p scripts --bin nerd_constraints -- selftest

#![forbid(unsafe_code)]

const DOC: &str = r#"nerd_constraints: port Ghostty's nerd_font_tables.zig to Rust.

    blaze run -q -p scripts --bin nerd_constraints -- '{"input": "<zig-path>", "commit": "<ghostty-sha>"}'
    blaze run -q -p scripts --bin nerd_constraints -- '{"input": "<zig-path>", "commit": "<ghostty-sha>", "out": "<rs-path>"}'
    blaze run -q -p scripts --bin nerd_constraints -- selftest

The input is one JSON object:

    input   path to Ghostty's generated `nerd_font_tables.zig` (required)
    commit  Ghostty git commit hash recorded in the generated header (required)
    out     optional output file path; prints to stdout when omitted
"#;

use std::{collections::BTreeMap, fs, io::Write as _};

use blaze_script::{
    expect, fail,
    input::{self, Fields, Input, InputError},
    regex::Regex,
};

#[path = "thirdparty/atomic.rs"]
mod atomic;

const SCRIPT: &str = "nerd_constraints";

const FIELD_ORDER: [&str; 14] = [
    "size",
    "height",
    "max_w",
    "align_x",
    "align_y",
    "pad_top",
    "pad_left",
    "pad_right",
    "pad_bottom",
    "rel_w",
    "rel_h",
    "rel_x",
    "rel_y",
    "max_xy",
];

struct Args {
    input: String,
    commit: String,
    out: Option<String>,
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &["input", "commit", "out"];

    fn parse(f: &Fields<'_>) -> Result<Args, InputError> {
        Ok(Args {
            input: f.str("input", None)?,
            commit: f.str("commit", None)?,
            out: f.str_or_null("out")?,
        })
    }
}

fn write_stdout(text: &str) {
    let mut out = std::io::stdout().lock();
    if let Err(e) = out.write_all(text.as_bytes()).and_then(|()| out.flush()) {
        fail(SCRIPT, &format!("writing stdout: {e}"));
    }
}

fn write_stdout_line(line: &str) {
    let mut out = std::io::stdout().lock();
    if let Err(e) = out
        .write_all(line.as_bytes())
        .and_then(|()| out.write_all(b"\n"))
        .and_then(|()| out.flush())
    {
        fail(SCRIPT, &format!("writing stdout: {e}"));
    }
}

fn write_stderr_line(line: &str) {
    eprintln!("{line}");
}

fn push_line(buf: &mut String, line: &str) {
    buf.push_str(line);
    buf.push('\n');
}

fn map_zig_field(zig_name: &str) -> Result<&'static str, String> {
    match zig_name {
        "size" => Ok("size"),
        "height" => Ok("height"),
        "max_constraint_width" => Ok("max_w"),
        "align_horizontal" => Ok("align_x"),
        "align_vertical" => Ok("align_y"),
        "pad_top" => Ok("pad_top"),
        "pad_left" => Ok("pad_left"),
        "pad_right" => Ok("pad_right"),
        "pad_bottom" => Ok("pad_bottom"),
        "relative_width" => Ok("rel_w"),
        "relative_height" => Ok("rel_h"),
        "relative_x" => Ok("rel_x"),
        "relative_y" => Ok("rel_y"),
        "max_xy_ratio" => Ok("max_xy"),
        other => Err(format!("unknown Zig constraint field `{other}`")),
    }
}

fn map_enum_val(field: &str, raw: &str) -> Result<Option<&'static str>, String> {
    let stripped = raw.trim_start_matches('.');
    match field {
        "size" => match stripped {
            "none" => Ok(Some("Size::None")),
            "fit" => Ok(Some("Size::Fit")),
            "cover" => Ok(Some("Size::Cover")),
            "fit_cover1" => Ok(Some("Size::FitCover1")),
            "stretch" => Ok(Some("Size::Stretch")),
            other => Err(format!("unknown size enum `{other}`")),
        },
        "height" => match stripped {
            "cell" => Ok(Some("Height::Cell")),
            "icon" => Ok(Some("Height::Icon")),
            other => Err(format!("unknown height enum `{other}`")),
        },
        "align_x" | "align_y" => match stripped {
            "none" => Ok(Some("Align::None")),
            "start" => Ok(Some("Align::Start")),
            "end" => Ok(Some("Align::End")),
            "center" => Ok(Some("Align::Center")),
            "center1" => Ok(Some("Align::Center1")),
            other => Err(format!("unknown align enum `{other}`")),
        },
        _ => Ok(None),
    }
}

fn parse_u16_array(src: &str, name: &str) -> Result<Vec<u16>, String> {
    let pat = format!(r"pub const {name}: \[\d+\]u16 = \.\{{([^}}]*)\}};");
    let re = Regex::new(&pat).map_err(|e| format!("regex error: {e}"))?;
    let caps = re
        .captures(src)
        .ok_or_else(|| format!("no {name} in the table"))?;
    let body = caps.get(1).map_or("", |m| m.as_str());
    let mut out = Vec::new();
    for part in body.split(',') {
        let trimmed = part.trim();
        if trimmed.is_empty() {
            continue;
        }
        let val = trimmed
            .parse::<u16>()
            .map_err(|e| format!("{name}: invalid u16 `{trimmed}`: {e}"))?;
        out.push(val);
    }
    Ok(out)
}

fn parse_stage3(src: &str) -> Result<Vec<Option<BTreeMap<String, String>>>, String> {
    let (_, rest) = src
        .split_once("pub const stage3")
        .ok_or_else(|| "no stage3 in the table".to_owned())?;
    let (_, body) = rest
        .split_once("= .{")
        .ok_or_else(|| "malformed stage3 initializer".to_owned())?;

    let item_re = Regex::new(r"null|\.\{([^}]*)\}").map_err(|e| format!("regex error: {e}"))?;
    let field_re = Regex::new(r"\.(\w+)\s*=\s*([^,\n]+)").map_err(|e| format!("regex error: {e}"))?;

    let mut out = Vec::new();
    for caps in item_re.captures_iter(body) {
        let whole = caps.get(0).ok_or_else(|| "missing stage3 match".to_owned())?;
        if whole.as_str() == "null" {
            out.push(None);
        } else {
            let inner = caps.get(1).map_or("", |m| m.as_str());
            let mut fields = BTreeMap::new();
            for fcaps in field_re.captures_iter(inner) {
                let k = fcaps.get(1).map_or("", |m| m.as_str());
                let v = fcaps.get(2).map_or("", |m| m.as_str()).trim();
                let mapped = map_zig_field(k)?;
                if fields.insert(mapped.to_owned(), v.to_owned()).is_some() {
                    return Err(format!("duplicate stage3 field {k}"));
                }
            }
            out.push(Some(fields));
        }
        // Stop once the closing `}` of stage3 follows (allowing an optional trailing comma).
        let after = body.get(whole.end()..)
            .ok_or_else(|| "invalid stage3 match boundary".to_owned())?
            .trim_start();
        let after = after.strip_prefix(',').map_or(after, str::trim_start);
        if after.starts_with('}') {
            return Ok(out);
        }
    }
    Err("unterminated stage3 table".to_owned())
}

fn format_constraint(fields: &BTreeMap<String, String>) -> Result<String, String> {
    let mut vals: BTreeMap<&str, String> = BTreeMap::from([
        ("size", "Size::None".to_owned()),
        ("height", "Height::Cell".to_owned()),
        ("max_w", "2".to_owned()),
        ("align_x", "Align::None".to_owned()),
        ("align_y", "Align::None".to_owned()),
        ("pad_top", "0.0".to_owned()),
        ("pad_left", "0.0".to_owned()),
        ("pad_right", "0.0".to_owned()),
        ("pad_bottom", "0.0".to_owned()),
        ("rel_w", "1.0".to_owned()),
        ("rel_h", "1.0".to_owned()),
        ("rel_x", "0.0".to_owned()),
        ("rel_y", "0.0".to_owned()),
        ("max_xy", "0.0".to_owned()),
    ]);
    for (k, v) in fields {
        if let Some(mapped) = map_enum_val(k, v)? {
            vals.insert(k.as_str(), mapped.to_owned());
        } else if k == "max_w" {
            let width = v.parse::<u8>().map_err(|e| format!("invalid max_w {v}: {e}"))?;
            vals.insert("max_w", width.to_string());
        } else {
            let parsed = v
                .parse::<f64>()
                .map_err(|e| format!("field `{k}`: invalid float `{v}`: {e}"))?;
            if !parsed.is_finite() {
                return Err(format!("field {k} must be finite"));
            }
            vals.insert(k.as_str(), format!("{parsed:?}"));
        }
    }
    let parts: Vec<String> = FIELD_ORDER
        .iter()
        .map(|&k| format!("{k}: {}", vals.get(k).map_or("", String::as_str)))
        .collect();
    Ok(format!("C {{ {} }}", parts.join(", ")))
}

fn generate(src: &str, commit: &str) -> Result<String, String> {
    if commit.is_empty() || !commit.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err("expected a hexadecimal Ghostty commit".to_owned());
    }
    let s1 = parse_u16_array(src, "stage1")?;
    let s2 = parse_u16_array(src, "stage2")?;
    let s3 = parse_stage3(src)?;
    let Some((None, constraints)) = s3.split_first() else {
        return Err("stage3 must begin with a null sentinel".to_owned());
    };

    let mut ranges: Vec<(u32, u32, u16)> = Vec::new();
    for cp in 0u32..0x11_0000 {
        let offset = usize::try_from(cp).map_err(|e| format!("indexing U+{cp:04X}: {e}"))?;
        let s1_idx = offset >> 8;
        let &base = s1
            .get(s1_idx)
            .ok_or_else(|| format!("stage1 index {s1_idx} out of range (len {})", s1.len()))?;
        let s2_idx = usize::from(base).checked_add(offset & 0xFF)
            .ok_or_else(|| format!("stage2 index overflow at U+{cp:04X}"))?;
        let &idx = s2
            .get(s2_idx)
            .ok_or_else(|| format!("stage2 index {s2_idx} out of range (len {})", s2.len()))?;
        if idx == 0 {
            continue;
        }
        if usize::from(idx) >= s3.len() {
            return Err(format!(
                "stage2 constraint index {idx} at U+{cp:04X} out of range (stage3 len {})",
                s3.len()
            ));
        }
        if let Some(last) = ranges.last_mut() {
            if last.1 + 1 == cp && last.2 == idx {
                last.1 = cp;
                continue;
            }
        }
        ranges.push((cp, cp, idx));
    }

    let mut out = String::new();
    push_line(
        &mut out,
        "//! Ghostty's Nerd Font glyph constraints (src/font/nerd_font_tables.zig, generated there from the Nerd Fonts",
    );
    push_line(
        &mut out,
        &format!(
            "//! patcher), ported as data from ghostty-org/ghostty@{commit} by scripts/src/bin/nerd_constraints.rs. MIT, Ghostty."
        ),
    );
    push_line(&mut out, "//! Do not edit by hand.");
    push_line(&mut out, "use super::nerd_rules::{Align, Constraint as C, Height, Size};");
    out.push('\n');
    push_line(&mut out, &format!("pub(super) const CONSTRAINTS: [C; {}] = [", constraints.len()));
    for (i, entry) in constraints.iter().enumerate() {
        let fields = entry
            .as_ref()
            .ok_or_else(|| format!("stage3[{}] is null", i + 1))?;
        let rendered = format_constraint(fields)?;
        push_line(&mut out, &format!("    {rendered},"));
    }
    push_line(&mut out, "];");
    out.push('\n');
    push_line(
        &mut out,
        "/// First and last codepoint of each range and its constraint, index into [`CONSTRAINTS`] plus one.",
    );
    push_line(&mut out, &format!("pub(super) const RANGES: [(u32, u32, u16); {}] = [", ranges.len()));
    for (a, b, i) in ranges {
        push_line(&mut out, &format!("    (0x{a:X}, 0x{b:X}, {i}),"));
    }
    push_line(&mut out, "];");
    Ok(out)
}

fn selftest() {
    let s1: Vec<_> = (0..4352).map(|i| if i == 0xE0 { "256" } else { "0" }).collect();
    let mut s2: Vec<_> = (0..512).map(|i| if matches!(i, 256 | 257 | 260) { "1" } else { "0" }).collect();
    let zig = format!(
        "pub const stage1: [4352]u16 = .{{{}}};\n\
         pub const stage2: [512]u16 = .{{{}}};\n\
         pub const stage3: [2]?Constraint = .{{\n\
             null,\n\
             .{{ .size = .fit, .height = .icon, .max_constraint_width = 1, .align_horizontal = .center, .pad_left = 0.25, }},\n\
         }};\n\
         pub const trailing_ignored = .{{ .unknown_field = 99, }};\n",
        s1.join(", "),
        s2.join(", ")
    );
    let rendered = generate(&zig, "abc123").unwrap_or_else(|e| fail(SCRIPT, &e));
    expect(
        SCRIPT,
        rendered.contains("pub(super) const CONSTRAINTS: [C; 1] = [\n    C { size: Size::Fit, height: Height::Icon, max_w: 1, align_x: Align::Center, align_y: Align::None, pad_top: 0.0, pad_left: 0.25, pad_right: 0.0, pad_bottom: 0.0, rel_w: 1.0, rel_h: 1.0, rel_x: 0.0, rel_y: 0.0, max_xy: 0.0 },\n];"),
        "constraint struct renders with exact defaults, overrides, and trailing-comma stop",
    );
    expect(
        SCRIPT,
        rendered.contains("(0xE000, 0xE001, 1),") && rendered.contains("(0xE004, 0xE004, 1),"),
        "contiguous codepoints merge into ranges",
    );
    let Some(slot) = s2.get_mut(261) else { fail(SCRIPT, "missing stage2 fixture slot 261") };
    *slot = "9";
    let bad_zig = format!(
        "pub const stage1: [4352]u16 = .{{{}}};\n\
         pub const stage2: [512]u16 = .{{{}}};\n\
         pub const stage3: [2]?Constraint = .{{ null, .{{ .size = .fit, }} }};\n",
        s1.join(", "),
        s2.join(", ")
    );
    expect(
        SCRIPT,
        generate(&bad_zig, "abc123").is_err(),
        "out-of-range stage2 index into stage3 is refused",
    );
    write_stdout_line(&format!("{SCRIPT} selftest: ok"));
}

fn main() {
    let args: Vec<String> = std::env::args_os()
        .skip(1)
        .map(|arg| arg.into_string().unwrap_or_else(|bad| fail(SCRIPT, &format!("argument is not UTF-8: {bad:?}"))))
        .collect();
    let argument = match args.first().map(String::as_str) {
        Some("selftest") if args.len() == 1 => {
            selftest();
            return;
        }
        Some("-h" | "--help") => {
            write_stdout_line(DOC);
            return;
        }
        None => fail(SCRIPT, "expected one JSON argument or `selftest`"),
        Some(_) if args.len() != 1 => {
            write_stderr_line(DOC);
            fail(SCRIPT, "expected one JSON argument or `selftest`");
        }
        Some(one) => one,
    };
    let parsed: Args = input::parse(argument, SCRIPT);
    let src = match fs::read_to_string(&parsed.input) {
        Ok(s) => s,
        Err(e) => fail(SCRIPT, &format!("reading {}: {e}", parsed.input)),
    };
    let generated = match generate(&src, &parsed.commit) {
        Ok(out) => out,
        Err(e) => fail(SCRIPT, &e),
    };
    if let Some(out_path) = &parsed.out {
        if let Err(e) = atomic::write(std::path::Path::new(out_path), generated.as_bytes()) {
            fail(SCRIPT, &format!("writing {out_path}: {e}"));
        }
    } else {
        write_stdout(&generated);
    }
}

#[cfg(test)]
mod tests {
    use super::selftest;

    #[test]
    fn selftest_passes() {
        selftest();
    }
}
