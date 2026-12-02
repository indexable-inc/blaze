//! The content scripts to a snapshot, for gen/build.ts under Bun: the scripts run in Flecs (compiled into this
//! module for wasm32-unknown-unknown), what the build baked (highlighted code, drawings) is set on its entities, and the world comes back as the
//! flecs-snapshot DAG-CBOR document `site_load` reads. Build time only; the worker's module (`site-wasm`) has no Flecs.
//!
//! ```text
//! h = snap_new()
//! p = snap_alloc(n); write the input at p; snap_build(h, p, n); snap_free(p, n)   0 with the snapshot, or 1 with the error
//! read snap_output_len(h) bytes at snap_output_ptr(h); snap_drop(h)
//! ```
//!
//! The input is JSON: `{scripts: [{name, code}], bakes: {<entity path>: {highlighted?, baked?}}}`, the scripts in run
//! order (schema.flecs, refs.flecs, then the rest by path, then what the build generates).

use std::collections::BTreeMap;

use site_render::scripts::{self, Bake, Script};

/// The snapshot for `input` (the JSON above).
pub fn build(input: &[u8]) -> Result<Vec<u8>, String> {
    let (scripts, bakes) = parse_input(input).map_err(|e| format!("input: {e}"))?;
    scripts::snapshot(&scripts, &bakes)
}

const MAX_JSON_DEPTH: usize = 64;

struct Parser<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

fn parse_input(input: &[u8]) -> Result<(Vec<Script>, BTreeMap<String, Bake>), String> {
    let src = core::str::from_utf8(input).map_err(|e| format!("invalid UTF-8: {e}"))?;
    let mut p = Parser { src, bytes: src.as_bytes(), pos: 0 };
    p.skip_ws();
    let res = p.parse_root()?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(format!("trailing bytes at offset {}", p.pos));
    }
    Ok(res)
}

fn hex_val(b: u8) -> Option<u16> {
    match b {
        b'0'..=b'9' => Some(u16::from(b - b'0')),
        b'a'..=b'f' => Some(u16::from(b - b'a' + 10)),
        b'A'..=b'F' => Some(u16::from(b - b'A' + 10)),
        _ => None,
    }
}

impl Parser<'_> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len()
            && matches!(self.bytes[self.pos], b' ' | b'\t' | b'\n' | b'\r')
        {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn expect_byte(&mut self, expected: u8) -> Result<(), String> {
        match self.peek() {
            Some(b) if b == expected => {
                self.pos += 1;
                Ok(())
            }
            _ => Err(format!("expected '{}' at offset {}", expected as char, self.pos)),
        }
    }

    fn expect_literal(&mut self, lit: &[u8]) -> Result<(), String> {
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err(format!("invalid literal at offset {}", self.pos))
        }
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        if self.pos + 4 > self.bytes.len() {
            return Err("truncated \\u escape".into());
        }
        let mut v = 0u16;
        for i in 0..4 {
            let d = hex_val(self.bytes[self.pos + i]).ok_or("invalid hex digit in \\u escape")?;
            v = (v << 4) | d;
        }
        self.pos += 4;
        Ok(v)
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.expect_byte(b'"')?;
        let mut out = String::new();
        let mut run_start = self.pos;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                out.push_str(&self.src[run_start..self.pos]);
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                out.push_str(&self.src[run_start..self.pos]);
                self.pos += 1;
                let esc = *self.bytes.get(self.pos).ok_or("unterminated escape")?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{08}'),
                    b'f' => out.push('\u{0c}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let code = self.parse_hex4()?;
                        if (0xd800..=0xdbff).contains(&code) {
                            if !self.bytes[self.pos..].starts_with(b"\\u") {
                                return Err("missing low surrogate".into());
                            }
                            self.pos += 2;
                            let lo = self.parse_hex4()?;
                            if !(0xdc00..=0xdfff).contains(&lo) {
                                return Err("invalid low surrogate".into());
                            }
                            let cp = 0x10000
                                + (u32::from(code - 0xd800) << 10)
                                + u32::from(lo - 0xdc00);
                            let ch = char::from_u32(cp).ok_or("invalid Unicode scalar")?;
                            out.push(ch);
                        } else if (0xdc00..=0xdfff).contains(&code) {
                            return Err("unexpected low surrogate".into());
                        } else {
                            let ch =
                                char::from_u32(u32::from(code)).ok_or("invalid Unicode scalar")?;
                            out.push(ch);
                        }
                    }
                    _ => return Err(format!("invalid escape at offset {}", self.pos - 1)),
                }
                run_start = self.pos;
            } else if b < 0x20 {
                return Err(format!("unescaped control byte 0x{b:02x} at offset {}", self.pos));
            } else {
                self.pos += 1;
            }
        }
        Err("unterminated string".into())
    }

    fn parse_object<F>(&mut self, mut on_field: F) -> Result<(), String>
    where
        F: FnMut(&mut Self, String) -> Result<(), String>,
    {
        self.expect_byte(b'{')?;
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(());
        }
        loop {
            let key = self.parse_string()?;
            self.skip_ws();
            self.expect_byte(b':')?;
            self.skip_ws();
            on_field(self, key)?;
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                    self.skip_ws();
                }
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(());
                }
                _ => return Err(format!("expected ',' or '}}' at offset {}", self.pos)),
            }
        }
    }

    fn parse_opt_string(&mut self) -> Result<Option<String>, String> {
        if self.peek() == Some(b'n') {
            self.expect_literal(b"null")?;
            Ok(None)
        } else {
            Ok(Some(self.parse_string()?))
        }
    }

    fn parse_scripts(&mut self) -> Result<Vec<Script>, String> {
        self.expect_byte(b'[')?;
        self.skip_ws();
        let mut out = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(out);
        }
        loop {
            let mut name = None;
            let mut code = None;
            self.parse_object(|p, k| match k.as_str() {
                "name" => {
                    name = Some(p.parse_string()?);
                    Ok(())
                }
                "code" => {
                    code = Some(p.parse_string()?);
                    Ok(())
                }
                _ => p.skip_value(0),
            })?;
            out.push(Script {
                name: name.ok_or("missing field `name`")?,
                code: code.ok_or("missing field `code`")?,
            });
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                    self.skip_ws();
                }
                Some(b']') => {
                    self.pos += 1;
                    return Ok(out);
                }
                _ => return Err(format!("expected ',' or ']' at offset {}", self.pos)),
            }
        }
    }

    fn parse_bakes(&mut self) -> Result<BTreeMap<String, Bake>, String> {
        let mut out = BTreeMap::new();
        self.parse_object(|p, path| {
            let mut bake = Bake::default();
            p.parse_object(|p, k| match k.as_str() {
                "highlighted" => {
                    bake.highlighted = p.parse_opt_string()?;
                    Ok(())
                }
                "baked" => {
                    bake.baked = p.parse_opt_string()?;
                    Ok(())
                }
                _ => p.skip_value(0),
            })?;
            out.insert(path, bake);
            Ok(())
        })?;
        Ok(out)
    }

    fn parse_root(&mut self) -> Result<(Vec<Script>, BTreeMap<String, Bake>), String> {
        let mut scripts = None;
        let mut bakes = None;
        self.parse_object(|p, k| match k.as_str() {
            "scripts" => {
                scripts = Some(p.parse_scripts()?);
                Ok(())
            }
            "bakes" => {
                bakes = Some(p.parse_bakes()?);
                Ok(())
            }
            _ => p.skip_value(0),
        })?;
        Ok((
            scripts.ok_or("missing field `scripts`")?,
            bakes.ok_or("missing field `bakes`")?,
        ))
    }

    fn skip_number(&mut self) -> Result<(), String> {
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => self.pos += 1,
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => return Err(format!("invalid number at offset {}", self.pos)),
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(format!("invalid fraction at offset {}", self.pos));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(format!("invalid exponent at offset {}", self.pos));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        Ok(())
    }

    fn skip_value(&mut self, depth: usize) -> Result<(), String> {
        if depth >= MAX_JSON_DEPTH {
            return Err("JSON nesting depth limit exceeded".into());
        }
        self.skip_ws();
        match self.peek() {
            Some(b'"') => {
                let _ = self.parse_string()?;
                Ok(())
            }
            Some(b'{') => self.parse_object(|p, _| p.skip_value(depth + 1)),
            Some(b'[') => {
                self.pos += 1;
                self.skip_ws();
                if self.peek() == Some(b']') {
                    self.pos += 1;
                    return Ok(());
                }
                loop {
                    self.skip_value(depth + 1)?;
                    self.skip_ws();
                    match self.peek() {
                        Some(b',') => {
                            self.pos += 1;
                            self.skip_ws();
                        }
                        Some(b']') => {
                            self.pos += 1;
                            return Ok(());
                        }
                        _ => return Err(format!("expected ',' or ']' at offset {}", self.pos)),
                    }
                }
            }
            Some(b't') => self.expect_literal(b"true"),
            Some(b'f') => self.expect_literal(b"false"),
            Some(b'n') => self.expect_literal(b"null"),
            Some(b'-' | b'0'..=b'9') => self.skip_number(),
            _ => Err(format!("unexpected JSON token at offset {}", self.pos)),
        }
    }
}

pub struct Handle {
    out: Vec<u8>,
}

#[unsafe(no_mangle)]
pub extern "C" fn snap_alloc(len: usize) -> *mut u8 {
    Box::into_raw(vec![0u8; len].into_boxed_slice()).cast()
}

/// # Safety
/// `ptr` and `len` from one `snap_alloc`, freed once.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn snap_free(ptr: *mut u8, len: usize) {
    drop(unsafe { Box::from_raw(core::ptr::slice_from_raw_parts_mut(ptr, len)) });
}

#[unsafe(no_mangle)]
pub extern "C" fn snap_new() -> *mut Handle {
    Box::into_raw(Box::new(Handle { out: Vec::new() }))
}

/// # Safety
/// `h` from `snap_new`, dropped once.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn snap_drop(h: *mut Handle) {
    drop(unsafe { Box::from_raw(h) });
}

/// # Safety
/// `h` from `snap_new`; `ptr..ptr+len` readable (or `len` zero).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn snap_build(h: *mut Handle, ptr: *const u8, len: usize) -> i32 {
    let h = unsafe { &mut *h };
    let input = if len == 0 { &[][..] } else { unsafe { core::slice::from_raw_parts(ptr, len) } };
    match build(input) {
        Ok(out) => {
            h.out = out;
            0
        }
        Err(e) => {
            h.out = e.into_bytes();
            1
        }
    }
}

/// # Safety
/// `h` from `snap_new`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn snap_output_ptr(h: *const Handle) -> *const u8 {
    unsafe { (*h).out.as_ptr() }
}

/// # Safety
/// `h` from `snap_new`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn snap_output_len(h: *const Handle) -> usize {
    unsafe { (*h).out.len() }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_scripts_and_bakes() {
        let json = r#"{
            "extra": [true, false, null, -12.5e+2, {"nested": "ok"}],
            "scripts": [
                {"name": "schema.flecs", "code": "P(\"a\\b\nc\td \/ \u002f \uD83D\uDD25 →\")"},
                {"code": "site {}", "name": "site.flecs", "ignored": 0}
            ],
            "bakes": {
                "site.code": {"highlighted": "<span>hi</span>"},
                "site.lesson": {"highlighted": null, "baked": "<svg/>"}
            }
        }"#;
        let (scripts, bakes) = parse_input(json.as_bytes()).unwrap();
        assert_eq!(scripts.len(), 2);
        assert_eq!(scripts[0].name, "schema.flecs");
        assert_eq!(scripts[0].code, "P(\"a\\b\nc\td / / \u{1f525} \u{2192}\")");
        assert_eq!(scripts[1].name, "site.flecs");
        assert_eq!(scripts[1].code, "site {}");
        assert_eq!(
            bakes.get("site.code"),
            Some(&Bake { highlighted: Some("<span>hi</span>".into()), baked: None })
        );
        assert_eq!(
            bakes.get("site.lesson"),
            Some(&Bake { highlighted: None, baked: Some("<svg/>".into()) })
        );
    }

    #[test]
    fn rejects_malformed_input() {
        assert!(parse_input(br#"{"bakes": {}}"#).is_err());
        assert!(parse_input(br#"{"scripts": []}"#).is_err());
        assert!(parse_input(br#"{"scripts": [{"name": "a"}], "bakes": {}}"#).is_err());
        assert!(parse_input(br#"{"scripts": [], "bakes": {}} trailing"#).is_err());
        assert!(parse_input(br#"{"scripts": [], "bakes": {},}"#).is_err());
        assert!(parse_input(b"{\"scripts\": [{\"name\": \"a\nb\", \"code\": \"\"}], \"bakes\": {}}").is_err());
        assert!(parse_input(br#"{"scripts": [{"name": "\uD83D", "code": ""}], "bakes": {}}"#).is_err());
        assert!(parse_input(br#"{"scripts": [{"name": "\uDD25", "code": ""}], "bakes": {}}"#).is_err());
        assert!(parse_input(&[0xff, 0xfe]).is_err());
    }
}
