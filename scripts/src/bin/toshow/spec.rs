//! Rust format strings, parsed by their grammar (std::fmt's "Syntax"), on the literal's value:
//! the literal is cooked first (its escapes undone, as the compiler does before `format_args!`
//! reads it, so `"\u{7b}\u{7b}"` is a `{{`), and the text pieces come out as values to be
//! escaped again for the `.str("..")` they become.
//!
//! ```text
//! format      := '{' [ argument ] [ ':' format_spec ] [ ws ]* '}'
//! argument    := integer | identifier
//! format_spec := [[fill]align][sign]['#']['0'][width]['.' precision]type
//! align       := '<' | '^' | '>'
//! sign        := '+' | '-'
//! width       := count
//! precision   := count | '*'
//! type        := '' | '?' | 'x?' | 'X?' | 'x' | 'X' | 'o' | 'b' | 'e' | 'E' | 'p'
//! count       := parameter | integer
//! parameter   := argument '$'
//! ```

/// Which argument a placeholder or a count names.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ArgRef {
    /// `{}`: the next one by the implicit counter.
    Next,
    /// `{0}`.
    Index(usize),
    /// `{name}`: a named argument, else the variable of that name (an inline capture).
    Name(String),
}

/// A width or a precision.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Count {
    N(usize),
    /// `name$` or `0$`.
    Arg(ArgRef),
    /// `.*`: the next argument by the counter, taken before the value.
    Star,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Align {
    Left,
    Right,
    Center,
}

/// The formatting trait a placeholder asks for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Trait {
    Display,
    Debug,
    DebugLowerHex,
    DebugUpperHex,
    LowerHex,
    UpperHex,
    Octal,
    Binary,
    LowerExp,
    UpperExp,
    Pointer,
}

/// A placeholder's `:` part.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Spec {
    pub fill: char,
    pub align: Option<Align>,
    pub plus: bool,
    pub alt: bool,
    pub zero: bool,
    pub width: Option<Count>,
    pub precision: Option<Count>,
    pub ty: Trait,
}

impl Default for Spec {
    fn default() -> Spec {
        Spec { fill: ' ', align: None, plus: false, alt: false, zero: false, width: None, precision: None, ty: Trait::Display }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Piece {
    /// Literal text, as a value (no escapes).
    Lit(String),
    /// A placeholder; `text` is how it is written, for a wall's message.
    Arg { arg: ArgRef, spec: Spec, text: String },
}

/// Why a format string does not parse: what, at which character of the value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BadFormat {
    pub at: usize,
    pub what: &'static str,
}

/// A string literal's value from its token text (`"a\n"`, `r#"a"#`); `None` for a byte or C
/// string or an escape this does not know (which the compiler would refuse too).
pub fn cook(lit: &str) -> Option<String> {
    if let Some(rest) = lit.strip_prefix('r') {
        let hashes = rest.bytes().take_while(|b| *b == b'#').count();
        let body = rest.get(hashes..)?.strip_prefix('"')?;
        let body = body.get(..body.len().checked_sub(hashes + 1)?)?;
        return Some(body.to_owned());
    }
    let body = lit.strip_prefix('"')?.strip_suffix('"')?;
    unescape(body)
}

/// A character literal's value (`'a'`, `'\n'`, `'\u{7b}'`).
pub fn cook_char(lit: &str) -> Option<char> {
    let body = lit.strip_prefix('\'')?.strip_suffix('\'')?;
    let value = unescape(body)?;
    let mut chars = value.chars();
    match (chars.next(), chars.next()) {
        (Some(c), None) => Some(c),
        _ => None,
    }
}

/// The value of a quoted body: `\n \r \t \\ \0 \' \" \xHH \u{H..}` and a `\` at a line's end
/// (it and the whitespace after it dropped).
fn unescape(body: &str) -> Option<String> {
    let mut out = String::with_capacity(body.len());
    let mut chars = body.chars().peekable();
    // Bounded: each turn takes at least one character.
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match chars.next()? {
            'n' => out.push('\n'),
            'r' => out.push('\r'),
            't' => out.push('\t'),
            '\\' => out.push('\\'),
            '0' => out.push('\0'),
            '\'' => out.push('\''),
            '"' => out.push('"'),
            'x' => {
                let digit = |c: char| blaze_hex::nibble(u8::try_from(c).ok()?);
                let hi = digit(chars.next()?)?;
                let lo = digit(chars.next()?)?;
                let v = hi << 4 | lo;
                if v > 0x7f {
                    return None;
                }
                // `v` is a `u8` at most 0x7f (blaze_hex::nibble gives `u8`): an ASCII char.
                out.push(char::from(v));
            }
            'u' => {
                if chars.next()? != '{' {
                    return None;
                }
                let mut v: u32 = 0;
                let mut digits = 0;
                loop {
                    match chars.next()? {
                        '}' => break,
                        '_' => {}
                        d => {
                            v = v.checked_mul(16)?.checked_add(d.to_digit(16)?)?;
                            digits += 1;
                            if digits > 6 {
                                return None;
                            }
                        }
                    }
                }
                out.push(char::from_u32(v)?);
            }
            '\n' => {
                while chars.peek().is_some_and(|c| matches!(c, ' ' | '\t' | '\n' | '\r')) {
                    chars.next();
                }
            }
            _ => return None,
        }
    }
    Some(out)
}

/// `value` as a Rust string literal: `"`, `\` and control characters escaped, the rest as is.
pub fn escape(value: &str) -> String {
    let mut out = String::with_capacity(value.len() + 2);
    out.push('"');
    for c in value.chars() {
        escape_into(c, '"', &mut out);
    }
    out.push('"');
    out
}

/// `c` as a Rust character literal.
pub fn escape_char(c: char) -> String {
    let mut out = String::from("'");
    escape_into(c, '\'', &mut out);
    out.push('\'');
    out
}

fn escape_into(c: char, quote: char, out: &mut String) {
    match c {
        '\\' => out.push_str("\\\\"),
        '\n' => out.push_str("\\n"),
        '\r' => out.push_str("\\r"),
        '\t' => out.push_str("\\t"),
        '\0' => out.push_str("\\0"),
        c if c == quote => {
            out.push('\\');
            out.push(c);
        }
        c if c.is_control() => out.push_str(&format!("\\u{{{:x}}}", c as u32)),
        c => out.push(c),
    }
}

/// The pieces of a format string's value. Adjacent text is one piece.
pub fn parse(value: &str) -> Result<Vec<Piece>, BadFormat> {
    let c: Vec<char> = value.chars().collect();
    let mut pieces = Vec::new();
    let mut lit = String::new();
    let mut i = 0;
    // Bounded: `i` grows each turn, to the end of the value.
    while i < c.len() {
        match c[i] {
            '{' if c.get(i + 1) == Some(&'{') => {
                lit.push('{');
                i += 2;
            }
            '}' if c.get(i + 1) == Some(&'}') => {
                lit.push('}');
                i += 2;
            }
            '}' => return Err(BadFormat { at: i, what: "a lone `}`" }),
            '{' => {
                let open = i;
                let (arg, at) = argument(&c, i + 1)?;
                i = at;
                let mut spec = Spec::default();
                if c.get(i) == Some(&':') {
                    let (s, at) = format_spec(&c, i + 1)?;
                    spec = s;
                    i = at;
                }
                while c.get(i).is_some_and(|ch| ch.is_whitespace()) {
                    i += 1;
                }
                if c.get(i) != Some(&'}') {
                    return Err(BadFormat { at: i, what: "a placeholder not closed by `}`" });
                }
                i += 1;
                if !lit.is_empty() {
                    pieces.push(Piece::Lit(core::mem::take(&mut lit)));
                }
                pieces.push(Piece::Arg { arg, spec, text: c[open..i].iter().collect() });
            }
            ch => {
                lit.push(ch);
                i += 1;
            }
        }
    }
    if !lit.is_empty() {
        pieces.push(Piece::Lit(lit));
    }
    Ok(pieces)
}

fn ident_start(ch: char) -> bool {
    ch.is_alphabetic() || ch == '_'
}

fn ident_char(ch: char) -> bool {
    ch.is_alphanumeric() || ch == '_'
}

/// An argument at `c[i..]`: an integer, an identifier, or nothing (the implicit counter).
fn argument(c: &[char], i: usize) -> Result<(ArgRef, usize), BadFormat> {
    let mut j = i;
    if c.get(j).is_some_and(char::is_ascii_digit) {
        while c.get(j).is_some_and(char::is_ascii_digit) {
            j += 1;
        }
        let n: String = c[i..j].iter().collect();
        let n = n.parse().map_err(|_| BadFormat { at: i, what: "an argument's index past usize" })?;
        return Ok((ArgRef::Index(n), j));
    }
    if c.get(j).is_some_and(|ch| ident_start(*ch)) {
        while c.get(j).is_some_and(|ch| ident_char(*ch)) {
            j += 1;
        }
        let name: String = c[i..j].iter().collect();
        if name == "_" {
            return Err(BadFormat { at: i, what: "`_` names no argument" });
        }
        return Ok((ArgRef::Name(name), j));
    }
    Ok((ArgRef::Next, i))
}

/// `[[fill]align][sign]['#']['0'][width]['.' precision]type` at `c[i..]`.
fn format_spec(c: &[char], mut i: usize) -> Result<(Spec, usize), BadFormat> {
    let mut s = Spec::default();
    let align_of = |ch: Option<&char>| match ch {
        Some('<') => Some(Align::Left),
        Some('>') => Some(Align::Right),
        Some('^') => Some(Align::Center),
        _ => None,
    };
    if let (Some(fill), Some(align)) = (c.get(i), align_of(c.get(i + 1))) {
        s.fill = *fill;
        s.align = Some(align);
        i += 2;
    } else if let Some(align) = align_of(c.get(i)) {
        s.align = Some(align);
        i += 1;
    }
    match c.get(i) {
        Some('+') => {
            s.plus = true;
            i += 1;
        }
        // `-` is accepted and does nothing.
        Some('-') => i += 1,
        _ => {}
    }
    if c.get(i) == Some(&'#') {
        s.alt = true;
        i += 1;
    }
    // `0` is the flag unless it is the argument of a `0$` width.
    if c.get(i) == Some(&'0') && c.get(i + 1) != Some(&'$') {
        s.zero = true;
        i += 1;
    }
    let (width, at) = count(c, i)?;
    s.width = width;
    i = at;
    if c.get(i) == Some(&'.') {
        i += 1;
        if c.get(i) == Some(&'*') {
            s.precision = Some(Count::Star);
            i += 1;
        } else {
            let (p, at) = count(c, i)?;
            s.precision = Some(p.ok_or(BadFormat { at: i, what: "a `.` with no precision" })?);
            i = at;
        }
    }
    let start = i;
    while c.get(i).is_some_and(|ch| ident_char(*ch) || *ch == '?') {
        i += 1;
    }
    let ty: String = c[start..i].iter().collect();
    s.ty = match ty.as_str() {
        "" => Trait::Display,
        "?" => Trait::Debug,
        "x?" => Trait::DebugLowerHex,
        "X?" => Trait::DebugUpperHex,
        "x" => Trait::LowerHex,
        "X" => Trait::UpperHex,
        "o" => Trait::Octal,
        "b" => Trait::Binary,
        "e" => Trait::LowerExp,
        "E" => Trait::UpperExp,
        "p" => Trait::Pointer,
        _ => return Err(BadFormat { at: start, what: "an unknown format trait" }),
    };
    Ok((s, i))
}

/// A count at `c[i..]`: an integer, or an argument before `$`; none when neither (what follows
/// is then the type: `{:x}`).
fn count(c: &[char], i: usize) -> Result<(Option<Count>, usize), BadFormat> {
    let (arg, at) = argument(c, i)?;
    if at > i && c.get(at) == Some(&'$') {
        return Ok((Some(Count::Arg(arg)), at + 1));
    }
    match arg {
        ArgRef::Index(n) => Ok((Some(Count::N(n)), at)),
        // An identifier with no `$` is the type, read by the caller.
        _ => Ok((None, i)),
    }
}
