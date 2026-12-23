// Embedded in the generated start. Keep argument bytes out of generated source.
use std::{fmt, marker::PhantomData, str::FromStr};

type Name = &'static str;
type Parameter = (Name, &'static [Name]);

#[derive(Debug)]
pub enum Error {
    NoText(Name, Name),
    Invalid(Name, Name),
    Missing(Name),
    Unknown(String),
    Ambiguous(String),
    Duplicate(Name),
    Literal(Name),
    Extra,
    Encoding,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoText(name, ty) => write!(f, "{name}: {ty} has no text form. Call this function from code."),
            Self::Invalid(name, ty) => write!(f, "{name}: expected {ty}"),
            Self::Missing(name) => write!(f, "missing value for --{name}"),
            Self::Unknown(name) => write!(f, "unknown argument {name:?}"),
            Self::Ambiguous(name) => write!(f, "ambiguous argument {name:?}. Use --parameter.field"),
            Self::Duplicate(name) => write!(f, "more than one value for {name}"),
            Self::Literal(name) => write!(f, "{name}: expected {{field: value, ...}}"),
            Self::Extra => f.write_str("too many positional arguments"),
            Self::Encoding => f.write_str("arguments must be UTF-8"),
        }
    }
}

// Dispatch at the concrete call site. Each dereference removes one candidate.
// Checking for a reader must not run a user conversion.
pub struct Probe<T>(pub PhantomData<T>);

pub trait Text<'a, T> {
    fn reader(self, name: Name) -> Result<fn(Name, &'a str) -> Result<T, Error>, Error>;
}

impl<'a, T: FromStr> Text<'a, T> for &&&Probe<T> {
    fn reader(self, _: Name) -> Result<fn(Name, &'a str) -> Result<T, Error>, Error> {
        Ok(|name, text| text.parse().map_err(|_| Error::Invalid(name, std::any::type_name::<T>())))
    }
}

impl<'a, T> Text<'a, T> for &Probe<T> {
    fn reader(self, name: Name) -> Result<fn(Name, &'a str) -> Result<T, Error>, Error> {
        Err(Error::NoText(name, std::any::type_name::<T>()))
    }
}

impl<'a> Text<'a, &'a str> for &&Probe<&'a str> {
    fn reader(self, _: Name) -> Result<fn(Name, &'a str) -> Result<&'a str, Error>, Error> {
        Ok(|_, text| Ok(text))
    }
}

macro_rules! check_text {
    ($ty:ty, $name:expr) => {{
        use $crate::arguments::Text as _;
        (&&&$crate::arguments::Probe::<$ty>(::std::marker::PhantomData)).reader($name).map(|_| ())
    }};
}

macro_rules! read_text {
    ($ty:ty, $name:expr, $text:expr) => {{
        use $crate::arguments::Text as _;
        let reader = (&&&$crate::arguments::Probe::<$ty>(::std::marker::PhantomData)).reader($name)?;
        reader($name, $text)
    }};
}

#[derive(Default)]
pub struct Arguments {
    // An entry without a field marks a whole argument, including an empty record.
    values: Vec<(Name, Option<Name>, String)>,
}

impl Arguments {
    pub fn parse(params: &[Parameter], skip: usize) -> Result<Self, Error> {
        let mut args = Self::default();
        let mut words = std::env::args_os().skip(skip + 1).map(|word| word.into_string().map_err(|_| Error::Encoding)).peekable();
        let mut positional = false;
        while let Some(word) = words.next() {
            let word = word?;
            if !positional && word == "--" {
                positional = true;
                continue;
            }
            let ((name, fields), field, value) = if let Some(flag) = word.strip_prefix("--").filter(|_| !positional) {
                let (key, inline) = match flag.split_once('=') {
                    Some((k, v)) => (k, Some(v)),
                    None => (flag, None),
                };
                let (param, field) = resolve(params, key)?;
                let value = if let Some(v) = inline {
                    v.to_owned()
                } else {
                    if matches!(words.peek(), Some(Ok(next)) if next.starts_with("--")) {
                        return Err(Error::Missing(field.unwrap_or(param.0)));
                    }
                    words.next().ok_or(Error::Missing(field.unwrap_or(param.0)))??
                };
                (param, field, value)
            } else {
                let param = params.iter().copied().find(|(p, _)| !args.values.iter().any(|(n, _, _)| n == p));
                (param.ok_or(Error::Extra)?, None, word)
            };
            if args.values.iter().any(|&(p, f, _)| p == name && (field.is_none() || f.is_none() || field == f)) {
                return Err(Error::Duplicate(field.unwrap_or(name)));
            }
            if field.is_none() && !fields.is_empty() {
                args.record(name, fields, &value)?;
            }
            args.values.push((name, field, value));
        }
        Ok(args)
    }

    fn record(&mut self, name: Name, fields: &[Name], value: &str) -> Result<(), Error> {
        let body = value.trim().strip_prefix('{').and_then(|s| s.strip_suffix('}')).ok_or(Error::Literal(name))?;
        let mut quoted = false;
        let mut escaped = false;
        let mut start = 0;
        for (end, ch) in body.char_indices().chain(std::iter::once((body.len(), ','))) {
            if escaped {
                escaped = false;
            } else if quoted && ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                quoted = !quoted;
            } else if !quoted && ch == ',' {
                let part = body[start..end].trim();
                if part.is_empty() && end == body.len() { break; }
                let (key, text) = part.split_once(':').ok_or(Error::Literal(name))?;
                let key = unquote(name, key.trim())?;
                let field = fields.iter().copied().find(|&f| f == key).ok_or(Error::Unknown(key))?;
                if self.field(name, field).is_some() {
                    return Err(Error::Duplicate(field));
                }
                self.values.push((name, Some(field), unquote(name, text.trim())?));
                start = end + 1;
            }
        }
        if quoted { return Err(Error::Literal(name)); }
        Ok(())
    }

    pub fn get(&self, name: Name) -> Result<&str, Error> {
        self.values.iter().find(|(p, f, _)| *p == name && f.is_none()).map(|v| v.2.as_str()).ok_or(Error::Missing(name))
    }

    pub fn field(&self, name: Name, field: Name) -> Option<&str> {
        self.values.iter().find(|(p, f, _)| *p == name && *f == Some(field)).map(|v| v.2.as_str())
    }
}

fn resolve(params: &[Parameter], key: &str) -> Result<(Parameter, Option<Name>), Error> {
    if let Some(&param) = params.iter().find(|(p, _)| *p == key) {
        return Ok((param, None));
    }
    let (prefix, field) = match key.split_once('.') {
        Some((p, f)) => (Some(p), f),
        None => (None, key),
    };
    let mut found = None;
    for &(name, fields) in params {
        if prefix.is_some() && prefix != Some(name) { continue; }
        if let Some(&f) = fields.iter().find(|&&f| f == field) {
            if found.is_some() { return Err(Error::Ambiguous(key.to_owned())); }
            found = Some(((name, fields), Some(f)));
        }
    }
    found.ok_or_else(|| Error::Unknown(key.to_owned()))
}

fn unquote(name: Name, text: &str) -> Result<String, Error> {
    if text.is_empty() { return Err(Error::Literal(name)); }
    if !text.contains('"') { return Ok(text.to_owned()); }
    let body = text.strip_prefix('"').and_then(|s| s.strip_suffix('"')).ok_or(Error::Literal(name))?;
    let mut out = String::new();
    let mut chars = body.chars();
    while let Some(ch) = chars.next() {
        if ch == '"' { return Err(Error::Literal(name)); }
        if ch == '\\' {
            let ch = chars.next().ok_or(Error::Literal(name))?;
            if ch != '\\' && ch != '"' { return Err(Error::Literal(name)); }
            out.push(ch);
        } else {
            out.push(ch);
        }
    }
    Ok(out)
}
