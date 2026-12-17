// Follows `compiler/rustc_ast/src/util/literal.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

//! Code related to parsing literals.

use core::{ascii, fmt, str};

use crate::ast::ByteSymbol;
use crate::span::{Span, Symbol, kw};
use syntax::unescape::{
    EscapeError, MixedUnit, unescape_byte, unescape_byte_str, unescape_c_str, unescape_char,
    unescape_str,
};
use blaze_trace::debug;

use crate::ast::token::{self, Token};
use crate::ast::{self, LitKind, MetaItemLit, StrStyle};

// Escapes a string, represented as a symbol. Reuses the original symbol,
// avoiding interning, if no changes are required.
pub fn escape_string_symbol(symbol: Symbol) -> Symbol {
    let s = symbol.as_str();

    fn requires_escape(b: &u8) -> bool {
        match *b {
            b'\\' | b'\'' | b'"' => true,
            b'\x20'..=b'\x7e' => false,
            _ => true,
        }
    }

    // Fast-path: if we don't need escaping, just return the original symbol
    let Some(position) = s.as_bytes().iter().position(requires_escape) else {
        return symbol;
    };

    // At this point we know that we need to escape something in `suffix`
    // Every byte preceding the first escape is printable ASCII.
    let (prefix, suffix) = s.split_at(position);

    // Bound the initial reservation even for large literals.
    let mut escaped = String::with_capacity(s.len().min(crate::MAX_INITIAL_CAPACITY));
    escaped.push_str(prefix);

    // Don't use escape_default() here, because using it is slower than escaping manually.
    for c in suffix.chars() {
        match c {
            '\t' => escaped.push_str("\\t"),
            '\r' => escaped.push_str("\\r"),
            '\n' => escaped.push_str("\\n"),
            '\\' => escaped.push_str("\\\\"),
            '\'' => escaped.push_str("\\'"),
            '\"' => escaped.push_str("\\\""),
            '\x20'..='\x7e' => escaped.push(c),
            c => escaped.extend(c.escape_unicode()),
        }
    }
    Symbol::intern(&escaped)
}

// Escapes a char.
pub fn escape_char_symbol(ch: char) -> Symbol {
    let s: String = ch.escape_default().map(Into::<char>::into).collect();
    Symbol::intern(&s)
}

// Escapes a byte string.
pub fn escape_byte_str_symbol(bytes: &[u8]) -> Symbol {
    let s = bytes.escape_ascii().to_string();
    Symbol::intern(&s)
}

#[derive(Debug)]
pub enum LitError {
    InvalidBool(Symbol),
    InvalidEscape(EscapeError),
    InvalidSuffix(Symbol),
    InvalidIntSuffix(Symbol),
    InvalidFloatSuffix(Symbol),
    NonDecimalFloat(u32), // u32 is the base
    InvalidInteger { base: u32, source: core::num::ParseIntError },
}

impl LitKind {
    /// Converts literal token into a semantic literal.
    pub fn from_token_lit(lit: token::Lit) -> Result<LitKind, LitError> {
        let token::Lit {
            kind,
            symbol,
            suffix,
        } = lit;
        if !kind.may_have_suffix() {
            if let Some(suffix) = suffix {
                return Err(LitError::InvalidSuffix(suffix));
            }
        }

        // Token literals can also be constructed directly, without lexer validation.
        let mut validity = Ok(());
        let mut report = |err: EscapeError| {
            if err.is_fatal() && validity.is_ok() {
                validity = Err(LitError::InvalidEscape(err));
            }
        };
        Ok(match kind {
            token::Bool => {
                if !symbol.is_bool_lit() {
                    return Err(LitError::InvalidBool(symbol));
                }
                LitKind::Bool(symbol == kw::True)
            }
            token::Byte => {
                return unescape_byte(symbol.as_str())
                    .map(LitKind::Byte)
                    .map_err(LitError::InvalidEscape);
            }
            token::Char => {
                return unescape_char(symbol.as_str())
                    .map(LitKind::Char)
                    .map_err(LitError::InvalidEscape);
            }

            // There are some valid suffixes for integer and float literals,
            // so all the handling is done internally.
            token::Integer => return integer_lit(symbol, suffix),
            token::Float => return float_lit(symbol, suffix),

            token::Str => {
                // If there are no characters requiring special treatment we can
                // reuse the symbol from the token. Otherwise, we must generate a
                // new symbol because the string in the LitKind is different to the
                // string in the token.
                let s = symbol.as_str();
                // Vanilla strings are so common we optimize for the common case where no chars
                // requiring special behaviour are present.
                let symbol = if s.contains(['\\', '\r', '"']) {
                    let mut buf = String::with_capacity(s.len().min(crate::MAX_INITIAL_CAPACITY));
                    // Force-inlining here is aggressive but the closure is
                    // called on every char in the string, so it can be hot in
                    // programs with many long strings containing escapes.
                    unescape_str(
                        s,
                        #[inline(always)]
                        |_, res| match res {
                            Ok(c) => buf.push(c),
                            Err(err) => report(err),
                        },
                    );
                    validity?;
                    Symbol::intern(&buf)
                } else {
                    symbol
                };
                LitKind::Str(symbol, ast::StrStyle::Cooked)
            }
            token::StrRaw(n) => {
                // Raw strings have no escapes so no work is needed here.
                LitKind::Str(symbol, ast::StrStyle::Raw(n))
            }
            token::ByteStr => {
                let s = symbol.as_str();
                let mut buf = Vec::with_capacity(s.len().min(crate::MAX_INITIAL_CAPACITY));
                unescape_byte_str(s, |_, res| match res {
                    Ok(b) => buf.push(b),
                    Err(err) => report(err),
                });
                validity?;
                LitKind::ByteStr(ByteSymbol::intern(&buf), StrStyle::Cooked)
            }
            token::ByteStrRaw(n) => {
                // Raw byte strings have no escapes so no work is needed here.
                let bytes = symbol.as_str().as_bytes();
                if !bytes.is_ascii() {
                    return Err(LitError::InvalidEscape(EscapeError::NonAsciiCharInByte));
                }
                LitKind::ByteStr(ByteSymbol::intern(bytes), StrStyle::Raw(n))
            }
            token::CStr => {
                let s = symbol.as_str();
                let mut buf = Vec::with_capacity(s.len().min(crate::MAX_INITIAL_CAPACITY));
                unescape_c_str(s, |_span, res| match res {
                    Ok(MixedUnit::Char(c)) => {
                        buf.extend_from_slice(c.get().encode_utf8(&mut [0; 4]).as_bytes())
                    }
                    Ok(MixedUnit::HighByte(b)) => buf.push(b.get()),
                    Err(err) => report(err),
                });
                validity?;
                buf.push(0);
                LitKind::CStr(ByteSymbol::intern(&buf), StrStyle::Cooked)
            }
            token::CStrRaw(n) => {
                // Raw strings have no escapes so we can convert the symbol
                // directly to a `Arc<u8>` after appending the terminating NUL
                // char.
                if symbol.as_str().contains('\0') {
                    return Err(LitError::InvalidEscape(EscapeError::NulInCStr));
                }
                let mut buf = symbol.as_str().to_owned().into_bytes();
                buf.push(0);
                LitKind::CStr(ByteSymbol::intern(&buf), StrStyle::Raw(n))
            }
            token::Err(guar) => LitKind::Err(guar),
        })
    }
}

impl fmt::Display for LitKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            LitKind::Byte(b) => {
                let b: String = ascii::escape_default(b).map(Into::<char>::into).collect();
                write!(f, "b'{b}'")?;
            }
            LitKind::Char(ch) => write!(f, "'{}'", escape_char_symbol(ch))?,
            LitKind::Str(sym, StrStyle::Cooked) => write!(f, "\"{}\"", escape_string_symbol(sym))?,
            LitKind::Str(sym, StrStyle::Raw(n)) => token::write_raw_string(f, "", n, sym.as_str())?,
            LitKind::ByteStr(ref byte_sym, StrStyle::Cooked) => {
                write!(f, "b\"{}\"", escape_byte_str_symbol(byte_sym.as_byte_str()))?
            }
            LitKind::ByteStr(ref bytes, StrStyle::Raw(n)) => {
                let content = bytes.as_byte_str();
                if let Ok(text) = str::from_utf8(content) {
                    if text.is_ascii() {
                        return token::write_raw_string(f, "b", n, text);
                    }
                }
                write!(f, "b\"{}\"", escape_byte_str_symbol(content))?;
            }
            LitKind::CStr(ref bytes, style) => {
                // Public AST constructors can also supply just the payload. Never
                // print the implicit terminator or return a non-writer fmt::Error.
                let bytes = bytes.as_byte_str();
                let content = bytes.strip_suffix(&[0]).unwrap_or(bytes);
                if let StrStyle::Raw(n) = style {
                    if let Ok(text) = str::from_utf8(content) {
                        return token::write_raw_string(f, "c", n, text);
                    }
                }
                write!(f, "c\"{}\"", escape_byte_str_symbol(content))?;
            }
            LitKind::Int(n, ty) => {
                write!(f, "{n}")?;
                match ty {
                    ast::LitIntType::Unsigned(ty) => write!(f, "{}", ty.name_str())?,
                    ast::LitIntType::Signed(ty) => write!(f, "{}", ty.name_str())?,
                    ast::LitIntType::Unsuffixed => {}
                }
            }
            LitKind::Float(symbol, ty) => {
                write!(f, "{symbol}")?;
                match ty {
                    ast::LitFloatType::Suffixed(ty) => write!(f, "{}", ty.name_str())?,
                    ast::LitFloatType::Unsuffixed => {}
                }
            }
            LitKind::Bool(b) => write!(f, "{}", if b { "true" } else { "false" })?,
            LitKind::Err(_) => {
                // This only shows up in places like `-Zunpretty=hir` output, so we
                // don't bother to produce something useful.
                write!(f, "<bad-literal>")?;
            }
        }

        Ok(())
    }
}

impl MetaItemLit {
    /// Converts a token literal into a meta item literal.
    pub fn from_token_lit(token_lit: token::Lit, span: Span) -> Result<MetaItemLit, LitError> {
        Ok(MetaItemLit {
            symbol: token_lit.symbol,
            suffix: token_lit.suffix,
            kind: LitKind::from_token_lit(token_lit)?,
            span,
        })
    }

    /// Cheaply converts a meta item literal into a token literal.
    pub fn as_token_lit(&self) -> token::Lit {
        let kind = match self.kind {
            LitKind::Bool(_) => token::Bool,
            LitKind::Str(_, ast::StrStyle::Cooked) => token::Str,
            LitKind::Str(_, ast::StrStyle::Raw(n)) => token::StrRaw(n),
            LitKind::ByteStr(_, ast::StrStyle::Cooked) => token::ByteStr,
            LitKind::ByteStr(_, ast::StrStyle::Raw(n)) => token::ByteStrRaw(n),
            LitKind::CStr(_, ast::StrStyle::Cooked) => token::CStr,
            LitKind::CStr(_, ast::StrStyle::Raw(n)) => token::CStrRaw(n),
            LitKind::Byte(_) => token::Byte,
            LitKind::Char(_) => token::Char,
            LitKind::Int(..) => token::Integer,
            LitKind::Float(..) => token::Float,
            LitKind::Err(guar) => token::Err(guar),
        };

        token::Lit::new(kind, self.symbol, self.suffix)
    }

    /// Converts an arbitrary token into meta item literal.
    pub fn from_token(token: &Token) -> Option<MetaItemLit> {
        token::Lit::from_token(token)
            .and_then(|token_lit| MetaItemLit::from_token_lit(token_lit, token.span).ok())
    }
}

fn strip_underscores(symbol: Symbol) -> Symbol {
    // Do not allocate a new string unless necessary.
    let s = symbol.as_str();
    if s.contains('_') {
        let mut s = s.to_string();
        s.retain(|c| c != '_');
        return Symbol::intern(&s);
    }
    symbol
}

fn filtered_float_lit(
    symbol: Symbol,
    suffix: Option<Symbol>,
    base: u32,
) -> Result<LitKind, LitError> {
    debug!("filtered_float_lit: {:?}, {:?}, {:?}", symbol, suffix, base);
    if base != 10 {
        return Err(LitError::NonDecimalFloat(base));
    }
    Ok(match suffix {
        Some(suffix) => LitKind::Float(
            symbol,
            ast::LitFloatType::Suffixed(
                ast::FloatTy::from_suffix(suffix).ok_or(LitError::InvalidFloatSuffix(suffix))?,
            ),
        ),
        None => LitKind::Float(symbol, ast::LitFloatType::Unsuffixed),
    })
}

fn float_lit(symbol: Symbol, suffix: Option<Symbol>) -> Result<LitKind, LitError> {
    debug!("float_lit: {:?}, {:?}", symbol, suffix);
    filtered_float_lit(strip_underscores(symbol), suffix, 10)
}

fn integer_lit(symbol: Symbol, suffix: Option<Symbol>) -> Result<LitKind, LitError> {
    debug!("integer_lit: {:?}, {:?}", symbol, suffix);
    let symbol = strip_underscores(symbol);
    let s = symbol.as_str();

    let (base, digits) = if let Some(digits) = s.strip_prefix("0x") {
        (16, digits)
    } else if let Some(digits) = s.strip_prefix("0o") {
        (8, digits)
    } else if let Some(digits) = s.strip_prefix("0b") {
        (2, digits)
    } else {
        (10, s)
    };

    let ty = match suffix {
        Some(suf) if suf.as_str().starts_with('f') => {
            // A float suffix makes even an integer token such as `1f64` a float.
            return filtered_float_lit(symbol, suffix, base);
        }
        Some(suf) => ast::IntTy::from_suffix(suf)
            .map(ast::LitIntType::Signed)
            .or_else(|| ast::UintTy::from_suffix(suf).map(ast::LitIntType::Unsigned))
            .ok_or(LitError::InvalidIntSuffix(suf))?,
        None => ast::LitIntType::Unsuffixed,
    };

    u128::from_str_radix(digits, base)
        .map(|i| LitKind::Int(i.into(), ty))
        .map_err(|source| LitError::InvalidInteger { base, source })
}
