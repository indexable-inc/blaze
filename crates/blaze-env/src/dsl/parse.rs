//! Tokenization, pure-effect auditing, and bounded parsing of bindings and expressions.

#![blaze::sans_io]

use blaze_lex::{Cpu, FrontmatterAllowed, LiteralKind, TokenKind, tokenize};
use blaze_own::{Arena, LinearGuard, cap::String};

use super::{LexTok, PkgSpec, PureBlazeEval, PureEvalBudget, StrBinding};
use crate::ArenaGuard;
use crate::types::{CapProfile, EnvError, HostPlatform, PkgSource, Target};

/// Forbidden ambient/impure identifiers inside `#[blaze::pure]` configs (`EffectSet::EMPTY`).
const FORBIDDEN_EFFECT_IDENTS: &[&str] = &[
    "unsafe",
    "extern",
    "std",
    "libc",
    "Command",
    "File",
    "OpenOptions",
    "TcpStream",
    "UdpSocket",
    "SystemTime",
    "Instant",
    "thread_rng",
    "RandomState",
    "env_var",
    "var_os",
];

impl<'a> PureBlazeEval<'a> {
    /// Lexes `source` using `blaze-lex`, audits `EffectSet::EMPTY` (zero ambient IO/unsafe),
    /// and prepares the deterministic evaluator.
    pub fn new(
        source: &'a str,
        host: Target,
        budget: PureEvalBudget,
        arena: Arena<'a>,
    ) -> Result<PureBlazeEval<'a>, EnvError> {
        let mut tokens = ArenaGuard::new();
        let mut offset: usize = 0;
        let mut line: u32 = 1;

        // The lexer stores byte lengths in u32. Reject unrepresentable input before lexing.
        if u32::try_from(source.len()).is_err() {
            return Err(EnvError::BoundsExceeded {
                what: "pure config source bytes",
                limit: usize::try_from(u32::MAX).unwrap_or(usize::MAX),
            });
        }
        for tok in tokenize(source, FrontmatterAllowed::No, Cpu::BASELINE) {
            let bad_span = EnvError::PureEvalSyntax { line, what: "invalid token byte range" };
            let tok_len = usize::try_from(tok.len).map_err(|_| bad_span)?;
            let end = offset.checked_add(tok_len).ok_or(bad_span)?;
            let slice = source.get(offset..end).ok_or(bad_span)?;
            let tok_line = line;

            for &b in slice.as_bytes() {
                if b == b'\n' {
                    line = line.saturating_add(1);
                }
            }
            offset = end;

            if matches!(tok.kind, TokenKind::BlockComment { terminated: false, .. }) {
                return Err(EnvError::PureEvalSyntax { line: tok_line, what: "unclosed block comment" });
            }
            if matches!(
                tok.kind,
                TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }
            ) {
                continue;
            }
            if tok.kind == TokenKind::RawIdent {
                return Err(EnvError::PureEvalSyntax { line: tok_line, what: "unsupported raw identifier" });
            }
            if tok.kind == TokenKind::Ident {
                for &banned in FORBIDDEN_EFFECT_IDENTS {
                    if slice == banned {
                        return Err(EnvError::PureEvalDisallowedEffect {
                            line: tok_line,
                            token: banned,
                        });
                    }
                }
            }

            if tokens.len() >= budget.max_tokens {
                return Err(EnvError::BoundsExceeded {
                    what: "pure config token count",
                    limit: budget.max_tokens,
                });
            }
            with alloc = arena.alloc() {
                tokens.append(LexTok { kind: tok.kind, text: slice, line: tok_line })?;
            }
        }

        // Audit forbidden path/macro patterns like `include_str!` or `env!`.
        let slice = tokens.as_slice();
        let mut i = 0;
        while i + 1 < slice.len() {
            if slice[i].kind == TokenKind::Ident && slice[i + 1].kind == TokenKind::Bang {
                match slice[i].text {
                    "env" => {
                        return Err(EnvError::PureEvalDisallowedEffect {
                            line: slice[i].line,
                            token: "env!",
                        });
                    }
                    "option_env" => {
                        return Err(EnvError::PureEvalDisallowedEffect {
                            line: slice[i].line,
                            token: "option_env!",
                        });
                    }
                    "include_str" => {
                        return Err(EnvError::PureEvalDisallowedEffect {
                            line: slice[i].line,
                            token: "include_str!",
                        });
                    }
                    "include_bytes" => {
                        return Err(EnvError::PureEvalDisallowedEffect {
                            line: slice[i].line,
                            token: "include_bytes!",
                        });
                    }
                    _ => {}
                }
            }
            i += 1;
        }

        Ok(PureBlazeEval {
            host,
            budget,
            steps: 0,
            tokens,
            pos: 0,
            bindings: ArenaGuard::new(),
        })
    }

    #[inline]
    pub(super) fn tick(&mut self) -> Result<(), EnvError> {
        if self.steps >= self.budget.max_steps {
            return Err(EnvError::PureEvalStepBudgetExceeded { max_steps: self.budget.max_steps });
        }
        self.steps += 1;
        Ok(())
    }

    #[inline]
    pub(super) fn peek(&self) -> Option<LexTok<'a>> {
        self.tokens.as_slice().get(self.pos).copied()
    }

    #[inline]
    pub(super) fn bump(&mut self) -> Option<LexTok<'a>> {
        let tok = self.peek()?;
        self.pos += 1;
        Some(tok)
    }

    #[inline]
    pub(super) fn current_line(&self) -> u32 {
        match self.peek() {
            Some(tok) => tok.line,
            None => self.tokens.as_slice().last().map_or(1, |t| t.line),
        }
    }

    fn bind_str(&mut self, arena: Arena<'a>, name: &'a str, value: &'a str) -> Result<(), EnvError> {
        // Append shadowing bindings so a completed branch can restore the outer scope.
        if self.bindings.len() >= self.budget.max_bindings {
            return Err(EnvError::BoundsExceeded {
                what: "pure config bindings",
                limit: self.budget.max_bindings,
            });
        }
        with alloc = arena.alloc() { self.bindings.append(StrBinding { name, value }) }
    }

    fn lookup_str(&self, name: &str) -> Option<&'a str> {
        for b in self.bindings.as_slice().iter().rev() {
            if b.name == name {
                return Some(b.value);
            }
        }
        None
    }

    pub(super) fn skip_attributes(&mut self) -> Result<(), EnvError> {
        while let Some(tok) = self.peek() {
            self.tick()?;
            if tok.kind == TokenKind::Pound {
                self.bump();
                if self.peek().is_some_and(|t| t.kind == TokenKind::Bang) {
                    self.bump();
                }
                self.skip_balanced(TokenKind::OpenBracket, TokenKind::CloseBracket)?;
            } else {
                break;
            }
        }
        Ok(())
    }

    pub(super) fn skip_balanced(&mut self, open: TokenKind, close: TokenKind) -> Result<(), EnvError> {
        let start_line = self.current_line();
        if self.peek().is_none_or(|t| t.kind != open) {
            return Err(EnvError::PureEvalSyntax {
                line: start_line,
                what: "expected opening delimiter",
            });
        }
        self.bump();
        let mut depth: u32 = 1;
        while depth > 0 {
            self.tick()?;
            let Some(tok) = self.bump() else {
                return Err(EnvError::PureEvalSyntax {
                    line: start_line,
                    what: "unclosed delimiter",
                });
            };
            if tok.kind == open {
                depth = depth.saturating_add(1);
            } else if tok.kind == close {
                depth -= 1;
            }
        }
        Ok(())
    }

    pub(super) fn expect_kind(&mut self, kind: TokenKind, what: &'static str) -> Result<LexTok<'a>, EnvError> {
        let line = self.current_line();
        match self.bump() {
            Some(tok) if tok.kind == kind => Ok(tok),
            Some(_) | None => Err(EnvError::PureEvalSyntax { line, what }),
        }
    }

    pub(super) fn expect_ident(&mut self, expected: &'static str) -> Result<(), EnvError> {
        let line = self.current_line();
        match self.bump() {
            Some(tok) if tok.kind == TokenKind::Ident && tok.text == expected => Ok(()),
            Some(_) | None => Err(EnvError::PureEvalSyntax { line, what: expected }),
        }
    }

    pub(super) fn parse_str_value(&mut self, arena: Arena<'a>) -> Result<&'a str, EnvError> {
        let line = self.current_line();
        let Some(tok) = self.bump() else {
            return Err(EnvError::PureEvalSyntax { line, what: "expected string literal or binding" });
        };
        if matches!(tok.kind, TokenKind::Literal { kind: LiteralKind::Str { terminated: true }, .. }) {
            return unescape_str_literal(tok.text, tok.line, arena);
        }
        if tok.kind != TokenKind::Ident {
            return Err(EnvError::PureEvalSyntax { line, what: "expected string expression" });
        }
        if tok.text == "host" && self.peek().is_some_and(|t| t.kind == TokenKind::Dot) {
            self.bump();
            let field = self.expect_kind(TokenKind::Ident, "expected field or method name")?;
            if self.peek().is_some_and(|t| t.kind == TokenKind::OpenParen) {
                self.bump();
                self.expect_kind(TokenKind::CloseParen, "target methods take no arguments")?;
            }
            return match field.text {
                "arch" => Ok(self.host.arch),
                "os" => Ok(self.host.os),
                "triple" => Ok(self.host.platform.triple()),
                _ => Err(EnvError::PureEvalUnknownBinding { line: field.line }),
            };
        }
        self.lookup_str(tok.text).ok_or(EnvError::PureEvalUnknownBinding { line: tok.line })
    }

    pub(super) fn parse_u16_value(&mut self) -> Result<u16, EnvError> {
        let line = self.current_line();
        let Some(tok) = self.bump() else {
            return Err(EnvError::PureEvalSyntax { line, what: "expected u16 integer literal" });
        };
        if !matches!(tok.kind, TokenKind::Literal { kind: LiteralKind::Int { .. }, .. }) {
            return Err(EnvError::PureEvalSyntax { line, what: "expected u16 integer literal" });
        }
        parse_u16_literal(tok.text).ok_or(EnvError::PureEvalSyntax {
            line,
            what: "integer literal out of u16 range",
        })
    }

    pub(super) fn parse_bool_expr(&mut self) -> Result<bool, EnvError> {
        self.tick()?;
        let line = self.current_line();
        let neg = if self.peek().is_some_and(|t| t.kind == TokenKind::Bang) {
            self.bump();
            true
        } else {
            false
        };
        let Some(tok) = self.bump() else {
            return Err(EnvError::PureEvalSyntax { line, what: "expected boolean condition" });
        };
        let base = if tok.kind == TokenKind::Ident && tok.text == "true" {
            true
        } else if tok.kind == TokenKind::Ident && tok.text == "false" {
            false
        } else if tok.kind == TokenKind::Ident
            && tok.text == "host"
            && self.peek().is_some_and(|t| t.kind == TokenKind::Dot)
        {
            self.bump();
            let method = self.expect_kind(TokenKind::Ident, "expected target predicate method")?;
            if self.peek().is_some_and(|t| t.kind == TokenKind::OpenParen) {
                self.bump();
                self.expect_kind(TokenKind::CloseParen, "target predicates take no arguments")?;
            }
            match method.text {
                "is_darwin" => self.host.is_darwin(),
                "is_linux" => self.host.is_linux(),
                "is_bare_metal" => self.host.is_bare_metal(),
                _ => {
                    return Err(EnvError::PureEvalSyntax {
                        line: method.line,
                        what: "unknown Target predicate (expected is_darwin, is_linux, or is_bare_metal)",
                    });
                }
            }
        } else {
            return Err(EnvError::PureEvalSyntax { line, what: "unsupported pure boolean condition" });
        };
        Ok(if neg { !base } else { base })
    }

    pub(super) fn binding_name(&mut self) -> Result<&'a str, EnvError> {
        self.bump(); // const or let
        if self.peek().is_some_and(|t| t.text == "mut") {
            self.bump();
        }
        let name = self.expect_kind(TokenKind::Ident, "expected binding name")?;
        if self.peek().is_some_and(|t| t.kind == TokenKind::Colon) {
            self.bump();
            if self.peek().is_some_and(|t| t.kind == TokenKind::And) {
                self.bump();
                if self.peek().is_some_and(|t| t.text == "'static") {
                    self.bump();
                }
            }
            self.expect_kind(TokenKind::Ident, "expected binding type")?;
        }
        self.expect_kind(TokenKind::Eq, "expected `=` in binding")?;
        Ok(name.text)
    }

    pub(super) fn bind_value(&mut self, arena: Arena<'a>, name: &'a str) -> Result<(), EnvError> {
        let value = self.parse_str_value(arena)?;
        self.expect_kind(TokenKind::Semi, "expected `;` after string binding")?;
        self.bind_str(arena, name, value)
    }

    pub(super) fn parse_pkg_arg(&mut self, arena: Arena<'a>) -> Result<PkgSpec<'a>, EnvError> {
        let line = self.current_line();
        self.expect_ident("Pkg")?;
        self.expect_kind(TokenKind::Colon, "expected `::` after `Pkg`")?;
        self.expect_kind(TokenKind::Colon, "expected `::` after `Pkg`")?;
        let ctor = self.expect_kind(TokenKind::Ident, "expected `Pkg` constructor")?;
        self.expect_kind(TokenKind::OpenParen, "expected `(` after `Pkg::<ctor>`")?;
        let name = self.parse_str_value(arena)?;
        self.expect_kind(TokenKind::Comma, "expected `,` between package name and version")?;
        let version = self.parse_str_value(arena)?;
        if self.peek().is_some_and(|t| t.kind == TokenKind::Comma) {
            self.bump();
        }
        self.expect_kind(TokenKind::CloseParen, "expected `)` closing `Pkg` constructor")?;

        let target = self.host.platform;
        let mut pkg = match ctor.text {
            "attested" => PkgSpec::attested(name, version, target),
            "release" => PkgSpec::release(name, version, target),
            "registry" => PkgSpec::registry(name, version, target),
            "repo" => PkgSpec {
                name,
                source: PkgSource::Repo,
                version_req: version,
                bin: "",
                target,
                cap_profile: CapProfile::Workspace,
            },
            _ => {
                return Err(EnvError::PureEvalSyntax {
                    line,
                    what: "unknown `Pkg` constructor (expected attested, release, registry, or repo)",
                });
            }
        };

        // Optional fluent `.bin("...")` / `.cap("...")` modifiers on `Pkg`.
        while self.peek().is_some_and(|t| t.kind == TokenKind::Dot) {
            self.tick()?;
            self.bump();
            let method = self.expect_kind(TokenKind::Ident, "expected `Pkg` method")?;
            self.expect_kind(TokenKind::OpenParen, "expected `(`")?;
            match method.text {
                "bin" => {
                    pkg.bin = self.parse_str_value(arena)?;
                }
                "cap" => {
                    let raw = self.parse_str_value(arena)?;
                    pkg.cap_profile = CapProfile::parse(raw).ok_or(EnvError::PureEvalSyntax {
                        line: method.line,
                        what: "unknown capability profile in `.cap(..)`",
                    })?;
                }
                "target" => {
                    let raw = self.parse_str_value(arena)?;
                    pkg.target = HostPlatform::parse(raw).ok_or(EnvError::PureEvalSyntax {
                        line: method.line,
                        what: "unknown target in `.target(..)`",
                    })?;
                }
                _ => {
                    return Err(EnvError::PureEvalSyntax {
                        line: method.line,
                        what: "unknown `Pkg` modifier method",
                    });
                }
            }
            if self.peek().is_some_and(|t| t.kind == TokenKind::Comma) {
                self.bump();
            }
            self.expect_kind(TokenKind::CloseParen, "expected `)`")?;
        }
        Ok(pkg)
    }
}

fn unescape_str_literal<'a>(
    raw: &'a str,
    line: u32,
    arena: Arena<'a>,
) -> Result<&'a str, EnvError> {
    let inner = raw
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .ok_or(EnvError::PureEvalSyntax { line, what: "invalid string literal quotes" })?;
    if !inner.contains('\\') {
        return Ok(inner);
    }
    let mut out = LinearGuard::new(String::new(), String::drop_in_bump);
    let bytes = inner.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            i += 1;
            let Some(&esc) = bytes.get(i) else {
                return Err(EnvError::PureEvalSyntax { line, what: "trailing backslash in string" });
            };
            let ch = match esc {
                b'n' => '\n',
                b'r' => '\r',
                b't' => '\t',
                b'\\' => '\\',
                b'"' => '"',
                b'\'' => '\'',
                b'0' => '\0',
                _ => {
                    return Err(EnvError::PureEvalSyntax {
                        line,
                        what: "unsupported string escape sequence",
                    });
                }
            };
            with alloc = arena.alloc() { out.try_push(ch) }.map_err(|_| EnvError::AllocFailed)?;
            i += 1;
        } else {
            let ch = inner.get(i..).and_then(|tail| tail.chars().next())
                .ok_or(EnvError::PureEvalSyntax { line, what: "invalid string character boundary" })?;
            with alloc = arena.alloc() { out.try_push(ch) }.map_err(|_| EnvError::AllocFailed)?;
            i += ch.len_utf8();
        }
    }
    arena.try_put_str(out.as_str()).map_err(|_| EnvError::AllocFailed)
}

fn parse_u16_literal(raw: &str) -> Option<u16> {
    let clean = raw.trim();
    if let Some(oct) = clean.strip_prefix("0o") {
        let mut val: u16 = 0;
        let mut saw_digit = false;
        for &b in oct.as_bytes() {
            if b == b'_' {
                continue;
            }
            if !(b'0'..=b'7').contains(&b) {
                return None;
            }
            saw_digit = true;
            val = val.checked_mul(8)?.checked_add(u16::from(b - b'0'))?;
        }
        return if saw_digit { Some(val) } else { None };
    }
    let mut val: u16 = 0;
    let mut saw_digit = false;
    for &b in clean.as_bytes() {
        if b == b'_' {
            continue;
        }
        if !b.is_ascii_digit() {
            return None;
        }
        saw_digit = true;
        val = val.checked_mul(10)?.checked_add(u16::from(b - b'0'))?;
    }
    if saw_digit { Some(val) } else { None }
}
