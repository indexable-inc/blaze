//! Minimal S-expression reader for the rule DSL.
//!
//! Three forms: bare atoms (variables, rule names), double-quoted strings
//! (literals, tree-sitter queries, templates), and parenthesized lists.
//! `;` comments run to end of line. Every form remembers the 1-based line it
//! started on so later passes can report positions.

use alloc::{borrow::ToOwned, format, string::String, vec::Vec};

use crate::error::Error;

/// The deepest a list may nest. The reader, and every pass over what it read, recurses once a
/// level, so request text nested without bound would overflow the stack; a real rule nests a
/// handful of levels.
pub(crate) const MAX_DEPTH: usize = 64;

/// Maximum size of a rules file. Count forms separately to bound many tiny atoms.
pub const MAX_RULE_BYTES: usize = 4 * 1024 * 1024;
const MAX_FORMS: usize = 65_536;

/// One form as read: a fact source parses its own atoms from these.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Sexpr {
    Atom { text: String, line: usize },
    Str { text: String, line: usize },
    List { items: Vec<Self>, line: usize },
}

impl Sexpr {
    #[must_use]
    pub const fn line(&self) -> usize {
        match self {
            Self::Atom { line, .. } | Self::Str { line, .. } | Self::List { line, .. } => *line,
        }
    }
}

struct Reader<'a> {
    chars: core::iter::Peekable<core::str::Chars<'a>>,
    line: usize,
    remaining: usize,
}

impl Reader<'_> {
    fn bump(&mut self) -> Option<char> {
        let c = self.chars.next();
        if c == Some('\n') {
            self.line += 1;
        }
        c
    }

    fn skip_trivia(&mut self) {
        while let Some(&c) = self.chars.peek() {
            if c == ';' {
                while let Some(c) = self.bump() {
                    if c == '\n' {
                        break;
                    }
                }
            } else if c.is_whitespace() {
                self.bump();
            } else {
                break;
            }
        }
    }

    fn read_string<S: core::error::Error + 'static>(&mut self) -> Result<Sexpr, Error<S>> {
        let line = self.line;
        self.bump();
        let mut text = String::new();
        loop {
            let Some(c) = self.bump() else {
                return Err(Error::Dsl { line, message: "unterminated string".to_owned() });
            };
            match c {
                '"' => return Ok(Sexpr::Str { text, line }),
                '\\' => {
                    let escape_line = self.line;
                    let Some(escaped) = self.bump() else {
                        return Err(Error::Dsl {
                            line: escape_line,
                            message: "dangling `\\` at end of input".to_owned(),
                        });
                    };
                    match escaped {
                        'n' => text.push('\n'),
                        't' => text.push('\t'),
                        '"' | '\\' => text.push(escaped),
                        other => {
                            return Err(Error::Dsl {
                                line: escape_line,
                                message: format!("unknown escape `\\{}`", other.escape_debug()),
                            });
                        }
                    }
                }
                other => text.push(other),
            }
        }
    }

    fn read_atom<S: core::error::Error + 'static>(&mut self) -> Result<Sexpr, Error<S>> {
        let line = self.line;
        let mut text = String::new();
        while let Some(&c) = self.chars.peek() {
            if c.is_whitespace() || matches!(c, '(' | ')' | '"' | ';') {
                break;
            }
            if c.is_control() {
                return Err(Error::Dsl {
                    line,
                    message: format!("control character {c:?} in bare atom"),
                });
            }
            text.push(c);
            if text.len() > 256 {
                return Err(Error::Dsl { line, message: "bare atom exceeds 256 bytes".to_owned() });
            }
            self.bump();
        }
        Ok(Sexpr::Atom { text, line })
    }

    /// The next form, itself inside `depth` lists.
    fn read_form<S: core::error::Error + 'static>(
        &mut self,
        depth: usize,
    ) -> Result<Option<Sexpr>, Error<S>> {
        self.skip_trivia();
        let Some(&c) = self.chars.peek() else {
            return Ok(None);
        };
        self.remaining = self.remaining.checked_sub(1).ok_or_else(|| Error::Dsl {
            line: self.line,
            message: format!("more than {MAX_FORMS} forms in rules file"),
        })?;
        match c {
            '(' => {
                let line = self.line;
                if depth >= MAX_DEPTH {
                    return Err(Error::TooDeep { line, max: MAX_DEPTH });
                }
                self.bump();
                let mut items = Vec::new();
                loop {
                    self.skip_trivia();
                    if self.chars.peek() == Some(&')') {
                        self.bump();
                        return Ok(Some(Sexpr::List { items, line }));
                    }
                    let Some(item) = self.read_form(depth + 1)? else {
                        return Err(Error::Dsl { line, message: "unclosed `(`".to_owned() });
                    };
                    items.push(item);
                }
            }
            ')' => Err(Error::Dsl { line: self.line, message: "unexpected `)`".to_owned() }),
            '"' => self.read_string().map(Some),
            _ => self.read_atom().map(Some),
        }
    }
}

/// Read every top-level form in `src`.
///
/// # Errors
///
/// Returns [`Error::Dsl`] on unbalanced parentheses, unterminated strings, or
/// unknown string escapes, and [`Error::TooDeep`] on lists nested past [`MAX_DEPTH`].
pub(crate) fn parse<S: core::error::Error + 'static>(src: &str) -> Result<Vec<Sexpr>, Error<S>> {
    if src.len() > MAX_RULE_BYTES {
        return Err(Error::Dsl {
            line: 1,
            message: format!("rules file exceeds {MAX_RULE_BYTES} bytes"),
        });
    }
    let mut reader = Reader { chars: src.chars().peekable(), line: 1, remaining: MAX_FORMS };
    let mut forms = Vec::new();
    while let Some(form) = reader.read_form(0)? {
        forms.push(form);
    }
    Ok(forms)
}
