//! The `asm!` template reader of the baseline tier (pass/asm.rs feeds it): the template's text,
//! its placeholders already rendered as register names, read the way LLVM's AArch64 assembler
//! reads inline assembly, each statement assembled by the mnemonic table (asm/table.rs).
//!
//! What LLVM's assembler takes as a comment (llvm/lib/MC/MCParser/AsmLexer.cpp `LexSlash`,
//! `LexLineComment` and the `#` at a statement's start; AArch64MCAsmInfo.cpp, the comment and
//! separator strings), checked against the sites tempo's dependencies hold:
//! - `/* .. */` anywhere, also across lines (compact_str `"/* {value} */"`, zmij `"/*{0}*/"`,
//!   constant_time_eq `"/* {0} */"`); an unterminated one is refused, as LLVM refuses it.
//! - `//` to the end of the line, on every AArch64 target.
//! - `#` as the first character of a statement that is not blank (zeroize `"# {}"`); a `#`
//!   later in a statement is an immediate's mark (`msr dit, #1`).
//! - `;`: on Apple targets the comment string (AArch64MCAsmInfoDarwin), so the rest of the line
//!   is a comment; on ELF targets the statement separator (AArch64MCAsmInfoELF).
//!
//! Statements end at a newline (the Reference: several template strings are joined with `\n`)
//! or, on ELF, at `;`. A statement left blank once its comments are gone assembles to nothing:
//! a comment-only template emits no instruction, which is what an optimization barrier is.
//! Numeric label definitions name the next instruction address. The mnemonic table encodes
//! instructions. An unknown mnemonic, a directive (`.arch_extension`), a named label or an
//! unsupported operand form yields [`AsmError`] with the template line and token.
//!
//! [`Assembler::feed`] appends instruction words directly to the caller's code buffer.
//! [`Assembler::finish`] resolves local branches within this template. Only labels and
//! their uses need scratch space. Each statement fits in [`STATEMENT_MOST`] bytes.

mod table;

use core::{alloc::Allocator, ops::Range};

use blaze_own::{Alloc, Int, cap};

use crate::{Code, ScratchVecGuard, guard_scratch};

use crate::{
    Via,
    enc::{self, Field, Size, X16},
};

/// How a `sym` operand is reached when targeted by `bl`/`b` in an `asm!` or `naked_asm!` block.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum SymTarget {
    /// Record form (`emit_record`): `adrp x16, 0; ldr x16, [x16]; blr/br x16` (3 words) bound via
    /// an import site for function `place`.
    Record { place: u32 },
    /// Literal-word form (`emit`): `ldr x16, <literal>; [ldr x16, [x16]]; blr/br x16` (2 or 3 words).
    Literal { index: u32, via: Via },
}

/// One `bl`/`b` instruction targeting a `sym` operand, emitted at byte offset `at` of `code`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct SymSite {
    pub(crate) at: u32,
    pub(crate) sym: u32,
    pub(crate) link: bool,
}

/// The most bytes one statement holds once its comments are gone.
pub(crate) const STATEMENT_MOST: usize = 256;

/// How `;` is read: the target's object format.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Dialect {
    /// Apple (Mach-O): `;` starts a comment.
    Darwin,
    /// ELF (Linux): `;` separates statements.
    Elf,
    /// COFF (Windows): `;` separates statements.
    Coff,
}

impl Dialect {
    pub(crate) const fn of(os: crate::Os) -> Dialect {
        match os {
            crate::Os::MacOs => Dialect::Darwin,
            crate::Os::Linux => Dialect::Elf,
            crate::Os::Windows => Dialect::Coff,
        }
    }
}

/// The most bytes of a token an error keeps.
const TOKEN_MOST: usize = 24;

/// The token of the template an `asm!` refusal names: its first [`TOKEN_MOST`] bytes, and
/// whether there were more.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct AsmToken {
    bytes: [u8; TOKEN_MOST],
    len: u8,
    cut: bool,
}

impl AsmToken {
    pub(crate) fn of(text: &[u8]) -> AsmToken {
        let mut bytes = [0u8; TOKEN_MOST];
        let len = text.len().min(TOKEN_MOST);
        for (dst, &src) in bytes.iter_mut().zip(text) {
            *dst = src;
        }
        AsmToken { bytes, len: len.truncate_to(), cut: text.len() > TOKEN_MOST }
    }

    /// The kept bytes as text (a token cut inside a character shows up to its last whole one).
    pub fn text(&self) -> &str {
        let kept = self.bytes.get(..usize::from(self.len)).unwrap_or(&self.bytes);
        kept.utf8_chunks().next().map_or("", |chunk| chunk.valid())
    }

    /// Whether the token was longer than what is kept.
    pub fn cut(&self) -> bool {
        self.cut
    }
}

impl core::fmt::Display for AsmToken {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self.cut {
            true => write!(f, "`{}..`", self.text()),
            false => write!(f, "`{}`", self.text()),
        }
    }
}

/// Why a template was not assembled: the line of the template (from 1) and the token.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct AsmError {
    pub(crate) line: u32,
    pub(crate) why: &'static str,
    pub(crate) token: AsmToken,
}

/// Where the reader is in the text.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Lex {
    Code,
    /// After `//`, `;` (Apple) or a statement's first `#`: up to the newline.
    LineComment,
    /// Inside `/* .. */`; `star` when the last byte was `*`.
    BlockComment { star: bool },
}

/// An occurrence of a local number, retaining its exact spelling for diagnostics.
struct Local {
    token: Range<usize>,
    at: usize,
    line: u32,
}

impl Local {
    fn new(spellings: &mut cap::Vec<u8>, token: &[u8], at: usize, line: u32) -> Self using alloc: Alloc<'_> {
        let start = spellings.len();
        spellings.extend_from_slice(token);
        Self { token: start..spellings.len(), at, line }
    }

    /// Compare decimal numbers without an integer-size limit. Zero has an empty key.
    fn number<'a>(&self, spellings: &'a [u8]) -> &'a [u8] {
        let Some((_, mut digits)) = spellings.get(self.token.clone()).and_then(|s| s.split_last()) else {
            return &[];
        };
        while let [b'0', rest @ ..] = digits {
            digits = rest;
        }
        digits
    }

    fn error(&self, spellings: &[u8], why: &'static str) -> AsmError {
        AsmError { line: self.line, why, token: AsmToken::of(spellings.get(self.token.clone()).unwrap_or_default()) }
    }
}

/// The template reader of one `asm!` block.
pub(crate) struct Assembler<'out, 'syms, 's, A: Allocator> {
    out: &'out mut Code<A>,
    syms: &'syms [SymTarget],
    sym_sites: ScratchVecGuard<'s, SymSite>,
    spellings: ScratchVecGuard<'s, u8>,
    definitions: ScratchVecGuard<'s, Local>,
    branches: ScratchVecGuard<'s, (Local, Field, u32)>,
    scratch: Alloc<'s>,
    dialect: Dialect,
    lex: Lex,
    /// A `/` seen in code, not yet known to start a comment.
    slash: bool,
    /// The statement so far, its comments gone.
    statement: [u8; STATEMENT_MOST],
    len: usize,
    /// True until the first non-whitespace byte of this statement.
    blank: bool,
    /// The line the statement is on (from 1) and the line the reader is on.
    statement_line: u32,
    line: u32,
}

impl<'out, 'syms, 's, A: Allocator> Assembler<'out, 'syms, 's, A> {
    pub(crate) fn new(dialect: Dialect, out: &'out mut Code<A>, syms: &'syms [SymTarget], scratch: Alloc<'s>) -> Self {
        Assembler {
            out,
            syms,
            sym_sites: guard_scratch(cap::Vec::new(), scratch),
            spellings: guard_scratch(cap::Vec::new(), scratch),
            definitions: guard_scratch(cap::Vec::new(), scratch),
            branches: guard_scratch(cap::Vec::new(), scratch),
            scratch,
            dialect,
            lex: Lex::Code,
            slash: false,
            statement: [0; STATEMENT_MOST],
            len: 0,
            blank: true,
            statement_line: 1,
            line: 1,
        }
    }

    /// Reads another rendered piece of the template.
    pub(crate) fn feed(&mut self, text: &[u8]) -> Result<(), AsmError> {
        for &byte in text {
            self.byte(byte)?;
        }
        Ok(())
    }

    /// Sort D definitions once, then find each branch's nearest definition in O(log D).
    pub(crate) fn finish(mut self) -> Result<ScratchVecGuard<'s, SymSite>, AsmError> {
        if self.slash {
            self.slash = false;
            self.push(b'/')?;
        }
        if let Lex::BlockComment { .. } = self.lex {
            return Err(AsmError { line: self.line, why: "an unterminated `/*` comment", token: AsmToken::of(b"/*") });
        }
        self.end_statement()?;
        let names = self.spellings.as_slice();
        self.definitions.as_mut_slice().sort_unstable_by(|a, b| {
            (a.number(names), a.at, a.token.start).cmp(&(b.number(names), b.at, b.token.start))
        });
        for (first, second) in self.definitions.as_slice().iter().zip(self.definitions.as_slice().iter().skip(1)) {
            if first.at == second.at && first.number(names) == second.number(names) {
                return Err(second.error(names, "a local label defined twice at the same instruction address"));
            }
        }
        for (branch, field, word) in self.branches.as_slice().iter() {
            let number = branch.number(names);
            // A definition immediately before a branch is at its PC and is backward.
            let next = self.definitions.as_slice().partition_point(|d| (d.number(names), d.at) <= (number, branch.at));
            let target = if names.get(branch.token.clone()).and_then(|s| s.last()) == Some(&b'f') {
                self.definitions.as_slice().get(next)
            } else {
                next.checked_sub(1).and_then(|i| self.definitions.as_slice().get(i))
            };
            let target = target.filter(|d| d.number(names) == number)
                .ok_or_else(|| branch.error(names, "no local label in the requested direction"))?;
            let delta = target.at.widen_to::<i128>() - branch.at.widen_to::<i128>();
            let Ok(bytes) = i64::try_from(delta) else {
                return Err(branch.error(names, "local label displacement exceeds signed 64 bits"));
            };
            let patched = field.patch(*word, bytes)
                .ok_or_else(|| branch.error(names, "local label outside this branch's displacement range"))?;
            let dst = self.out.bytes.get_mut(branch.at..).and_then(|s| s.first_chunk_mut::<4>())
                .ok_or_else(|| branch.error(names, "local branch patch outside the code buffer"))?;
            *dst = patched.to_le_bytes();
        }
        Ok(self.sym_sites)
    }

    fn byte(&mut self, byte: u8) -> Result<(), AsmError> {
        match self.lex {
            Lex::LineComment => {
                if byte == b'\n' {
                    self.lex = Lex::Code;
                    self.newline()?;
                }
                Ok(())
            }
            Lex::BlockComment { star } => {
                self.lex = match (star, byte) {
                    (true, b'/') => Lex::Code,
                    (_, b'*') => Lex::BlockComment { star: true },
                    _ => Lex::BlockComment { star: false },
                };
                // A comment spanning lines leaves the statement it began in open, as LLVM's
                // lexer does (the comment is one token of trivia); the line count still moves.
                if byte == b'\n' {
                    self.line = self.line.saturating_add(1);
                }
                Ok(())
            }
            Lex::Code => {
                if self.slash {
                    self.slash = false;
                    match byte {
                        b'/' => {
                            self.lex = Lex::LineComment;
                            return Ok(());
                        }
                        b'*' => {
                            // A comment separates tokens. Dropping it outright
                            // would read `#1/**/2` as the immediate `#12`.
                            if self.len < STATEMENT_MOST
                                && self.statement.get(..self.len).and_then(|s| s.last()).is_some_and(|b| !b.is_ascii_whitespace())
                            {
                                self.push(b' ')?;
                            }
                            self.lex = Lex::BlockComment { star: false };
                            return Ok(());
                        }
                        _ => self.push(b'/')?,
                    }
                }
                match byte {
                    b'/' => {
                        self.slash = true;
                        Ok(())
                    }
                    b'\n' => self.newline(),
                    b':' => {
                        self.push(byte)?;
                        let token = trim(self.statement.get(..self.len).unwrap_or(&self.statement));
                        let digits = token.strip_suffix(b":").unwrap_or_default();
                        if !digits.is_empty() && digits.iter().all(u8::is_ascii_digit) {
                            with alloc = self.scratch {
                                self.definitions.0.push(Local::new(&mut self.spellings.0, token, self.out.bytes.len(), self.statement_line));
                            };
                            self.len = 0;
                            self.blank = true;
                        }
                        Ok(())
                    }
                    b';' => match self.dialect {
                        Dialect::Darwin => {
                            self.lex = Lex::LineComment;
                            Ok(())
                        }
                        Dialect::Elf | Dialect::Coff => self.end_statement(),
                    },
                    b'#' if self.blank => {
                        self.lex = Lex::LineComment;
                        Ok(())
                    }
                    _ => self.push(byte),
                }
            }
        }
    }

    fn push(&mut self, byte: u8) -> Result<(), AsmError> {
        let Some(slot) = self.statement.get_mut(self.len) else {
            return Err(AsmError {
                line: self.statement_line,
                why: "a statement longer than the assembler's 256-byte statement buffer",
                token: AsmToken::of(&self.statement),
            });
        };
        if self.blank {
            self.statement_line = self.line;
            self.blank = byte.is_ascii_whitespace();
        }
        *slot = byte;
        self.len += 1;
        Ok(())
    }

    fn newline(&mut self) -> Result<(), AsmError> {
        self.end_statement()?;
        self.line = self.line.saturating_add(1);
        Ok(())
    }

    /// Assembles the statement held, if it is not blank, and empties the buffer.
    fn end_statement(&mut self) -> Result<(), AsmError> {
        let len = core::mem::replace(&mut self.len, 0);
        let line = self.statement_line;
        self.statement_line = self.line;
        if self.blank {
            return Ok(());
        }
        self.blank = true;
        let text = trim(self.statement.get(..len).unwrap_or(&self.statement));
        let instruction = table::assemble(text).map_err(|(why, token)| AsmError { line, why, token: AsmToken::of(token) })?;
        match instruction {
            table::Instruction::Word(word) => self.out.bytes.extend_from_slice(&word.to_le_bytes()),
            table::Instruction::Branch { word, field, target } => {
                with alloc = self.scratch {
                    let local = Local::new(&mut self.spellings.0, target, self.out.bytes.len(), line);
                    self.branches.0.push((local, field, word));
                };
                self.out.bytes.extend_from_slice(&word.to_le_bytes());
            }
            table::Instruction::SymCall { sym, link } => {
                let Some(&target) = self.syms.get(blaze_own::blaze_int::idx(sym)) else {
                    return Err(AsmError { line, why: "a `sym` operand index out of range", token: AsmToken::of(text) });
                };
                let Ok(at) = u32::try_from(self.out.bytes.len()) else {
                    return Err(AsmError { line, why: "assembly past 4 GiB", token: AsmToken::of(text) });
                };
                with alloc = self.scratch {
                    self.sym_sites.0.push(SymSite { at, sym, link });
                };
                let branch_word = if link { enc::blr(X16) } else { enc::br(X16) };
                match target {
                    SymTarget::Record { .. } => {
                        self.out.bytes.extend_from_slice(&enc::adrp(X16, 0).to_le_bytes());
                        self.out.bytes.extend_from_slice(&enc::ldr(Size::X, X16, X16, 0).to_le_bytes());
                        self.out.bytes.extend_from_slice(&branch_word.to_le_bytes());
                    }
                    SymTarget::Literal { via, .. } => {
                        self.out.bytes.extend_from_slice(&enc::ldr_lit(X16, 0).to_le_bytes());
                        if via == Via::Slot {
                            self.out.bytes.extend_from_slice(&enc::ldr(Size::X, X16, X16, 0).to_le_bytes());
                        }
                        self.out.bytes.extend_from_slice(&branch_word.to_le_bytes());
                    }
                }
            }
        }
        Ok(())
    }
}

/// `text` without its leading and trailing ASCII blanks.
pub(crate) fn trim(text: &[u8]) -> &[u8] {
    let start = text.iter().position(|it| !it.is_ascii_whitespace()).unwrap_or(text.len());
    let end = text.iter().rposition(|it| !it.is_ascii_whitespace()).map_or(start, |it| it + 1);
    text.get(start..end).unwrap_or_default()
}
