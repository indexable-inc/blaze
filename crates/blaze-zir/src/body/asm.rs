//! `asm!` lowered with its operands: `builtin # asm(..)`, the form blaze-expand writes for
//! `asm!` (its `fn asm`), becomes one [`Expr::Asm`] whose row is an [`AsmForm`]: the
//! templates' pieces (text, the operand a placeholder names with its modifier, and the line
//! break between two template strings), the operands (direction, register class or explicit
//! register, expressions), the options and the `clobber_abi` names. `naked_asm!`'s form
//! (`builtin # naked_asm(..)`) lowers the same way, marked [`AsmForm::NAKED`] and held to its
//! own rules. `global_asm!`'s form (`builtin # global_asm(..)`, which the expander writes when
//! the call's path resolves to the library's builtin) is refused ([`Why::Asm`]) until it has a
//! lowering of its own.
//!
//! What is checked here is what the Reference states from the syntax alone (inline-assembly,
//! "Template string arguments", "Options", "ABI clobbers"): every placeholder names an operand,
//! every named and positional operand is used, positional operands come first, the options'
//! combinations, and generic-class outputs beside `clobber_abi`. Each refusal is a
//! [`DiagKind::Asm`] naming its [`AsmRule`]. What needs the target or the types (which
//! classes, registers and modifiers exist, an operand's type, `att_syntax` off x86, two
//! operands on one register, labels beside outputs under `asm_goto_with_outputs`) is the
//! checker's.
//!
//! The parser's nodes inside `ASM_EXPR` (`ASM_OPERAND_NAMED`, `ASM_CLOBBER_ABI`,
//! `ASM_OPTIONS`) are each packed into one value by [`Machine::asm_part`] when they close; the
//! nodes inside those read through (their tokens and lowered children are the part's).

use blaze_hash::cap::Map;
use blaze_own::{Alloc, cap::Vec};
use blaze_surface::Range;
use parser::LexedStr;
use parser::SyntaxKind::{
    self, ASM_KW, ATT_SYNTAX_KW, BUILTIN_KW, CLOBBER_ABI_KW, COMMA, CONST_KW, EOF, EQ, FAT_ARROW,
    GLOBAL_ASM_KW, INLATEOUT_KW, INOUT_KW, IN_KW, LABEL_KW, LATEOUT_KW, L_PAREN, MAY_UNWIND_KW,
    NAKED_ASM_KW, NOMEM_KW, NORETURN_KW, NOSTACK_KW, OPTIONS_KW, OUT_KW, POUND, PRESERVES_FLAGS_KW,
    PURE_KW, RAW_KW, READONLY_KW, R_PAREN, STRING, SYM_KW,
};

use crate::body::view::{Lens, ZirBodyView};
use crate::body::form::{
    BadRow, BodyRange, DiagKind, Expr, ExprId, List, Lit, NONE, Name, NameIdx, Node, PathIdx,
    ROW_ASM, ROW_ASM_CLOBBER, ROW_ASM_OPERAND, ROW_ASM_OPTIONS, ROW_ASM_PIECE, ROW_ATTR, RowIdx,
    Why, opt, unopt,
};
use crate::body::machine::{Frame, Machine, V, Val, idx};

/// The architecture selected by the body's `target_arch` cfg reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AsmArch {
    Aarch64,
    X86_64,
}

/// A part of an `asm!` that was refused where it closed (its diagnostic already written):
/// [`Node::e`] of the value it leaves.
const BROKEN: u32 = 1;

/// `asm!`'s builtin form, a row: the pieces (rows of [`AsmPiece`], all templates in order),
/// the operands (rows of [`AsmOperand`], in the order written; a piece's `index` is a
/// position here), the options (the `AsmForm::PURE` .. bits) and the `clobber_abi` names
/// (`ids` of [`NameIdx`], each one string's contents, in the order written).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AsmForm {
    pub pieces: List,
    pub operands: List,
    pub options: u16,
    pub clobber_abis: List,
    /// The target's architecture, read as `target_arch` atoms at the `asm!`
    /// (machine/asm_arch.rs): `None` when no tabled one holds. Kept in `flags` bits 12..16.
    pub arch: Option<crate::body::asm::AsmArch>,
}

impl AsmForm {
    /// The option bits, the same as blaze-lir's `AsmRec` bits.
    pub const PURE: u16 = 1 << 0;
    pub const NOMEM: u16 = 1 << 1;
    pub const READONLY: u16 = 1 << 2;
    pub const PRESERVES_FLAGS: u16 = 1 << 3;
    pub const NORETURN: u16 = 1 << 4;
    pub const NOSTACK: u16 = 1 << 5;
    pub const ATT_SYNTAX: u16 = 1 << 6;
    pub const RAW: u16 = 1 << 7;
    pub const MAY_UNWIND: u16 = 1 << 8;
    /// `naked_asm!` (the Reference, `[asm.scope.naked_asm]`): implicitly `noreturn`, only
    /// `const`/`sym` operands and `att_syntax`/`raw` options.
    pub const NAKED: u16 = 1 << 9;

    pub(crate) fn encode(self) -> Node {
        let mut n = Node::of(ROW_ASM);
        n.a = self.pieces.start;
        n.b = self.pieces.len;
        n.c = self.operands.start;
        n.d = self.operands.len;
        n.e = self.clobber_abis.start;
        n.f = self.clobber_abis.len;
        let arch: u16 = match self.arch {
            None => 0,
            Some(crate::body::asm::AsmArch::Aarch64) => 1,
            Some(crate::body::asm::AsmArch::X86_64) => 2,
        };
        n.flags = (self.options & 0x0fff) | (arch << 12);
        n
    }

    pub(crate) fn decode(n: Node) -> Result<AsmForm, BadRow> {
        if n.tag != ROW_ASM || n.flags & 0x0c00 != 0 {
            return Err(BadRow { column: "asm", tag: n.tag });
        }
        let arch = match n.flags >> 12 {
            0 => None,
            1 => Some(crate::body::asm::AsmArch::Aarch64),
            2 => Some(crate::body::asm::AsmArch::X86_64),
            _ => return Err(BadRow { column: "asm", tag: n.tag }),
        };
        Ok(AsmForm {
            pieces: List { start: n.a, len: n.b },
            operands: List { start: n.c, len: n.d },
            options: n.flags & 0x0fff,
            clobber_abis: List { start: n.e, len: n.f },
            arch,
        })
    }
}

/// One piece of an `asm!` template.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AsmPiece {
    /// Text, by its range in a template literal. `{{` and `}}` are cut to one brace (the range
    /// ends after the first, the next piece starts after the second). `cooked`: the literal is
    /// not raw, so its string escapes (`\n`, `\t`, a line continuation) are still to be applied
    /// to the range's text. A doubled brace keeps the first brace's full source spelling.
    Text { text: BodyRange, cooked: bool },
    /// `{}`, `{0}` or `{name}`, with `:m` a one-character modifier: the operand's position
    /// among the [`AsmForm`]'s operands, the modifier, and the placeholder's range (braces
    /// included) for the checker's refusals.
    Operand { index: u32, modifier: Option<char>, at: BodyRange },
    /// The `\n` between two template strings: the Reference, "Template string arguments": "an
    /// asm! with multiple template string arguments is treated as if all the strings were
    /// concatenated with a \n between them".
    Line,
}

impl AsmPiece {
    pub(crate) fn encode(self) -> Node {
        let mut n = Node::of(ROW_ASM_PIECE);
        match self {
            AsmPiece::Text { text, cooked } => {
                n.a = text.raw().start;
                n.b = text.raw().end;
                n.flags = if cooked { 4 } else { 0 };
            }
            AsmPiece::Operand { index, modifier, at } => {
                n.a = at.raw().start;
                n.b = at.raw().end;
                n.c = index;
                n.d = match modifier {
                    Some(m) => u32::from(m),
                    None => NONE,
                };
                n.flags = 1;
            }
            AsmPiece::Line => n.flags = 2,
        }
        n
    }

    pub(crate) fn decode(n: Node, lens: Lens) -> Result<AsmPiece, BadRow> {
        let bad = BadRow { column: "asm pieces", tag: n.tag };
        if n.tag != ROW_ASM_PIECE {
            return Err(bad);
        }
        let range = BodyRange::new(Range::new(n.a, n.b), lens);
        Ok(match n.flags {
            0 | 4 => AsmPiece::Text { text: range, cooked: n.flags == 4 },
            1 => {
                let modifier = match n.d {
                    NONE => None,
                    m => Some(char::from_u32(m).ok_or(bad)?),
                };
                AsmPiece::Operand { index: n.c, modifier, at: range }
            }
            2 => AsmPiece::Line,
            _ => return Err(bad),
        })
    }
}

/// How an operand passes its value: the Reference, inline-assembly, "Operand type".
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AsmKind {
    In,
    Out,
    LateOut,
    InOut,
    InLateOut,
    /// `sym path`: [`AsmOperand::expr`] is the path as an expression (a local is the
    /// checker's refusal: the Reference, "`sym <path>`": "`<path>` must refer to a `fn` or
    /// `static`").
    Sym,
    /// `const expr`.
    Const,
    /// `label { .. }`: [`AsmOperand::expr`] is the block.
    Label,
}

impl AsmKind {
    const ALL: [AsmKind; 8] = [
        AsmKind::In,
        AsmKind::Out,
        AsmKind::LateOut,
        AsmKind::InOut,
        AsmKind::InLateOut,
        AsmKind::Sym,
        AsmKind::Const,
        AsmKind::Label,
    ];

    const fn code(self) -> u16 {
        match self {
            AsmKind::In => 0,
            AsmKind::Out => 1,
            AsmKind::LateOut => 2,
            AsmKind::InOut => 3,
            AsmKind::InLateOut => 4,
            AsmKind::Sym => 5,
            AsmKind::Const => 6,
            AsmKind::Label => 7,
        }
    }

    /// Whether the operand writes a place (or discards with `_`) at the end of the assembly.
    pub const fn is_output(self) -> bool {
        matches!(self, AsmKind::Out | AsmKind::LateOut | AsmKind::InOut | AsmKind::InLateOut)
    }
}

/// A register operand's `<reg>`: the Reference, "Register operands": "Input and output
/// operands can be specified either as an explicit register or as a register class".
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AsmReg {
    /// `in(reg)`: the class's name as written.
    Class(NameIdx),
    /// `in("x0")`: the string's contents.
    Explicit(NameIdx),
}

/// One operand, a row: its name with `name = ..`, its kind, its register (only `in`, `out`,
/// `lateout`, `inout` and `inlateout` have one), its expression (the input or the place; a
/// `const`'s expression; a `sym`'s path; a `label`'s block) and, for `inout(..) a => b`, the
/// output place `b`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AsmOperand {
    pub name: Option<NameIdx>,
    pub kind: AsmKind,
    pub reg: Option<AsmReg>,
    pub expr: ExprId,
    pub out_expr: Option<ExprId>,
}

impl AsmOperand {
    pub(crate) fn encode(self) -> Node {
        let mut n = Node::of(ROW_ASM_OPERAND);
        n.a = opt(self.name.map(|n| n.0));
        let (reg, explicit) = match self.reg {
            Some(AsmReg::Class(r)) => (r.0, 0),
            Some(AsmReg::Explicit(r)) => (r.0, 1 << 4),
            None => (NONE, 0),
        };
        n.b = reg;
        n.c = self.expr.0;
        n.d = opt(self.out_expr.map(|e| e.0));
        n.flags = self.kind.code() | explicit;
        n
    }

    pub(crate) fn decode(n: Node) -> Result<AsmOperand, BadRow> {
        let bad = BadRow { column: "asm operands", tag: n.tag };
        if n.tag != ROW_ASM_OPERAND || n.flags & !0x1f != 0 || n.c == NONE {
            return Err(bad);
        }
        let kind = *AsmKind::ALL.get(usize::from(n.flags & 15)).ok_or(bad)?;
        let reg = match (unopt(n.b), n.flags & (1 << 4) != 0) {
            (Some(r), false) => Some(AsmReg::Class(NameIdx(r))),
            (Some(r), true) => Some(AsmReg::Explicit(NameIdx(r))),
            (None, false) => None,
            (None, true) => return Err(bad),
        };
        let valid = match kind {
            AsmKind::In | AsmKind::Out | AsmKind::LateOut => reg.is_some() && n.d == NONE,
            AsmKind::InOut | AsmKind::InLateOut => reg.is_some(),
            AsmKind::Sym | AsmKind::Const | AsmKind::Label => reg.is_none() && n.d == NONE,
        };
        if !valid {
            return Err(bad);
        }
        Ok(AsmOperand {
            name: unopt(n.a).map(NameIdx),
            kind,
            reg,
            expr: ExprId(n.c),
            out_expr: unopt(n.d).map(ExprId),
        })
    }
}

/// Why an `asm!` is refused: the rule of the Reference (inline-assembly) it breaks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AsmRule {
    /// No template string ("asm.ts-args.one-or-more": "An asm! invocation may have one or
    /// more template string arguments").
    NoTemplate,
    /// A template that is no string literal ("FormatString → STRING_LITERAL |
    /// RAW_STRING_LITERAL | MacroInvocation"; a macro call is [`Why::NonStringTemplate`]).
    TemplateNotString,
    /// A `}` that closes nothing and is not `}}` ("asm.ts-args.syntax": "the same syntax as
    /// format strings"; alloc's fmt docs: "maybe_format := '{' '{' | '}' '}' | format").
    UnmatchedClose,
    /// A `{` with no `}` after it in its template.
    UnclosedPlaceholder,
    /// A placeholder whose argument is neither empty, an integer nor an identifier (alloc's
    /// fmt docs: "argument := integer | identifier").
    BadPlaceholder,
    /// A modifier that is not one character ("asm.template-modifiers.only-one": "Only one
    /// modifier is allowed per template placeholder").
    ModifierNotOneChar,
    /// `{}` or `{n}` past the positional operands ("asm.ts-args.register-operands": "Explicit
    /// register operands cannot be used by placeholders in the template string"; a named
    /// operand is reached by its name: "accessed in order, by index, or by name").
    NoSuchPositional,
    /// `{name}` naming no operand ("asm.ts-args.no-implicit": "implicit named arguments ...
    /// are not supported").
    NoSuchName,
    /// A named or positional operand no placeholder uses ("asm.ts-args.at-least-once": "All
    /// other named and positional operands must appear at least once in the template
    /// string").
    UnusedOperand,
    /// An unnamed class operand after a named or explicit-register one
    /// ("asm.ts-args.positional-first": "positional arguments must appear before named
    /// arguments and explicit register operands").
    PositionalAfterNamed,
    /// `name = in("x0") ..`: a name no placeholder may use ("asm.ts-args.register-operands").
    NamedExplicitRegister,
    /// Two operands of one name: `{name}` would name both ("accessed ... by name").
    DuplicateName,
    /// A register-class output beside `clobber_abi` ("asm.abi-clobbers.must-specify": "all
    /// outputs must specify an explicit register").
    ClassOutputWithClobberAbi,
    /// `clobber_abi()` with no ABI ("ClobberAbi → clobber_abi ( Abi ( , Abi )* ,? )").
    ClobberAbiEmpty,
    /// "asm.options.checks-mutually-exclusive": "The nomem and readonly options are mutually
    /// exclusive".
    NomemAndReadonly,
    /// "asm.options.supported-options-pure": "The pure option must be combined with either the
    /// nomem or readonly options".
    PureNeedsNomemOrReadonly,
    /// "asm.options.checks-pure": "It is a compile-time error to specify pure on an asm block
    /// with no outputs or only discarded outputs (_)".
    PureWithoutOutputs,
    /// "asm.options.checks-noreturn": "It is a compile-time error to specify noreturn on an asm
    /// block with outputs and without labels".
    NoreturnWithOutputs,
    /// An attribute other than `cfg`/`cfg_attr` on an operand ("asm.attributes.supported-
    /// attributes": "Other attributes are parsed but rejected").
    AttributeNotCfg,
    /// A register or label operand in `naked_asm!` ("asm.scope.naked_asm": only `const` and `sym`).
    NakedOperand,
    /// `clobber_abi` in `naked_asm!` ("asm.scope.naked_asm": disallowed).
    NakedClobberAbi,
    /// An option other than `att_syntax` or `raw` in `naked_asm!`.
    NakedOption,
    /// A part the parser left incomplete (its syntax error is reported too).
    Malformed,
}

impl AsmRule {
    const ALL: [AsmRule; 23] = [
        AsmRule::NoTemplate,
        AsmRule::TemplateNotString,
        AsmRule::UnmatchedClose,
        AsmRule::UnclosedPlaceholder,
        AsmRule::BadPlaceholder,
        AsmRule::ModifierNotOneChar,
        AsmRule::NoSuchPositional,
        AsmRule::NoSuchName,
        AsmRule::UnusedOperand,
        AsmRule::PositionalAfterNamed,
        AsmRule::NamedExplicitRegister,
        AsmRule::DuplicateName,
        AsmRule::ClassOutputWithClobberAbi,
        AsmRule::ClobberAbiEmpty,
        AsmRule::NomemAndReadonly,
        AsmRule::PureNeedsNomemOrReadonly,
        AsmRule::PureWithoutOutputs,
        AsmRule::NoreturnWithOutputs,
        AsmRule::AttributeNotCfg,
        AsmRule::NakedOperand,
        AsmRule::NakedClobberAbi,
        AsmRule::NakedOption,
        AsmRule::Malformed,
    ];

    /// Its code in a diagnostic's row ([`Node::c`]).
    pub(crate) fn code(self) -> u32 {
        let at = AsmRule::ALL.iter().position(|r| *r == self);
        at.map_or(NONE, idx)
    }

    pub(crate) fn of_code(code: u32) -> Option<AsmRule> {
        AsmRule::ALL.get(usize::try_from(code).unwrap_or(usize::MAX)).copied()
    }
}

impl ZirBodyView<'_> {
    pub fn asm_form(&self, n: Node) -> Result<AsmForm, BadRow> {
        AsmForm::decode(n)
    }

    pub fn asm_piece(&self, n: Node) -> Result<AsmPiece, BadRow> {
        AsmPiece::decode(n, self.lens())
    }

    pub fn asm_operand(&self, n: Node) -> Result<AsmOperand, BadRow> {
        AsmOperand::decode(n)
    }
}

/// Why an `asm!` gives no form: a rule it breaks (a diagnostic) or a form not lowered.
#[derive(Clone, Copy, Debug)]
enum Refusal {
    Rule(AsmRule, Range),
    Form(Why, Range),
}

/// What a template expression is, read before its slot becomes a hole.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TemplateKind {
    Lit,
    Macro,
    Other,
}

static OPTION_BIT: [Option<u16>; crate::SYNTAX_KINDS] = crate::syntax_table(Option::<u16>::None, &[
    (PURE_KW, Some(AsmForm::PURE)),
    (NOMEM_KW, Some(AsmForm::NOMEM)),
    (READONLY_KW, Some(AsmForm::READONLY)),
    (PRESERVES_FLAGS_KW, Some(AsmForm::PRESERVES_FLAGS)),
    (NORETURN_KW, Some(AsmForm::NORETURN)),
    (NOSTACK_KW, Some(AsmForm::NOSTACK)),
    (ATT_SYNTAX_KW, Some(AsmForm::ATT_SYNTAX)),
    (RAW_KW, Some(AsmForm::RAW)),
    (MAY_UNWIND_KW, Some(AsmForm::MAY_UNWIND)),
]);

static OPERAND_KIND: [Option<AsmKind>; crate::SYNTAX_KINDS] = crate::syntax_table(Option::<AsmKind>::None, &[
    (IN_KW, Some(AsmKind::In)),
    (OUT_KW, Some(AsmKind::Out)),
    (LATEOUT_KW, Some(AsmKind::LateOut)),
    (INOUT_KW, Some(AsmKind::InOut)),
    (INLATEOUT_KW, Some(AsmKind::InLateOut)),
    (SYM_KW, Some(AsmKind::Sym)),
    (CONST_KW, Some(AsmKind::Const)),
    (LABEL_KW, Some(AsmKind::Label)),
]);

/// The lexer applies Rust's XID_Start and XID_Continue rules, including for raw names.
fn is_ident(s: &str) -> bool {
    let s = s.strip_prefix("r#").unwrap_or(s);
    let mut tokens = blaze_lex::tokenize(s, blaze_lex::FrontmatterAllowed::No, blaze_lex::Cpu::BASELINE);
    s != "_"
        && matches!(tokens.next(), Some(t) if t.kind == blaze_lex::TokenKind::Ident && usize::try_from(t.len) == Ok(s.len()))
}

/// The operand a placeholder's inside (`0`, `name:w`, ``) names, and its modifier.
fn placeholder(
    inner: &str,
    at: Range,
    named: &Map<u64, u32>,
    npos: u32,
    next: &mut u32,
) -> Result<(u32, Option<char>), Refusal> {
    // alloc's fmt docs: "format := '{' [ argument ] [ ':' format_spec ] [ ws ] * '}'".
    let inner = inner.trim_end_matches(|c: char| c.is_ascii_whitespace());
    let (arg, spec) = match inner.split_once(':') {
        Some((arg, spec)) => (arg, Some(spec)),
        None => (inner, None),
    };
    let positional = |k: u32| if k < npos { Ok(k) } else { Err(Refusal::Rule(AsmRule::NoSuchPositional, at)) };
    let index = if arg.is_empty() {
        let k = *next;
        *next = next.saturating_add(1);
        positional(k)?
    } else if arg.bytes().all(|d| d.is_ascii_digit()) {
        // A nonempty decimal can fail to parse only by exceeding every positional index.
        let Ok(k) = arg.parse::<u32>() else { return Err(Refusal::Rule(AsmRule::NoSuchPositional, at)) };
        positional(k)?
    } else if is_ident(arg) {
        let hash = Name::of(arg.strip_prefix("r#").unwrap_or(arg)).0;
        match named.get(&hash) {
            Some(&i) => i,
            None => return Err(Refusal::Rule(AsmRule::NoSuchName, at)),
        }
    } else {
        return Err(Refusal::Rule(AsmRule::BadPlaceholder, at));
    };
    let modifier = match spec {
        None => None,
        Some(spec) => {
            let mut cs = spec.chars();
            match (cs.next(), cs.next()) {
                (None, _) => None,
                (Some(c), None) => Some(c),
                (Some(_), Some(_)) => return Err(Refusal::Rule(AsmRule::ModifierNotOneChar, at)),
            }
        }
    };
    Ok((index, modifier))
}

fn push_text(pieces: &mut Vec<(Node, Range)>, from: u32, to: u32, cooked: bool) using alloc: Alloc<'_> {
    if to > from {
        let r = Range::new(from, to);
        pieces.push((AsmPiece::Text { text: BodyRange::building(r), cooked }.encode(), r));
    }
}

/// The pieces of one template's contents `s` (at `at` in the machine's text), each
/// placeholder's operand marked in `used`. `raw`: the `raw` option ("asm.options.supported-
/// options-raw": "the template string to be parsed as a raw assembly string, with no special
/// handling for { and }"). One pass, no recursion.
#[expect(clippy::too_many_arguments, reason = "one template's pass: its text, the operands' table, and the outputs")]
fn template_pieces(
    s: &str,
    at: u32,
    cooked: bool,
    raw: bool,
    named: &Map<u64, u32>,
    npos: u32,
    next: &mut u32,
    used: &mut [bool],
    pieces: &mut Vec<(Node, Range)>,
) -> Result<(), Refusal> using alloc: Alloc<'_> {
    let malformed = Refusal::Rule(AsmRule::Malformed, Range::new(at, at));
    let offset = |i: usize| {
        let Ok(delta) = u32::try_from(i) else { return Err(malformed) };
        at.checked_add(delta).ok_or(malformed)
    };
    let limit = offset(s.len())?;
    if raw {
        push_text(pieces, at, limit, cooked);
        return Ok(());
    }
    // Parse the literal's value, but emit ranges into the original spelling. Text
    // pieces are cooked by typeck, so cuts must fall at whole escape boundaries.
    let decoded = if cooked && s.as_bytes().contains(&b'\\') {
        let value = super::fmt::template_value(s, false, alloc);
        if let Some(bad) = &value.bad {
            let range = Range::new(offset(bad.start)?, offset(bad.end)?);
            return Err(Refusal::Form(Why::AsmTemplateEscape, range));
        }
        Some(value)
    } else {
        None
    };
    let s = decoded.as_ref().map_or(s, |value| value.text());
    let absolute = |delta: u32| at.checked_add(delta).filter(|&p| p <= limit).ok_or(malformed);
    let abs = |i: usize| match &decoded {
        Some(value) => absolute(value.source_offset(i)),
        None => offset(i),
    };
    // A continuation between characters belongs to neither adjacent span.
    let end = |i: usize| match &decoded {
        Some(value) => absolute(value.source_end(i)),
        None => offset(i),
    };
    let mut bytes = s.bytes().enumerate().peekable();
    let mut from = 0usize;
    while let Some((i, byte)) = bytes.next() {
        // Every enumerated byte is strictly below the string length.
        let after = i + 1;
        match byte {
            b'{' | b'}' if bytes.peek().is_some_and(|&(_, b)| b == byte) => {
                push_text(pieces, abs(from)?, end(after)?, cooked);
                let (second, _) = bytes.next().ok_or(malformed)?;
                from = second + 1;
            }
            b'{' => {
                push_text(pieces, abs(from)?, end(i)?, cooked);
                let Some((j, b'}')) = bytes.find(|&(_, b)| matches!(b, b'}' | b'{')) else {
                    return Err(Refusal::Rule(AsmRule::UnclosedPlaceholder, Range::new(abs(i)?, end(s.len())?)));
                };
                let place = Range::new(abs(i)?, end(j + 1)?);
                let inner = s.get(after..j).ok_or(malformed)?;
                let (index, modifier) = placeholder(inner, place, named, npos, next)?;
                let slot = crate::wide(index);
                *used.get_mut(slot).ok_or(malformed)? = true;
                let piece = AsmPiece::Operand { index, modifier, at: BodyRange::building(place) };
                pieces.push((piece.encode(), place));
                from = j + 1;
            }
            b'}' => return Err(Refusal::Rule(AsmRule::UnmatchedClose, Range::new(abs(i)?, end(after)?))),
            _ => {}
        }
    }
    push_text(pieces, abs(from)?, end(s.len())?, cooked);
    Ok(())
}

/// A direct child selected by the machine's assembly dispatch.
pub(crate) enum AsmPart {
    Operand,
    ClobberAbi,
    Options,
}

impl Machine<'_, '_, '_, '_> {
    /// Packs a closed `ASM_OPERAND_NAMED`, `ASM_CLOBBER_ABI` or `ASM_OPTIONS` into one value
    /// (an unplaced row of `ROW_ASM_OPERAND`, `ROW_ASM_CLOBBER` per ABI, or `ROW_ASM_OPTIONS`)
    /// for its `ASM_EXPR`. A part refused here writes its diagnostic and leaves a value marked
    /// [`BROKEN`], so the `asm!` gives no form and says nothing twice.
    pub(crate) fn asm_part(&mut self, f: &Frame, r: Range, part: AsmPart) {
        with alloc = self.scratch_allocator() { self.asm_part_in(f, r, part) }
    }

    fn asm_part_in(&mut self, f: &Frame, r: Range, part: AsmPart) using alloc: Alloc<'_> {
        let base = usize::try_from(f.base).unwrap_or(usize::MAX);
        let Some(values) = self.vals.0.get(base..) else {
            self.close_asm_part(Node::of(ROW_ASM_OPERAND), Some(AsmRule::Malformed), r);
            return;
        };
        match part {
            AsmPart::Options => {
                let mut bits = 0u16;
                let mut rule = None;
                for v in values {
                    if let V::Tok(k) = v.v {
                        match OPTION_BIT.get(usize::from(u16::from(k))).copied().flatten() {
                            Some(bit) if bits & bit == 0 => bits |= bit,
                            None if matches!(k, OPTIONS_KW | L_PAREN | R_PAREN | COMMA) => {}
                            Some(_) | None => rule = rule.or(Some(AsmRule::Malformed)),
                        }
                    } else if v.v == V::Row(ROW_ATTR) {
                        rule = rule.or(Some(AsmRule::AttributeNotCfg));
                    } else {
                        rule = rule.or(Some(AsmRule::Malformed));
                    }
                }
                self.vals.0.truncate(base);
                let mut node = Node::of(ROW_ASM_OPTIONS);
                node.flags = bits;
                self.close_asm_part(node, rule, r);
            }
            AsmPart::ClobberAbi => {
                let mut strings = crate::scratch::vector::<Range>(alloc);
                let mut rule = None;
                for v in values {
                    if v.v == V::Tok(STRING) {
                        strings.push(v.range);
                    } else if v.v == V::Row(ROW_ATTR) {
                        rule = rule.or(Some(AsmRule::AttributeNotCfg));
                    } else if !matches!(v.v, V::Tok(CLOBBER_ABI_KW | L_PAREN | R_PAREN | COMMA)) {
                        rule = rule.or(Some(AsmRule::Malformed));
                    }
                }
                self.vals.0.truncate(base);
                if rule.is_none() && strings.is_empty() {
                    rule = Some(AsmRule::ClobberAbiEmpty);
                }
                if rule.is_some() {
                    self.close_asm_part(Node::of(ROW_ASM_CLOBBER), rule, r);
                    return;
                }
                for &s in strings.iter() {
                    match self.string_name(s) {
                        Some(name) => {
                            let mut node = Node::of(ROW_ASM_CLOBBER);
                            node.a = name.0;
                            self.close_asm_part(node, None, s);
                        }
                        None => self.close_asm_part(Node::of(ROW_ASM_CLOBBER), Some(AsmRule::Malformed), s),
                    }
                }
            }
            AsmPart::Operand => self.asm_operand_part(f, r),
        }
    }

    /// `ASM_OPERAND_NAMED`: `[name =] kind (reg) expr [=> expr]`, `sym path`, `const expr` or
    /// `label { .. }`, its inner nodes read through.
    fn asm_operand_part(&mut self, f: &Frame, r: Range) {
        let base = usize::try_from(f.base).unwrap_or(usize::MAX);
        let mut name = None;
        let mut kind = None;
        let mut class = None;
        let mut explicit = None;
        let mut exprs: [Option<ExprId>; 2] = [None, None];
        let mut n_exprs = 0usize;
        let mut split = false;
        let mut path = None;
        let mut rule = None;
        let Some(values) = self.vals.0.get(base..) else {
            self.close_asm_part(Node::of(ROW_ASM_OPERAND), Some(AsmRule::Malformed), r);
            return;
        };
        for v in values {
            match v.v {
                V::Name if name.is_none() => name = Some(NameIdx(v.id)),
                V::Name => rule = rule.or(Some(AsmRule::Malformed)),
                V::Tok(k) => match OPERAND_KIND.get(usize::from(u16::from(k))).copied().flatten() {
                    Some(op) if kind.is_none() => kind = Some(op),
                    None if k == STRING && explicit.is_none() => explicit = Some(v.range),
                    None if k == FAT_ARROW && !split && n_exprs == 1 => split = true,
                    None if matches!(k, EQ | L_PAREN | R_PAREN) => {}
                    Some(_) | None => rule = rule.or(Some(AsmRule::Malformed)),
                },
                V::NameRef(_) if class.is_none() => class = Some(NameIdx(v.id)),
                V::Expr => {
                    match exprs.get_mut(n_exprs) {
                        Some(slot) => {
                            *slot = Some(ExprId(v.id));
                            n_exprs += 1;
                        }
                        None => rule = rule.or(Some(AsmRule::Malformed)),
                    }
                }
                V::Path if path.is_none() => path = Some((PathIdx(v.id), v.range)),
                V::Row(ROW_ATTR) => rule = rule.or(Some(AsmRule::AttributeNotCfg)),
                V::NameRef(_) | V::Path | V::Row(_) | V::Pat | V::Type | V::Stmt | V::Lifetime
                | V::Lit | V::Seg | V::List(_) | V::Skipped(_) | V::CfgFalse | V::Pred(_)
                | V::CfgStr | V::CfgBad | V::Ret | V::Abi | V::Vis | V::Else | V::Guard
                | V::StmtList | V::ForFields | V::RetPat | V::SpecRequires | V::SpecEnsures
                | V::SpecDecreases | V::SpecRecommends | V::EmptyUsing | V::EffectRow
                | V::RefinementPred => rule = rule.or(Some(AsmRule::Malformed)),
            }
        }
        self.vals.0.truncate(base);
        // Parser recovery can leave an arrow without an output expression.
        // Such an operand cannot use the input as its implicit output.
        if split != (n_exprs == 2) {
            rule = rule.or(Some(AsmRule::Malformed));
        }
        let reg = match (class, explicit) {
            (Some(c), None) => Some(AsmReg::Class(c)),
            (None, Some(s)) => match self.string_name(s) {
                Some(n) => Some(AsmReg::Explicit(n)),
                None => {
                    rule = rule.or(Some(AsmRule::Malformed));
                    None
                }
            },
            (None, None) => None,
            (Some(_), Some(_)) => {
                rule = rule.or(Some(AsmRule::Malformed));
                None
            }
        };
        let shape = match (kind, reg, exprs, path) {
            (Some(k @ (AsmKind::In | AsmKind::Out | AsmKind::LateOut)), Some(_), [Some(e), None], None) => {
                Some((k, e, None))
            }
            (Some(k @ (AsmKind::InOut | AsmKind::InLateOut)), Some(_), [Some(e), out], None) => Some((k, e, out)),
            (Some(k @ (AsmKind::Const | AsmKind::Label)), None, [Some(e), None], None) => Some((k, e, None)),
            (Some(AsmKind::Sym), None, [None, None], Some((p, pr))) => {
                // The Reference, "`sym <path>`": the path is resolved as a value's; a local
                // it names is the checker's refusal.
                let e = self.path_expr(p);
                Some((AsmKind::Sym, self.put_expr(e, pr), None))
            }
            (None, ..)
            | (Some(AsmKind::In | AsmKind::Out | AsmKind::LateOut | AsmKind::InOut
                | AsmKind::InLateOut | AsmKind::Const | AsmKind::Label | AsmKind::Sym), ..) => None,
        };
        match (shape, rule) {
            (Some((kind, expr, out_expr)), None) => {
                let node = AsmOperand { name, kind, reg, expr, out_expr }.encode();
                self.close_asm_part(node, None, r);
            }
            (None, None) => {
                self.close_asm_part(Node::of(ROW_ASM_OPERAND), Some(AsmRule::Malformed), r)
            }
            (None | Some(_), Some(reason)) => {
                self.close_asm_part(Node::of(ROW_ASM_OPERAND), Some(reason), r)
            }
        }
    }

    fn close_asm_part(&mut self, mut node: Node, rule: Option<AsmRule>, r: Range) {
        if let Some(rule) = rule {
            self.diag(DiagKind::Asm(rule), r);
            node.e = BROKEN;
        }
        with alloc = self.scratch_allocator() { self.vals.0.push(Val { v: V::Row(node.tag), id: NONE, node, range: r }) };
    }

    /// The name of a string token's contents (an explicit register, an ABI).
    fn string_name(&mut self, tok: Range) -> Option<NameIdx> {
        let (cs, ce, _) = crate::body::lit::str_contents(tok.get(self.text())?)?;
        let start = tok.start.checked_add(idx(cs))?;
        let end = tok.start.checked_add(idx(ce))?;
        Some(self.name(Range::new(start, end)))
    }

    /// `builtin # asm(..)`: its templates, then its parts as [`Machine::asm_part`] packed them.
    /// Reads and clears the frame's values; the caller places the expression returned.
    pub(crate) fn asm_expr(&mut self, f: &Frame, r: Range) -> Expr {
        with alloc = self.scratch_allocator() { self.asm_expr_in(f, r) }
    }

    fn asm_expr_in(&mut self, f: &Frame, r: Range) -> Expr using alloc: Alloc<'_> {
        let base = usize::try_from(f.base).unwrap_or(usize::MAX);
        let mut keyword = None;
        let mut templates = crate::scratch::vector::<(ExprId, Range)>(alloc);
        let mut operands = crate::scratch::vector::<(Node, Range)>(alloc);
        let mut clobbers = crate::scratch::vector::<u32>(alloc);
        let mut options = 0u16;
        let mut broken = false;
        let mut malformed = false;
        let Some(values) = self.vals.0.get(base..) else {
            self.diag(DiagKind::Asm(AsmRule::Malformed), r);
            return Expr::Missing;
        };
        for v in values {
            match v.v {
                V::Tok(k @ (ASM_KW | GLOBAL_ASM_KW | NAKED_ASM_KW)) => keyword = Some(k),
                V::Tok(BUILTIN_KW | POUND | L_PAREN | R_PAREN | COMMA) => {}
                V::Expr => templates.push((ExprId(v.id), v.range)),
                V::Row(ROW_ASM_OPERAND | ROW_ASM_OPTIONS | ROW_ASM_CLOBBER) if v.node.e == BROKEN => broken = true,
                V::Row(ROW_ASM_OPERAND) => operands.push((v.node, v.range)),
                V::Row(ROW_ASM_OPTIONS) if options & v.node.flags == 0 => options |= v.node.flags,
                V::Row(ROW_ASM_OPTIONS) => malformed = true,
                V::Row(ROW_ASM_CLOBBER) => clobbers.push(v.node.a),
                V::Tok(_) | V::Name | V::NameRef(_) | V::Path | V::Row(_) | V::Pat | V::Type
                | V::Stmt | V::Lifetime | V::Lit | V::Seg | V::List(_) | V::Skipped(_)
                | V::CfgFalse | V::Pred(_) | V::CfgStr | V::CfgBad | V::Ret | V::Abi | V::Vis
                | V::Else | V::Guard | V::StmtList | V::ForFields | V::RetPat | V::SpecRequires
                | V::SpecEnsures | V::SpecDecreases | V::SpecRecommends | V::EmptyUsing
                | V::EffectRow | V::RefinementPred => malformed = true,
            }
        }
        self.vals.0.truncate(base);
        // Only a template's text is read: no node holds its literal, so its slot becomes a
        // hole the checker and the writeback skip (as `fmt.rs` does for `format_args!`).
        let mut kinds = crate::scratch::vector::<TemplateKind>(alloc);
        for &(t, _) in templates.iter() {
            let index = usize::try_from(t.0).unwrap_or(usize::MAX);
            let Some(slot) = self.out.buffers.0.exprs.get_mut(index) else {
                self.diag(DiagKind::Asm(AsmRule::Malformed), r);
                return Expr::Missing;
            };
            let expr = Expr::decode(*slot);
            let kind = if let Ok(Expr::Lit(_)) = expr {
                TemplateKind::Lit
            } else if let Ok(Expr::MacroCall { .. }) = expr {
                TemplateKind::Macro
            } else {
                TemplateKind::Other
            };
            kinds.push(kind);
            *slot = Expr::Missing.encode();
        }
        let naked = match keyword {
            Some(ASM_KW) => false,
            Some(NAKED_ASM_KW) => true,
            Some(_) => {
                self.unhandled(f.kind, r, Why::Asm);
                return Expr::Missing;
            }
            None => {
                malformed = true;
                false
            }
        };
        // The target's architecture, a read of the record (main's ruling (A), P9b).
        let arch = self.asm_arch(r);
        if broken {
            return Expr::Missing;
        }
        if malformed {
            self.diag(DiagKind::Asm(AsmRule::Malformed), r);
            return Expr::Missing;
        }
        match self.asm_form(&templates, &kinds, &operands, options, &clobbers, arch, naked, r) {
            Ok(row) => Expr::Asm { row },
            Err(Refusal::Rule(rule, at)) => {
                self.diag(DiagKind::Asm(rule), at);
                Expr::Missing
            }
            Err(Refusal::Form(why, at)) => {
                self.unhandled(f.kind, at, why);
                Expr::Missing
            }
        }
    }

    /// The checks the Reference makes from the syntax, then the pieces and the row placed.
    fn asm_form(
        &mut self,
        templates: &[(ExprId, Range)],
        kinds: &[TemplateKind],
        operands: &[(Node, Range)],
        mut options: u16,
        clobbers: &[u32],
        arch: Option<crate::body::asm::AsmArch>,
        naked: bool,
        r: Range,
    ) -> Result<RowIdx, Refusal> using alloc: Alloc<'_> {
        if templates.is_empty() {
            return Err(Refusal::Rule(AsmRule::NoTemplate, r));
        }
        if naked {
            if !clobbers.is_empty() {
                return Err(Refusal::Rule(AsmRule::NakedClobberAbi, r));
            }
            if options & !(AsmForm::ATT_SYNTAX | AsmForm::RAW) != 0 {
                return Err(Refusal::Rule(AsmRule::NakedOption, r));
            }
            options |= AsmForm::NAKED | AsmForm::NORETURN;
        }
        let mut named = crate::scratch::guard(Map::<u64, u32>::new(), alloc);
        let mut used = crate::scratch::vector::<bool>(alloc);
        let mut npos = 0u32;
        let mut past_positional = false;
        let mut outputs = false;
        let mut kept_outputs = false;
        let mut labels = false;
        for (i, &(node, range)) in operands.iter().enumerate() {
            let malformed = Refusal::Rule(AsmRule::Malformed, range);
            let Ok(op) = AsmOperand::decode(node) else { return Err(malformed) };
            if naked && !matches!(op.kind, AsmKind::Sym | AsmKind::Const) {
                return Err(Refusal::Rule(AsmRule::NakedOperand, range));
            }
            let explicit = matches!(op.reg, Some(AsmReg::Explicit(_)));
            match op.name {
                Some(n) => {
                    if explicit {
                        return Err(Refusal::Rule(AsmRule::NamedExplicitRegister, range));
                    }
                    let name = crate::wide(n.0);
                    let hash = *self.out.buffers.0.names.get(name).ok_or(malformed)?;
                    let Ok(index) = u32::try_from(i) else { return Err(malformed) };
                    if named.insert(hash, index).is_some() {
                        return Err(Refusal::Rule(AsmRule::DuplicateName, range));
                    }
                    past_positional = true;
                }
                None if explicit => past_positional = true,
                None => {
                    if past_positional {
                        return Err(Refusal::Rule(AsmRule::PositionalAfterNamed, range));
                    }
                    npos = npos.checked_add(1).ok_or(malformed)?;
                }
            }
            // An explicit register is used by its name in the text, never by a placeholder.
            used.push(explicit);
            if op.kind.is_output() {
                outputs = true;
                if !clobbers.is_empty() && !explicit {
                    return Err(Refusal::Rule(AsmRule::ClassOutputWithClobberAbi, range));
                }
                let place = match op.kind {
                    AsmKind::InOut | AsmKind::InLateOut => op.out_expr.unwrap_or(op.expr),
                    AsmKind::In | AsmKind::Out | AsmKind::LateOut | AsmKind::Const
                    | AsmKind::Label | AsmKind::Sym => op.expr,
                };
                let index = crate::wide(place.0);
                let node = *self.out.buffers.0.exprs.get(index).ok_or(malformed)?;
                let Ok(expr) = Expr::decode(node) else { return Err(malformed) };
                if !matches!(expr, Expr::Underscore) {
                    kept_outputs = true;
                }
            }
            if op.kind == AsmKind::Label {
                labels = true;
            }
        }
        let has = |bit: u16| options & bit != 0;
        if has(AsmForm::NOMEM) && has(AsmForm::READONLY) {
            return Err(Refusal::Rule(AsmRule::NomemAndReadonly, r));
        }
        if has(AsmForm::PURE) && !has(AsmForm::NOMEM) && !has(AsmForm::READONLY) {
            return Err(Refusal::Rule(AsmRule::PureNeedsNomemOrReadonly, r));
        }
        if has(AsmForm::PURE) && !kept_outputs {
            return Err(Refusal::Rule(AsmRule::PureWithoutOutputs, r));
        }
        if has(AsmForm::NORETURN) && outputs && !labels {
            return Err(Refusal::Rule(AsmRule::NoreturnWithOutputs, r));
        }
        // The templates, in order, one `Line` between two; `{}` counts on across them
        // ("treated as if all the strings were concatenated").
        let pe = crate::body::parser_edition(self.edition);
        let text = self.text();
        let mut pieces = crate::scratch::vector::<(Node, Range)>(alloc);
        let mut next = 0u32;
        for (k, (&(_, tr), &kind)) in templates.iter().zip(kinds.iter()).enumerate() {
            match kind {
                TemplateKind::Lit => {}
                TemplateKind::Macro => return Err(Refusal::Form(Why::NonStringTemplate, tr)),
                TemplateKind::Other => return Err(Refusal::Rule(AsmRule::TemplateNotString, tr)),
            }
            // The literal is the expression's last token (a `cfg` attribute may stand first).
            let malformed = Refusal::Rule(AsmRule::Malformed, tr);
            let lexed = LexedStr::new(pe, tr.get(text).ok_or(malformed)?);
            let last = (0..lexed.len()).rev().find(|&i| !lexed.kind(i).is_trivia() && lexed.kind(i) != EOF);
            let Some(last) = last.filter(|&i| lexed.kind(i) == STRING) else {
                return Err(Refusal::Rule(AsmRule::TemplateNotString, tr));
            };
            let tok = lexed.text(last);
            let Some((cs, ce, is_raw)) = crate::body::lit::str_contents(tok) else {
                return Err(Refusal::Rule(AsmRule::TemplateNotString, tr));
            };
            let offset = lexed.text_start(last).checked_add(cs).ok_or(malformed)?;
            let Ok(offset) = u32::try_from(offset) else { return Err(malformed) };
            let at = tr.start.checked_add(offset).ok_or(malformed)?;
            let contents = tok.get(cs..ce).ok_or(malformed)?;
            if k > 0 {
                pieces.push((AsmPiece::Line.encode(), Range::new(at, at)));
            }
            let cooked = !is_raw;
            let raw = has(AsmForm::RAW);
            template_pieces(contents, at, cooked, raw, &named, npos, &mut next, &mut used, &mut pieces)?;
        }
        if let Some(i) = used.iter().position(|u| !*u) {
            let (_, range) = operands.get(i).ok_or(Refusal::Rule(AsmRule::Malformed, r))?;
            return Err(Refusal::Rule(AsmRule::UnusedOperand, *range));
        }
        let pieces = self.put_rows_of(&pieces);
        let operands = self.put_rows_of(operands);
        let clobber_abis = self.put_ids_of(clobbers);
        Ok(self.put_row(AsmForm { pieces, operands, options, clobber_abis, arch }.encode(), r))
    }
}

#[cfg(test)]
mod tests {
    use super::{AsmPiece, AsmRule, DiagKind, Expr, ExprId, Map, template_pieces};
    use crate::body::{Cfg, CfgAnswer, Edition, NoModule, lower_body};

    struct Target;

    impl Cfg for Target {
        fn atom(&mut self, _: &str, value: Option<&str>) -> CfgAnswer {
            if value == Some("x86_64") { CfgAnswer::Yes } else { CfgAnswer::No }
        }
    }

    #[test]
    fn template_escapes_preserve_source_ranges_and_named_indices() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let src = r#"fn f() {
            builtin # asm("/* \x7b0\x7d \u{7b}a·b:\x78} {c} {a·b} */", const 1, c = const 2, a·b = const 3);
        }"#;
        let body = lower_body(src, Edition::E2024, &mut Target, &mut NoModule, alloc)
            .map_err(|_| "failed to lower asm body")?;
        let v = body.view();
        assert!(v.diags.is_empty() && v.unhandled.is_empty());
        let mut expected = [
            (0, None, r"\x7b0\x7d"),
            (2, Some('x'), r"\u{7b}a·b:\x78}"),
            (1, None, "{c}"),
            (2, None, "{a·b}"),
        ].into_iter();
        let count = u32::try_from(v.exprs.len()).map_err(|_| "too many expressions")?;
        for id in (0..count).map(ExprId) {
            if let Expr::Asm { row } = v.expr(id).map_err(|_| "invalid expression")? {
                let node = v.row(row).map_err(|_| "invalid asm row")?;
                let form = v.asm_form(node).map_err(|_| "invalid asm form")?;
                for &piece in v.rows(form.pieces).map_err(|_| "invalid asm pieces")? {
                    let piece = v.asm_piece(piece).map_err(|_| "invalid asm piece")?;
                    if let AsmPiece::Operand { index, modifier, at } = piece {
                        let spelling = v.text_at(at).map_err(|_| "invalid placeholder range")?;
                        assert_eq!(expected.next(), Some((index, modifier, spelling)));
                    }
                }
            }
        }
        assert_eq!(expected.next(), None);
        Ok(())
    }

    #[test]
    fn continuations_after_placeholders_and_between_doubled_braces_stay_out_of_spans() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let named = crate::scratch::guard(Map::<u64, u32>::new(), alloc);
            let mut pieces = crate::scratch::vector(alloc);
            let s = "{0}\\\n  \\x7b\\\n  {\\u{7d}\\\n  }";
            template_pieces(s, 0, true, false, &named, 1, &mut 0, &mut [false], &mut pieces)
                .map_err(|_| "failed to parse template with continuations")?;
            assert_eq!(pieces.len(), 3);
            assert_eq!(pieces[0].1.of(s), "{0}");
            assert_eq!(pieces[1].1.of(s), r"\x7b");
            assert_eq!(pieces[2].1.of(s), r"\u{7d}");
        }
        Ok(())
    }

    #[test]
    fn doubled_escaped_braces_and_raw_options_keep_cooked_text() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let named = crate::scratch::guard(Map::<u64, u32>::new(), alloc);
            let mut pieces = crate::scratch::vector(alloc);
            let s = r"\x7b{\u{7d}}";
            template_pieces(s, 0, true, false, &named, 0, &mut 0, &mut [], &mut pieces)
                .map_err(|_| "failed to parse doubled braces")?;
            assert_eq!(pieces.len(), 2);
            assert_eq!(pieces[0].1.of(s), r"\x7b");
            assert_eq!(pieces[1].1.of(s), r"\u{7d}");
            pieces.clear();
            template_pieces(s, 0, true, true, &named, 0, &mut 0, &mut [], &mut pieces)
                .map_err(|_| "failed to parse raw template")?;
            assert_eq!(pieces.len(), 1);
            assert_eq!(pieces[0].1.of(s), s);
        }
        Ok(())
    }

    #[test]
    fn duplicate_options_and_operand_names_are_refused() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        for (src, rule) in [
            (r#"fn f() { builtin # asm("", options(nomem, nomem)); }"#, AsmRule::Malformed),
            (r#"fn f() { builtin # asm("", options(nomem), options(nostack, nomem)); }"#, AsmRule::Malformed),
            (r#"fn f() { builtin # asm("{a}", a = const 1, a = const 2); }"#, AsmRule::DuplicateName),
        ] {
            let body = lower_body(src, Edition::E2024, &mut Target, &mut NoModule, alloc)
                .map_err(|_| "failed to lower invalid asm body")?;
            let mut found = false;
            for diag in body.view().diags() {
                found |= diag.map_err(|_| "invalid asm diagnostic")?.kind == DiagKind::Asm(rule);
            }
            assert!(found, "{src}");
        }
        Ok(())
    }
}
