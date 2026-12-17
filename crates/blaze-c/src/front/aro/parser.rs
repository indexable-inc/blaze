//! Depth-bounded C parser over preprocessed tokens. Allocation is explicit, and
//! a failed parse restores the AST to its previous contents.

#![blaze::sans_io]

use core::fmt;

use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, DropWith, LinearGuard, Refused};

use super::ast::{
    Ast, AstError, BinaryOp, BuiltinTyKind, DeclFlags, MOST_DEPTH, NodeId, NodeKind, NodeRange,
    UnaryOp,
};
use super::lex::{Keyword as K, Lang, TokenKind as T};
use super::pp::{PpError, PpToken, Preprocessor, Sym};
use super::source::Span;
use crate::{CDialect, CSafetyMode, FrontState, NONE, at};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ParseError {
    PreprocessorIncomplete { state: FrontState },
    Syntax { span: Span, expected: &'static str, found: T },
    Ast(AstError),
}

impl From<AstError> for ParseError {
    fn from(error: AstError) -> Self {
        Self::Ast(error)
    }
}

impl<T: Copy> From<Refused<T>> for ParseError {
    fn from(error: Refused<T>) -> Self {
        Self::Ast(AstError::Alloc(error.why))
    }
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::PreprocessorIncomplete { state } => write!(f, "preprocessor is {state:?}"),
            Self::Syntax { span, expected, found } => {
                write!(f, "C source {span:?}: expected {expected}, found {found:?}")
            }
            Self::Ast(error) => fmt::Display::fmt(error, f),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum FrontParseError {
    Pp(PpError),
    Parse(ParseError),
}

impl fmt::Display for FrontParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Pp(error) => fmt::Display::fmt(error, f),
            Self::Parse(error) => fmt::Display::fmt(error, f),
        }
    }
}

/// Parses the completed preprocessor output, returning its translation unit and
/// appending its declarations to [`Ast::roots`].
pub fn parse_tokens(
    pp: &Preprocessor,
    ast: &mut Ast,
) -> Result<NodeId, ParseError> using alloc: Alloc<'_> {
    if pp.state() != FrontState::Done {
        return Err(ParseError::PreprocessorIncomplete { state: pp.state() });
    }
    let checkpoint = ast.checkpoint()?;
    let mut bindings = LinearGuard::new(
        CompactVec::new(),
        |v: CompactVec<Binding>| v.drop_with(alloc),
    );
    let mut visible = LinearGuard::new(
        CompactVec::new(),
        |v: CompactVec<Option<bool>>| v.drop_with(alloc),
    );
    let mut pack_markers = LinearGuard::new(
        CompactVec::new(),
        |v: CompactVec<NodeId>| v.drop_with(alloc),
    );
    let mut parser = Parser {
        pp, ast, bindings: &mut bindings, visible: &mut visible, pack_markers: &mut pack_markers, pos: 0,
    };
    let result = parser.translation_unit();
    if result.is_err() {
        ast.rollback(checkpoint);
    }
    result
}

#[derive(Clone, Copy)]
struct Binding {
    name: Sym,
    previous: Option<bool>,
}

struct Parser<'a> {
    pp: &'a Preprocessor,
    ast: &'a mut Ast,
    // Dense symbol lookup with an undo log for nested scopes. None leaves
    // implicit standard typedefs visible, Some(false) shadows them.
    visible: &'a mut CompactVec<Option<bool>>,
    bindings: &'a mut CompactVec<Binding>,
    pack_markers: &'a mut CompactVec<NodeId>,
    // Each grammar loop consumes a token or exits. The preprocessor caps
    // the output slice, and no production rewinds this cursor.
    pos: usize,
}

const QUALIFIERS: u16 = DeclFlags::CONST | DeclFlags::VOLATILE | DeclFlags::RESTRICT;
const COMMA: u8 = 1;
const ASSIGNMENT: u8 = 2;
pub(super) const CONDITIONAL: u8 = 3;

pub(super) fn infix(kind: T) -> Option<(BinaryOp, u8)> {
    use BinaryOp as B;
    Some(match kind {
        T::Comma => (B::Comma, COMMA),
        T::Eq => (B::Assign, ASSIGNMENT),
        T::StarEq => (B::MulAssign, ASSIGNMENT),
        T::SlashEq => (B::DivAssign, ASSIGNMENT),
        T::PercentEq => (B::RemAssign, ASSIGNMENT),
        T::PlusEq => (B::AddAssign, ASSIGNMENT),
        T::MinusEq => (B::SubAssign, ASSIGNMENT),
        T::LtLtEq => (B::ShlAssign, ASSIGNMENT),
        T::GtGtEq => (B::ShrAssign, ASSIGNMENT),
        T::AmpEq => (B::AndAssign, ASSIGNMENT),
        T::CaretEq => (B::XorAssign, ASSIGNMENT),
        T::PipeEq => (B::OrAssign, ASSIGNMENT),
        T::PipePipe => (B::LogOr, 4),
        T::AmpAmp => (B::LogAnd, 5),
        T::Pipe => (B::BitOr, 6),
        T::Caret => (B::BitXor, 7),
        T::Amp => (B::BitAnd, 8),
        T::EqEq => (B::Eq, 9),
        T::BangEq => (B::Ne, 9),
        T::Lt => (B::Lt, 10),
        T::LtEq => (B::Le, 10),
        T::Gt => (B::Gt, 10),
        T::GtEq => (B::Ge, 10),
        T::LtLt => (B::Shl, 11),
        T::GtGt => (B::Shr, 11),
        T::Plus => (B::Add, 12),
        T::Minus => (B::Sub, 12),
        T::Star => (B::Mul, 13),
        T::Slash => (B::Div, 13),
        T::Percent => (B::Rem, 13),
        T::Eof | T::Newline | T::Ident | T::Number | T::StrLit | T::U8StrLit
        | T::U16StrLit | T::U32StrLit | T::WideStrLit | T::CharLit | T::U8CharLit
        | T::U16CharLit | T::U32CharLit | T::WideCharLit | T::HeaderNameAngle
        | T::HeaderNameQuote | T::LParen | T::RParen | T::LBracket | T::RBracket
        | T::LBrace | T::RBrace | T::Dot | T::Ellipsis | T::Arrow | T::Semi
        | T::Colon | T::Question | T::Tilde | T::Bang | T::PlusPlus | T::MinusMinus
        | T::Hash | T::HashHash | T::ColonColon | T::ArrowStar | T::DotStar
        | T::Spaceship | T::Invalid => return None,
    })
}

#[derive(Clone, Copy)]
struct Specifiers {
    ty: NodeId,
    builtin: Option<BuiltinTyKind>,
    record: NodeId,
    span: Span,
    flags: u16,
    is_typedef: bool,
    safety: Option<CSafetyMode>,
}

#[derive(Clone, Copy)]
enum Derived {
    Pointer { quals: u8, span: Span },
    Array { len: NodeId, span: Span },
    Function { params: NodeRange, variadic: bool, span: Span },
}

#[derive(Clone, Copy)]
enum DeclaratorMode {
    Named,
    Parameter,
    Abstract,
}

// A parenthesized expression keeps several production frames live at
// once. Keep this stack budget separate from the iterative AST walk.
pub(super) const MAX_PARSE_DEPTH: usize = 64;

fn check_depth(depth: usize) -> Result<(), ParseError> {
    if depth > MAX_PARSE_DEPTH {
        return Err(AstError::DepthExceeded { max_depth: MAX_PARSE_DEPTH }.into());
    }
    Ok(())
}

fn check_chain(len: usize) -> Result<(), ParseError> {
    if len > MOST_DEPTH {
        return Err(AstError::DepthExceeded { max_depth: MOST_DEPTH }.into());
    }
    Ok(())
}

fn qualifier(word: K) -> Option<u16> {
    match word {
        K::Const => Some(DeclFlags::CONST),
        K::Volatile => Some(DeclFlags::VOLATILE),
        K::Restrict => Some(DeclFlags::RESTRICT),
        K::Auto | K::Break | K::Case | K::Char | K::Continue | K::Default | K::Do | K::Double
        | K::Else | K::Enum | K::Extern | K::Float | K::For | K::Goto | K::If | K::Inline
        | K::Int | K::Long | K::Register | K::Return | K::Short | K::Signed | K::Sizeof
        | K::Static | K::Struct | K::Switch | K::Typedef | K::Union | K::Unsigned | K::Void
        | K::While | K::Alignas | K::Alignof | K::Atomic | K::Bool | K::Complex | K::Generic
        | K::Imaginary | K::Noreturn | K::StaticAssert | K::ThreadLocal | K::BitInt
        | K::Constexpr | K::False | K::Nullptr | K::True | K::Typeof | K::TypeofUnqual
        | K::Extension | K::Attribute | K::Asm | K::AutoType | K::Int128 | K::Float16
        | K::Float128 | K::Nonnull | K::Nullable | K::NullUnspecified | K::Class | K::Namespace
        | K::Template | K::Typename | K::Public | K::Private | K::Protected | K::Virtual
        | K::Override | K::Final | K::Using | K::Noexcept | K::Operator | K::Friend
        | K::Explicit | K::Mutable | K::New | K::Delete | K::This | K::Throw | K::Try | K::Catch
        | K::Decltype | K::ConstCast | K::DynamicCast | K::ReinterpretCast | K::StaticCast
        | K::WcharT | K::Char8T | K::Char16T | K::Char32T => None,
    }
}

#[derive(Default)]
struct BuiltinSpec {
    base: Option<K>,
    sign: Option<K>,
    short: bool,
    longs: u8,
}

impl BuiltinSpec {
    fn recognizes(word: K) -> bool {
        matches!(word, K::Void | K::Bool | K::Char | K::Int | K::Float | K::Double
            | K::Signed | K::Unsigned | K::Short | K::Long | K::Int128 | K::Float16 | K::Float128)
    }

    fn is_empty(&self) -> bool {
        self.base.is_none() && self.sign.is_none() && !self.short && self.longs == 0
    }

    fn add(&mut self, word: K) -> bool {
        match word {
            K::Signed | K::Unsigned if self.sign.is_none() => self.sign = Some(word),
            K::Short if !self.short && self.longs == 0 => self.short = true,
            K::Long if !self.short && self.longs < 2 => self.longs += 1,
            K::Void | K::Bool | K::Char | K::Int | K::Float | K::Double
            | K::Int128 | K::Float16 | K::Float128 if self.base.is_none() => self.base = Some(word),
            K::Auto | K::Break | K::Case | K::Char | K::Const | K::Continue | K::Default | K::Do
            | K::Double | K::Else | K::Enum | K::Extern | K::Float | K::For | K::Goto | K::If
            | K::Inline | K::Int | K::Long | K::Register | K::Restrict | K::Return | K::Short
            | K::Signed | K::Sizeof | K::Static | K::Struct | K::Switch | K::Typedef | K::Union
            | K::Unsigned | K::Void | K::Volatile | K::While | K::Alignas | K::Alignof
            | K::Atomic | K::Bool | K::Complex | K::Generic | K::Imaginary | K::Noreturn
            | K::StaticAssert | K::ThreadLocal | K::BitInt | K::Constexpr | K::False
            | K::Nullptr | K::True | K::Typeof | K::TypeofUnqual | K::Extension | K::Attribute
            | K::Asm | K::AutoType | K::Int128 | K::Float16 | K::Float128 | K::Nonnull
            | K::Nullable | K::NullUnspecified | K::Class | K::Namespace | K::Template
            | K::Typename | K::Public | K::Private | K::Protected | K::Virtual | K::Override
            | K::Final | K::Using | K::Noexcept | K::Operator | K::Friend | K::Explicit
            | K::Mutable | K::New | K::Delete | K::This | K::Throw | K::Try | K::Catch
            | K::Decltype | K::ConstCast | K::DynamicCast | K::ReinterpretCast | K::StaticCast
            | K::WcharT | K::Char8T | K::Char16T | K::Char32T => return false,
        }
        true
    }

    fn kind(&self) -> Option<BuiltinTyKind> {
        use BuiltinTyKind as B;
        let unsigned = self.sign == Some(K::Unsigned);
        Some(match (self.base.unwrap_or(K::Int), self.short, self.longs) {
            (K::Int, true, 0) => if unsigned { B::UShort } else { B::Short },
            (K::Int, false, 0) => if unsigned { B::UInt } else { B::Int },
            (K::Int, false, 1) => if unsigned { B::ULong } else { B::Long },
            (K::Int, false, 2) => if unsigned { B::ULongLong } else { B::LongLong },
            (K::Char, false, 0) => match self.sign {
                Some(K::Unsigned) => B::UChar,
                Some(K::Signed) => B::SChar,
                None | Some(
                    K::Auto | K::Break | K::Case | K::Char | K::Const | K::Continue | K::Default
                    | K::Do | K::Double | K::Else | K::Enum | K::Extern | K::Float | K::For
                    | K::Goto | K::If | K::Inline | K::Int | K::Long | K::Register | K::Restrict
                    | K::Return | K::Short | K::Sizeof | K::Static | K::Struct | K::Switch
                    | K::Typedef | K::Union | K::Void | K::Volatile | K::While | K::Alignas
                    | K::Alignof | K::Atomic | K::Bool | K::Complex | K::Generic | K::Imaginary
                    | K::Noreturn | K::StaticAssert | K::ThreadLocal | K::BitInt | K::Constexpr
                    | K::False | K::Nullptr | K::True | K::Typeof | K::TypeofUnqual
                    | K::Extension | K::Attribute | K::Asm | K::AutoType | K::Int128
                    | K::Float16 | K::Float128 | K::Nonnull | K::Nullable | K::NullUnspecified
                    | K::Class | K::Namespace | K::Template | K::Typename | K::Public
                    | K::Private | K::Protected | K::Virtual | K::Override | K::Final | K::Using
                    | K::Noexcept | K::Operator | K::Friend | K::Explicit | K::Mutable | K::New
                    | K::Delete | K::This | K::Throw | K::Try | K::Catch | K::Decltype
                    | K::ConstCast | K::DynamicCast | K::ReinterpretCast | K::StaticCast
                    | K::WcharT | K::Char8T | K::Char16T | K::Char32T
                ) => B::Char,
            },
            (K::Int128, false, 0) => if unsigned { B::UInt128 } else { B::Int128 },
            (base, false, longs) if self.sign.is_none() => match (base, longs) {
                (K::Void, 0) => B::Void,
                (K::Bool, 0) => B::Bool,
                (K::Float, 0) => B::Float,
                (K::Double, 0) => B::Double,
                (K::Double, 1) => B::LongDouble,
                (K::Float16, 0) => B::Float16,
                (K::Float128, 0) => B::Float128,
                (
                    K::Auto | K::Break | K::Case | K::Char | K::Const | K::Continue | K::Default
                    | K::Do | K::Double | K::Else | K::Enum | K::Extern | K::Float | K::For
                    | K::Goto | K::If | K::Inline | K::Int | K::Long | K::Register | K::Restrict
                    | K::Return | K::Short | K::Signed | K::Sizeof | K::Static | K::Struct
                    | K::Switch | K::Typedef | K::Union | K::Unsigned | K::Void | K::Volatile
                    | K::While | K::Alignas | K::Alignof | K::Atomic | K::Bool | K::Complex
                    | K::Generic | K::Imaginary | K::Noreturn | K::StaticAssert | K::ThreadLocal
                    | K::BitInt | K::Constexpr | K::False | K::Nullptr | K::True | K::Typeof
                    | K::TypeofUnqual | K::Extension | K::Attribute | K::Asm | K::AutoType
                    | K::Int128 | K::Float16 | K::Float128 | K::Nonnull | K::Nullable
                    | K::NullUnspecified | K::Class | K::Namespace | K::Template | K::Typename
                    | K::Public | K::Private | K::Protected | K::Virtual | K::Override
                    | K::Final | K::Using | K::Noexcept | K::Operator | K::Friend | K::Explicit
                    | K::Mutable | K::New | K::Delete | K::This | K::Throw | K::Try | K::Catch
                    | K::Decltype | K::ConstCast | K::DynamicCast | K::ReinterpretCast
                    | K::StaticCast | K::WcharT | K::Char8T | K::Char16T | K::Char32T,
                    _,
                ) => return None,
            },
            (
                K::Auto | K::Break | K::Case | K::Char | K::Const | K::Continue | K::Default
                | K::Do | K::Double | K::Else | K::Enum | K::Extern | K::Float | K::For
                | K::Goto | K::If | K::Inline | K::Int | K::Long | K::Register | K::Restrict
                | K::Return | K::Short | K::Signed | K::Sizeof | K::Static | K::Struct
                | K::Switch | K::Typedef | K::Union | K::Unsigned | K::Void | K::Volatile
                | K::While | K::Alignas | K::Alignof | K::Atomic | K::Bool | K::Complex
                | K::Generic | K::Imaginary | K::Noreturn | K::StaticAssert | K::ThreadLocal
                | K::BitInt | K::Constexpr | K::False | K::Nullptr | K::True | K::Typeof
                | K::TypeofUnqual | K::Extension | K::Attribute | K::Asm | K::AutoType
                | K::Int128 | K::Float16 | K::Float128 | K::Nonnull | K::Nullable
                | K::NullUnspecified | K::Class | K::Namespace | K::Template | K::Typename
                | K::Public | K::Private | K::Protected | K::Virtual | K::Override | K::Final
                | K::Using | K::Noexcept | K::Operator | K::Friend | K::Explicit | K::Mutable
                | K::New | K::Delete | K::This | K::Throw | K::Try | K::Catch | K::Decltype
                | K::ConstCast | K::DynamicCast | K::ReinterpretCast | K::StaticCast | K::WcharT
                | K::Char8T | K::Char16T | K::Char32T,
                _,
                _,
            ) => return None,
        })
    }
}

impl Parser<'_> {
    fn token(&self, offset: usize) -> Option<PpToken> {
        self.pp.tokens().get(self.pos.checked_add(offset)?).copied()
    }

    fn kind(&self, offset: usize) -> T {
        self.token(offset).map_or(T::Eof, |token| token.kind)
    }

    fn bytes(&self, token: PpToken) -> &[u8] {
        self.pp.interner().get_bytes(token.sym)
    }

    fn keyword(&self, offset: usize) -> Option<K> {
        self.pp.keyword(self.token(offset)?)
    }

    fn span(&self) -> Span {
        self.token(0).map_or_else(
            || self.pp.tokens().last().map_or(Span::SYNTHETIC, |token| {
                Span::new(token.span.header, token.span.end(), 0)
            }),
            |token| token.span,
        )
    }

    fn through_previous(&self, start: Span) -> Span {
        match self.pos.checked_sub(1).and_then(|i| self.pp.tokens().get(i)) {
            Some(token) => start.merge(token.span),
            None => start,
        }
    }

    fn expected(&self, expected: &'static str) -> ParseError {
        ParseError::Syntax { span: self.span(), expected, found: self.kind(0) }
    }

    fn eat(&mut self, kind: T) -> bool {
        if self.kind(0) != kind {
            return false;
        }
        self.pos += 1;
        true
    }

    fn eat_word(&mut self, word: K) -> bool {
        if self.keyword(0) != Some(word) {
            return false;
        }
        self.pos += 1;
        true
    }

    fn require_token(&mut self, kind: T) -> Result<(), ParseError> {
        if self.eat(kind) {
            Ok(())
        } else {
            Err(self.expected(kind.punct_str().unwrap_or("token")))
        }
    }

    fn is_name(&self) -> bool {
        self.kind(0) == T::Ident && self.keyword(0).is_none()
    }

    fn name(&mut self) -> Result<Sym, ParseError> {
        match self.token(0) {
            Some(token) if self.is_name() => {
                self.pos += 1;
                Ok(token.sym)
            }
            Some(_) | None => Err(self.expected("identifier")),
        }
    }

    fn named_type(&self, offset: usize) -> bool {
        let Some(token) = self.token(offset).filter(|token| token.kind == T::Ident) else {
            return false;
        };
        if let Some(&Some(is_typedef)) = self.visible.get(at(token.sym.0)) {
            return is_typedef;
        }
        matches!(self.bytes(token), b"int8_t" | b"uint8_t" | b"int16_t" | b"uint16_t"
            | b"int32_t" | b"uint32_t" | b"int64_t" | b"uint64_t" | b"size_t" | b"ssize_t"
            | b"ptrdiff_t" | b"intptr_t" | b"uintptr_t" | b"wchar_t" | b"intmax_t" | b"uintmax_t")
    }

    fn starts_type(&self, offset: usize) -> bool {
        self.keyword(offset).is_some_and(|word| BuiltinSpec::recognizes(word)
            || qualifier(word).is_some() || matches!(word, K::Struct | K::Union))
            || self.named_type(offset)
    }

    fn starts_declaration(&self) -> bool {
        self.starts_type(0) || matches!(self.keyword(0), Some(K::Typedef | K::Static
            | K::Extern | K::Inline | K::Register | K::Auto | K::Attribute))
    }

    fn bind(
        &mut self,
        name: Sym,
        is_typedef: bool,
    ) -> Result<(), ParseError> using alloc: Alloc<'_> {
        if !name.is_none() {
            let index = at(name.0);
            while self.visible.len() <= index {
                self.visible.try_push(None)?;
            }
            let Some(slot) = self.visible.as_mut_slice().get_mut(index) else {
                return Err(self.expected("valid binding slot"));
            };
            self.bindings.try_push(Binding { name, previous: *slot })?;
            *slot = Some(is_typedef);
        }
        Ok(())
    }

    fn leave_scope(&mut self, scope: usize) -> Result<(), ParseError> {
        while self.bindings.len() > scope {
            let binding = self.bindings.pop().ok_or_else(|| self.expected("scoped binding"))?;
            let Some(slot) = self.visible.as_mut_slice().get_mut(at(binding.name.0)) else {
                return Err(self.expected("valid binding slot"));
            };
            *slot = binding.previous;
        }
        Ok(())
    }

    fn translation_unit(&mut self) -> Result<NodeId, ParseError> using alloc: Alloc<'_> {
        let start = self.span();
        let mut declarations = LinearGuard::new(
            CompactVec::new(),
            |v: CompactVec<NodeId>| v.drop_with(alloc),
        );
        while self.kind(0) != T::Eof {
            if self.keyword(0) == Some(K::Asm) {
                let span = self.asm(false)?;
                let decl = self.ast.push_node(NodeKind::AsmDecl, 0, NONE, NONE, span)?;
                declarations.try_push(decl)?;
            } else {
                self.declaration(&mut declarations, 1)?;
            }
        }
        for &marker in self.pack_markers.iter() {
            declarations.try_push(marker)?;
        }
        let list = self.ast.push_list(declarations.as_slice())?;
        let span = self.through_previous(start);
        let root = self.ast.push_translation_unit(list, span)?;
        // Also bound trees grown by iterative productions, such as a long chain of additions.
        self.ast.max_depth(root)?;
        for &decl in declarations.iter() {
            self.ast.push_root(decl)?;
        }
        Ok(root)
    }

    fn safety_attribute(&mut self, safety: &mut Option<CSafetyMode>) -> Result<(), ParseError> {
        while self.eat_word(K::Attribute) {
            self.require_token(T::LParen)?;
            self.require_token(T::LParen)?;
            if !self.token(0).is_some_and(|token| {
                token.kind == T::Ident && self.bytes(token) == b"blaze_safety"
            }) {
                return Err(self.expected("blaze_safety attribute"));
            }
            self.pos += 1;
            self.require_token(T::LParen)?;
            let mode = self.token(0)
                .filter(|token| token.kind == T::StrLit)
                .and_then(|token| {
                    let text = self.pp.interner().get_str(token.sym)?;
                    CSafetyMode::parse(text.strip_prefix('"')?.strip_suffix('"')?)
                })
                .ok_or_else(|| self.expected("a safety mode string: \"checked\", \"raw\", or \"sfi\""))?;
            if safety.replace(mode).is_some() {
                return Err(self.expected("a single blaze_safety attribute"));
            }
            self.pos += 1;
            self.require_token(T::RParen)?;
            self.require_token(T::RParen)?;
            self.require_token(T::RParen)?;
        }
        Ok(())
    }

    fn specifiers(
        &mut self,
        depth: usize,
    ) -> Result<Specifiers, ParseError> using alloc: Alloc<'_> {
        check_depth(depth)?;
        let span = self.span();
        let mut ty = NodeId::NONE;
        let mut record = NodeId::NONE;
        let mut flags = 0;
        let mut safety = None;
        let mut is_typedef = false;
        let mut builtin = BuiltinSpec::default();
        loop {
            match self.keyword(0) {
                Some(K::Attribute) => self.safety_attribute(&mut safety)?,
                Some(K::Typedef) => {
                    is_typedef = true;
                    self.pos += 1;
                }
                Some(K::Static | K::Extern | K::Inline | K::Register | K::Auto) => {
                    flags |= match self.keyword(0) {
                        Some(K::Static) => DeclFlags::STATIC,
                        Some(K::Extern) => DeclFlags::EXTERN,
                        Some(K::Inline) => DeclFlags::INLINE,
                        None | Some(
                            K::Auto | K::Break | K::Case | K::Char | K::Const | K::Continue
                            | K::Default | K::Do | K::Double | K::Else | K::Enum | K::Float
                            | K::For | K::Goto | K::If | K::Int | K::Long | K::Register
                            | K::Restrict | K::Return | K::Short | K::Signed | K::Sizeof
                            | K::Struct | K::Switch | K::Typedef | K::Union | K::Unsigned
                            | K::Void | K::Volatile | K::While | K::Alignas | K::Alignof
                            | K::Atomic | K::Bool | K::Complex | K::Generic | K::Imaginary
                            | K::Noreturn | K::StaticAssert | K::ThreadLocal | K::BitInt
                            | K::Constexpr | K::False | K::Nullptr | K::True | K::Typeof
                            | K::TypeofUnqual | K::Extension | K::Attribute | K::Asm
                            | K::AutoType | K::Int128 | K::Float16 | K::Float128 | K::Nonnull
                            | K::Nullable | K::NullUnspecified | K::Class | K::Namespace
                            | K::Template | K::Typename | K::Public | K::Private | K::Protected
                            | K::Virtual | K::Override | K::Final | K::Using | K::Noexcept
                            | K::Operator | K::Friend | K::Explicit | K::Mutable | K::New
                            | K::Delete | K::This | K::Throw | K::Try | K::Catch | K::Decltype
                            | K::ConstCast | K::DynamicCast | K::ReinterpretCast | K::StaticCast
                            | K::WcharT | K::Char8T | K::Char16T | K::Char32T
                        ) => 0,
                    };
                    self.pos += 1;
                }
                Some(word) if qualifier(word).is_some() => {
                    flags |= qualifier(word).unwrap_or(0);
                    self.pos += 1;
                }
                Some(word) if BuiltinSpec::recognizes(word) && ty.is_none() => {
                    if word == K::Int128 && !self.pp.has_int128 {
                        return Err(self.expected("integer type supported by the target"));
                    }
                    if !builtin.add(word) {
                        return Err(self.expected("valid combination of C type specifiers"));
                    }
                    self.pos += 1;
                }
                Some(word @ (K::Struct | K::Union)) if ty.is_none() && builtin.is_empty() => {
                    (ty, record) = self.record_type(word, depth + 1)?;
                }
                None if ty.is_none() && builtin.is_empty() && self.named_type(0) => {
                    let at = self.span();
                    let name = self.name()?;
                    ty = self.ast.push_named_ty(name, at)?;
                }
                None | Some(
                    K::Break | K::Case | K::Char | K::Const | K::Continue | K::Default | K::Do
                    | K::Double | K::Else | K::Enum | K::Float | K::For | K::Goto | K::If
                    | K::Int | K::Long | K::Restrict | K::Return | K::Short | K::Signed
                    | K::Sizeof | K::Struct | K::Switch | K::Union | K::Unsigned | K::Void
                    | K::Volatile | K::While | K::Alignas | K::Alignof | K::Atomic | K::Bool
                    | K::Complex | K::Generic | K::Imaginary | K::Noreturn | K::StaticAssert
                    | K::ThreadLocal | K::BitInt | K::Constexpr | K::False | K::Nullptr
                    | K::True | K::Typeof | K::TypeofUnqual | K::Extension | K::Asm
                    | K::AutoType | K::Int128 | K::Float16 | K::Float128 | K::Nonnull
                    | K::Nullable | K::NullUnspecified | K::Class | K::Namespace | K::Template
                    | K::Typename | K::Public | K::Private | K::Protected | K::Virtual
                    | K::Override | K::Final | K::Using | K::Noexcept | K::Operator | K::Friend
                    | K::Explicit | K::Mutable | K::New | K::Delete | K::This | K::Throw
                    | K::Try | K::Catch | K::Decltype | K::ConstCast | K::DynamicCast
                    | K::ReinterpretCast | K::StaticCast | K::WcharT | K::Char8T | K::Char16T
                    | K::Char32T
                ) => break,
            }
        }
        let Ok(quals) = u8::try_from(flags & QUALIFIERS) else {
            return Err(self.expected("type qualifiers"));
        };
        let mut builtin_kind = None;
        if ty.is_none() {
            let kind = (!builtin.is_empty()).then(|| builtin.kind()).flatten()
                .ok_or_else(|| self.expected("C type specifier"))?;
            ty = self.ast.push_builtin_ty(kind, quals, NONE, self.through_previous(span))?;
            builtin_kind = Some(kind);
        } else if quals != 0 {
            ty = self.ast.push_qualified_ty(ty, quals, self.through_previous(span))?;
        }
        Ok(Specifiers { ty, builtin: builtin_kind, record, span, flags, is_typedef, safety })
    }

    fn strict_c(&self) -> bool {
        self.pp.lang == Lang::C
            && matches!(self.pp.dialect, CDialect::C11 | CDialect::C17 | CDialect::C23)
    }

    // Diagnose only literal bounds here. General constant expressions and
    // target-dependent sizes need semantic evaluation by the layout provider.
    fn check_literal_bound(&self, id: NodeId, allow_zero: bool) -> Result<Option<u64>, ParseError> {
        let row = self.ast.get(id).ok_or(AstError::InvalidNode { id })?;
        let negated = row.kind == NodeKind::ExprUnary && row.flags == UnaryOp::Neg.code();
        let positive = row.kind == NodeKind::ExprUnary && row.flags == UnaryOp::Plus.code();
        let operand = if negated || positive { NodeId(row.lhs) } else { id };
        if let Some((value, unsigned)) = self.ast.int_lit_value(operand) {
            if (value == 0 && !allow_zero) || (value != 0 && negated && !unsigned) {
                return Err(self.expected(if allow_zero { "nonnegative bound" } else { "positive bound" }));
            }
            if negated && unsigned {
                // Unary minus wraps at the literal's selected C integer width.
                let literal = self.ast.get(operand).ok_or(AstError::InvalidNode { id: operand })?;
                let mask = if literal.flags & 2 != 0 { u64::MAX } else { u64::from(u32::MAX) };
                return Ok(Some(value.wrapping_neg() & mask));
            }
            return Ok(Some(value));
        }
        Ok(None)
    }

    fn check_bitfield(&self, spec: Specifiers, ty: NodeId, width: Option<u64>) -> Result<(), ParseError> {
        use BuiltinTyKind as B;
        if ty != spec.ty {
            return Err(self.expected("integer bit-field type"));
        }
        let bits = match spec.builtin {
            Some(B::Bool) => 1,
            Some(B::Char | B::SChar | B::UChar) => 8,
            Some(B::Short | B::UShort) => 16,
            Some(B::Int | B::UInt) => 32,
            Some(B::Long | B::ULong) => if self.pp.long_is_64 { 64 } else { 32 },
            Some(B::LongLong | B::ULongLong) => 64,
            Some(B::Int128 | B::UInt128) => 128,
            Some(B::Void | B::Float | B::Double | B::LongDouble | B::Float16 | B::Float128) => {
                return Err(self.expected("integer bit-field type"));
            }
            None => {
                let mut row = self.ast.get(ty).ok_or(AstError::InvalidNode { id: ty })?;
                if row.kind == NodeKind::TyAttributed {
                    let base = NodeId(row.lhs);
                    row = self.ast.get(base).ok_or(AstError::InvalidNode { id: base })?;
                }
                if row.kind != NodeKind::TyNamed {
                    return Err(self.expected("integer bit-field type"));
                }
                return Ok(());
            }
            Some(B::BitIntSigned | B::BitIntUnsigned) => return Ok(()),
        };
        if self.pp.lang == Lang::C && width.is_some_and(|n| n > bits) {
            return Err(self.expected("bit-field width within the declared type"));
        }
        Ok(())
    }

    fn record_type(
        &mut self,
        word: K,
        depth: usize,
    ) -> Result<(NodeId, NodeId), ParseError> using alloc: Alloc<'_> {
        check_depth(depth)?;
        let start_pos = self.pos;
        let start = self.span();
        self.pos += 1;
        let tag = if self.is_name() { self.name()? } else { Sym::NONE };
        let is_union = word == K::Union;
        let mut decl = NodeId::NONE;
        if self.eat(T::LBrace) {
            let mut has_named_field = false;
            let mut fields = LinearGuard::new(
                CompactVec::new(),
                |v: CompactVec<NodeId>| v.drop_with(alloc),
            );
            while !self.eat(T::RBrace) {
                let spec = self.specifiers(depth + 1)?;
                if spec.is_typedef || spec.safety.is_some() || spec.flags & !QUALIFIERS != 0 {
                    return Err(self.expected("record field type"));
                }
                loop {
                    let (name, ty) = if self.kind(0) == T::Colon {
                        (Sym::NONE, spec.ty)
                    } else {
                        self.object_declarator(spec.ty, DeclaratorMode::Named, depth + 1)?
                    };
                    let field_ty = self.ast.get(ty).ok_or(AstError::InvalidNode { id: ty })?;
                    if field_ty.kind == NodeKind::TyArray && field_ty.rhs == NONE {
                        if is_union || !has_named_field || self.kind(0) != T::Semi || self.kind(1) != T::RBrace {
                            return Err(self.expected("flexible array last in a struct after a named field"));
                        }
                    }
                    let width = if self.eat(T::Colon) {
                        let width = self.expression(CONDITIONAL, depth + 1)?;
                        let bound = self.check_literal_bound(width, name.is_none())?;
                        self.check_bitfield(spec, ty, bound)?;
                        width
                    } else {
                        NodeId::NONE
                    };
                    has_named_field |= !name.is_none();
                    let span = self.through_previous(spec.span);
                    let field = self.ast.push_field_decl(name, ty, width, span)?;
                    fields.try_push(field)?;
                    if !self.eat(T::Comma) {
                        break;
                    }
                }
                self.require_token(T::Semi)?;
            }
            if !has_named_field && self.strict_c() {
                return Err(self.expected("named C record field"));
            }
            let range = self.ast.push_list(fields.as_slice())?;
            let span = self.through_previous(start);
            decl = self.ast.push_record_decl(is_union, tag, range, span)?;
            if let Some(pack) = self.record_pack(start_pos)? {
                let marker = self.ast.push_node(NodeKind::PragmaPack, 0, pack, NONE, span)?;
                self.pack_markers.try_push(marker)?;
            }
        } else if tag.is_none() {
            return Err(self.expected("record tag or definition"));
        }
        let ty = self.ast.push_record_ty(is_union, tag, decl, self.through_previous(start))?;
        Ok((ty, decl))
    }

    fn record_pack(&self, start_pos: usize) -> Result<Option<u32>, ParseError> {
        let events = self.pp.pack_events();
        let start = events.partition_point(|event| at(event.token_index) <= start_pos);
        let previous = start.checked_sub(1)
            .and_then(|i| events.get(i))
            .and_then(|event| event.pack);
        // The AST can record one packing alignment per definition.
        if events.iter().skip(start)
            .take_while(|event| at(event.token_index) < self.pos)
            .any(|event| event.pack != previous)
        {
            return Err(self.expected("constant packing throughout a record definition"));
        }
        Ok(previous)
    }

    fn declarator(
        &mut self,
        mode: DeclaratorMode,
        ops: &mut CompactVec<Derived>,
        depth: usize,
    ) -> Result<Sym, ParseError> using alloc: Alloc<'_> {
        check_depth(depth)?;
        let start = ops.len();
        while self.kind(0) == T::Star {
            check_chain(ops.len() + 1)?;
            let span = self.span();
            self.pos += 1;
            let quals = self.qualifiers()?;
            ops.try_push(Derived::Pointer { quals, span: self.through_previous(span) })?;
        }
        let pointer_end = ops.len();
        // In an abstract declarator, a parenthesis followed by a type starts
        // a parameter list. In a named declarator it groups the name and its operators.
        let name = if self.kind(0) == T::LParen
            && (matches!(mode, DeclaratorMode::Named)
                || !(self.kind(1) == T::RParen || self.starts_type(1)))
        {
            self.pos += 1;
            let name = self.declarator(mode, ops, depth + 1)?;
            self.require_token(T::RParen)?;
            name
        } else if matches!(mode, DeclaratorMode::Named)
            || (matches!(mode, DeclaratorMode::Parameter) && self.is_name())
        {
            self.name()?
        } else {
            Sym::NONE
        };
        loop {
            let span = self.span();
            let op = match self.kind(0) {
                // Check the direct declarator before function declarations
                // split off their result or parameter adjustment erases an array.
                T::LBracket | T::LParen if matches!(ops.last(), Some(Derived::Function { .. })) => {
                    return Err(self.expected("function returning an object type or void"));
                }
                T::LParen if matches!(ops.last(), Some(Derived::Array { .. })) => {
                    return Err(self.expected("array of objects"));
                }
                T::LBracket => {
                    check_chain(ops.len() + 1)?;
                    self.pos += 1;
                    let len = if self.kind(0) == T::RBracket {
                        NodeId::NONE
                    } else {
                        let len = self.expression(ASSIGNMENT, depth + 1)?;
                        let _literal_value = self.check_literal_bound(len, !self.strict_c())?;
                        len
                    };
                    self.require_token(T::RBracket)?;
                    Derived::Array { len, span: self.through_previous(span) }
                }
                T::LParen => {
                    check_chain(ops.len() + 1)?;
                    self.pos += 1;
                    let (params, variadic) = self.parameters(depth + 1)?;
                    Derived::Function { params, variadic, span: self.through_previous(span) }
                }
                T::Eof | T::Newline | T::Ident | T::Number | T::StrLit | T::U8StrLit
                | T::U16StrLit | T::U32StrLit | T::WideStrLit | T::CharLit | T::U8CharLit
                | T::U16CharLit | T::U32CharLit | T::WideCharLit | T::HeaderNameAngle
                | T::HeaderNameQuote | T::RParen | T::RBracket | T::LBrace | T::RBrace | T::Dot
                | T::Ellipsis | T::Arrow | T::Comma | T::Semi | T::Colon | T::Question
                | T::Tilde | T::Bang | T::BangEq | T::Plus | T::PlusPlus | T::PlusEq | T::Minus
                | T::MinusMinus | T::MinusEq | T::Star | T::StarEq | T::Slash | T::SlashEq
                | T::Percent | T::PercentEq | T::Amp | T::AmpAmp | T::AmpEq | T::Pipe
                | T::PipePipe | T::PipeEq | T::Caret | T::CaretEq | T::Eq | T::EqEq | T::Lt
                | T::LtEq | T::LtLt | T::LtLtEq | T::Gt | T::GtEq | T::GtGt | T::GtGtEq
                | T::Hash | T::HashHash | T::ColonColon | T::ArrowStar | T::DotStar
                | T::Spaceship | T::Invalid => break,
            };
            ops.try_push(op)?;
        }
        // Operators are ordered from the name outwards. Move the pointer
        // prefix after the direct declarator and reverse its lexical order.
        if pointer_end != start {
            let ops = ops.as_mut_slice();
            ops.get_mut(pointer_end..).ok_or_else(|| self.expected("direct declarator"))?.reverse();
            ops.get_mut(start..).ok_or_else(|| self.expected("declarator"))?.reverse();
        }
        Ok(name)
    }

    fn qualifiers(&mut self) -> Result<u8, ParseError> {
        let mut quals = 0;
        while let Some(flag) = self.keyword(0).and_then(qualifier) {
            quals |= flag;
            self.pos += 1;
        }
        let Ok(quals) = u8::try_from(quals) else {
            return Err(self.expected("pointer qualifiers"));
        };
        Ok(quals)
    }

    fn apply_declarator(
        &mut self,
        mut ty: NodeId,
        ops: &[Derived],
        mode: DeclaratorMode,
    ) -> Result<NodeId, ParseError> using alloc: Alloc<'_> {
        for (index, op) in ops.iter().enumerate().rev() {
            let adjust = index == 0 && matches!(mode, DeclaratorMode::Parameter);
            ty = match *op {
                Derived::Pointer { quals, span } => self.ast.push_pointer_ty(ty, quals, span)?,
                Derived::Array { len, .. } if index != 0 && len.is_none()
                    && matches!(ops.get(index - 1), Some(Derived::Array { .. })) => {
                    return Err(self.expected("complete array element type"));
                }
                Derived::Array { span, .. } if adjust => self.ast.push_pointer_ty(ty, 0, span)?,
                Derived::Array { len, span } => self.ast.push_array_ty(ty, len, span)?,
                Derived::Function { params, variadic, span } => {
                    let function = self.ast.push_function_ty(ty, params, variadic, span)?;
                    if adjust {
                        self.ast.push_pointer_ty(function, 0, span)?
                    } else {
                        function
                    }
                }
            };
        }
        Ok(ty)
    }

    fn object_declarator(
        &mut self,
        base: NodeId,
        mode: DeclaratorMode,
        depth: usize,
    ) -> Result<(Sym, NodeId), ParseError> using alloc: Alloc<'_> {
        let mut ops = LinearGuard::new(
            CompactVec::new(),
            |v: CompactVec<Derived>| v.drop_with(alloc),
        );
        let name = self.declarator(mode, &mut ops, depth)?;
        let ty = self.apply_declarator(base, ops.as_slice(), mode)?;
        Ok((name, ty))
    }

    fn parameters(
        &mut self,
        depth: usize,
    ) -> Result<(NodeRange, bool), ParseError> using alloc: Alloc<'_> {
        check_depth(depth)?;
        if self.eat(T::RParen) {
            return Ok((NodeRange::EMPTY, false));
        }
        if self.keyword(0) == Some(K::Void) && self.kind(1) == T::RParen {
            self.pos += 2;
            return Ok((NodeRange::EMPTY, false));
        }
        let scope = self.bindings.len();
        let mut params = LinearGuard::new(
            CompactVec::new(),
            |v: CompactVec<NodeId>| v.drop_with(alloc),
        );
        let variadic = loop {
            if self.kind(0) == T::Ellipsis {
                if params.is_empty() && self.pp.lang == Lang::C
                    && matches!(self.pp.dialect, CDialect::C11 | CDialect::C17)
                {
                    return Err(self.expected("parameter before ellipsis"));
                }
                let param = self.ast.push_variadic_param(self.span())?;
                self.pos += 1;
                params.try_push(param)?;
                break true;
            }
            let spec = self.specifiers(depth)?;
            if spec.is_typedef || spec.safety.is_some() || spec.flags & !QUALIFIERS != 0 {
                return Err(self.expected("parameter type"));
            }
            let (name, ty) = self.object_declarator(spec.ty, DeclaratorMode::Parameter, depth + 1)?;
            if ty == spec.ty && spec.builtin == Some(BuiltinTyKind::Void) {
                return Err(self.expected("void only as the sole unnamed parameter"));
            }
            self.bind(name, false)?;
            let span = self.through_previous(spec.span);
            let param = self.ast.push_param_decl(name, ty, span)?;
            params.try_push(param)?;
            if !self.eat(T::Comma) {
                break false;
            }
        };
        self.require_token(T::RParen)?;
        self.leave_scope(scope)?;
        Ok((self.ast.push_list(params.as_slice())?, variadic))
    }

    fn type_name(&mut self, depth: usize) -> Result<NodeId, ParseError> using alloc: Alloc<'_> {
        let spec = self.specifiers(depth)?;
        if spec.is_typedef || spec.safety.is_some() || spec.flags & !QUALIFIERS != 0 {
            return Err(self.expected("type name"));
        }
        let (_, ty) = self.object_declarator(spec.ty, DeclaratorMode::Abstract, depth + 1)?;
        Ok(ty)
    }

    fn declaration(
        &mut self,
        out: &mut CompactVec<NodeId>,
        depth: usize,
    ) -> Result<(), ParseError> using alloc: Alloc<'_> {
        let spec = self.specifiers(depth)?;
        if self.kind(0) == T::Semi && !spec.is_typedef && spec.safety.is_none() {
            let record = if spec.record.is_some() {
                spec.record
            } else if let Some(row) = self.ast.get(spec.ty).filter(|row| row.kind == NodeKind::TyRecord) {
                self.ast.push_record_decl(row.flags != 0, Sym(row.lhs), NodeRange::EMPTY, row.span)?
            } else {
                return Err(self.expected("declarator"));
            };
            self.pos += 1;
            out.try_push(record)?;
            return Ok(());
        }
        // A tagged definition also introduces a tag when a declarator follows it.
        if spec.record.is_some() {
            out.try_push(spec.record)?;
        }
        let mut ops = LinearGuard::new(
            CompactVec::new(),
            |v: CompactVec<Derived>| v.drop_with(alloc),
        );
        let mut first = true;
        loop {
            ops.clear();
            let name = self.declarator(DeclaratorMode::Named, &mut ops, depth + 1)?;
            let mut safety = spec.safety;
            self.safety_attribute(&mut safety)?;
            self.bind(name, spec.is_typedef)?;
            if let (false, [Derived::Function { params, .. }, ret_ops @ ..]) =
                (spec.is_typedef, ops.as_slice())
            {
                let ret = self.apply_declarator(spec.ty, ret_ops, DeclaratorMode::Named)?;
                let body = if self.kind(0) == T::LBrace {
                    if !first || depth != 1 {
                        return Err(self.expected("function definition at file scope"));
                    }
                    self.function_body(*params, depth + 1)?
                } else {
                    NodeId::NONE
                };
                let span = self.through_previous(spec.span);
                let decl = self.ast.push_fn_decl(name, safety, ret, *params, body, span)?;
                out.try_push(decl)?;
                if body.is_some() {
                    return Ok(());
                }
            } else {
                if safety.is_some() {
                    return Err(self.expected("function declaration for blaze_safety attribute"));
                }
                let ty = self.apply_declarator(spec.ty, ops.as_slice(), DeclaratorMode::Named)?;
                let decl = if spec.is_typedef {
                    let span = self.through_previous(spec.span);
                    self.ast.push_typedef_decl(name, ty, span)?
                } else {
                    let init = if self.eat(T::Eq) {
                        self.initializer(depth + 1)?
                    } else {
                        NodeId::NONE
                    };
                    let span = self.through_previous(spec.span);
                    self.ast.push_var_decl(name, spec.flags, ty, init, span)?
                };
                out.try_push(decl)?;
            }
            if !self.eat(T::Comma) {
                break;
            }
            first = false;
        }
        self.require_token(T::Semi)
    }

    fn function_body(
        &mut self,
        params: NodeRange,
        depth: usize,
    ) -> Result<NodeId, ParseError> using alloc: Alloc<'_> {
        let scope = self.bindings.len();
        for index in 0..at(params.len) {
            let &param = self.ast.list(params).get(index)
                .ok_or_else(|| self.expected("valid function parameter"))?;
            let row = self.ast.get(param).ok_or(AstError::InvalidNode { id: param })?;
            self.bind(Sym(row.lhs), false)?;
        }
        let body = self.compound(depth)?;
        self.leave_scope(scope)?;
        Ok(body)
    }

    fn initializer(&mut self, depth: usize) -> Result<NodeId, ParseError> using alloc: Alloc<'_> {
        check_depth(depth)?;
        let span = self.span();
        if !self.eat(T::LBrace) {
            return self.expression(ASSIGNMENT, depth);
        }
        let mut values = LinearGuard::new(
            CompactVec::new(),
            |v: CompactVec<NodeId>| v.drop_with(alloc),
        );
        while self.kind(0) != T::RBrace {
            let value = self.initializer(depth + 1)?;
            values.try_push(value)?;
            if !self.eat(T::Comma) {
                break;
            }
        }
        self.require_token(T::RBrace)?;
        let list = self.ast.push_list(values.as_slice())?;
        Ok(self.ast.push_init_list(list, self.through_previous(span))?)
    }

    fn compound(&mut self, depth: usize) -> Result<NodeId, ParseError> using alloc: Alloc<'_> {
        check_depth(depth)?;
        let start = self.span();
        self.require_token(T::LBrace)?;
        let scope = self.bindings.len();
        let mut statements = LinearGuard::new(
            CompactVec::new(),
            |v: CompactVec<NodeId>| v.drop_with(alloc),
        );
        while !self.eat(T::RBrace) {
            if self.starts_declaration() {
                self.declaration(&mut statements, depth + 1)?;
            } else {
                let statement = self.statement(depth + 1)?;
                statements.try_push(statement)?;
            }
        }
        self.leave_scope(scope)?;
        let list = self.ast.push_list(statements.as_slice())?;
        Ok(self.ast.push_compound_stmt(list, self.through_previous(start))?)
    }

    fn optional_expression(
        &mut self,
        end: T,
        depth: usize,
    ) -> Result<NodeId, ParseError> using alloc: Alloc<'_> {
        let expr = if self.kind(0) == end {
            NodeId::NONE
        } else {
            self.expression(COMMA, depth)?
        };
        self.require_token(end)?;
        Ok(expr)
    }

    fn parenthesized_expression(
        &mut self,
        depth: usize,
    ) -> Result<NodeId, ParseError> using alloc: Alloc<'_> {
        self.require_token(T::LParen)?;
        let expr = self.expression(COMMA, depth)?;
        self.require_token(T::RParen)?;
        Ok(expr)
    }

    fn for_statement(
        &mut self,
        start: Span,
        depth: usize,
    ) -> Result<NodeId, ParseError> using alloc: Alloc<'_> {
        self.require_token(T::LParen)?;
        let scope = self.bindings.len();
        let init_start = self.span();
        let init = if self.starts_declaration() {
            let mut declarations = LinearGuard::new(
                CompactVec::new(),
                |v: CompactVec<NodeId>| v.drop_with(alloc),
            );
            self.declaration(&mut declarations, depth)?;
            match declarations.as_slice() {
                [only] => *only,
                many => {
                    // This list has the for statement's scope, including the condition and body.
                    let list = self.ast.push_list(many)?;
                    self.ast.push_compound_stmt(list, self.through_previous(init_start))?
                }
            }
        } else {
            let expr = self.optional_expression(T::Semi, depth)?;
            if expr.is_none() {
                expr
            } else {
                self.ast.push_expr_stmt(expr, self.through_previous(init_start))?
            }
        };
        let cond = self.optional_expression(T::Semi, depth)?;
        let step = self.optional_expression(T::RParen, depth)?;
        let body = self.statement(depth)?;
        self.leave_scope(scope)?;
        Ok(self.ast.push_for_stmt(init, cond, step, body, self.through_previous(start))?)
    }

    // Keep an explicit marker so the safety policy can refuse asm before lowering any body.
    fn asm(&mut self, statement: bool) -> Result<Span, ParseError> {
        let start = self.span();
        self.pos += 1;
        if statement {
            while matches!(self.keyword(0), Some(K::Volatile | K::Inline | K::Goto)) {
                self.pos += 1;
            }
        }
        self.require_token(T::LParen)?;
        if !self.kind(0).is_string_lit() {
            return Err(self.expected("assembly template string"));
        }
        let mut depth = 1;
        while depth != 0 {
            match self.kind(0) {
                T::LParen => {
                    depth += 1;
                    check_depth(depth)?;
                }
                T::RParen => depth -= 1,
                T::Eof => return Err(self.expected("closing parenthesis of assembly")),
                T::Newline | T::Ident | T::Number | T::StrLit | T::U8StrLit | T::U16StrLit
                | T::U32StrLit | T::WideStrLit | T::CharLit | T::U8CharLit | T::U16CharLit
                | T::U32CharLit | T::WideCharLit | T::HeaderNameAngle | T::HeaderNameQuote
                | T::LBracket | T::RBracket | T::LBrace | T::RBrace | T::Dot | T::Ellipsis
                | T::Arrow | T::Comma | T::Semi | T::Colon | T::Question | T::Tilde | T::Bang
                | T::BangEq | T::Plus | T::PlusPlus | T::PlusEq | T::Minus | T::MinusMinus
                | T::MinusEq | T::Star | T::StarEq | T::Slash | T::SlashEq | T::Percent
                | T::PercentEq | T::Amp | T::AmpAmp | T::AmpEq | T::Pipe | T::PipePipe
                | T::PipeEq | T::Caret | T::CaretEq | T::Eq | T::EqEq | T::Lt | T::LtEq
                | T::LtLt | T::LtLtEq | T::Gt | T::GtEq | T::GtGt | T::GtGtEq | T::Hash
                | T::HashHash | T::ColonColon | T::ArrowStar | T::DotStar | T::Spaceship
                | T::Invalid => {}
            }
            self.pos += 1;
        }
        self.require_token(T::Semi)?;
        Ok(self.through_previous(start))
    }

    fn statement(&mut self, depth: usize) -> Result<NodeId, ParseError> using alloc: Alloc<'_> {
        check_depth(depth)?;
        let start = self.span();
        if self.kind(0) == T::LBrace {
            return self.compound(depth);
        }
        if self.eat(T::Semi) {
            return Ok(self.ast.push_empty_stmt(start)?);
        }
        let child = depth + 1;
        Ok(match self.keyword(0) {
            Some(K::If) => {
                self.pos += 1;
                let cond = self.parenthesized_expression(child)?;
                let then_stmt = self.statement(child)?;
                let else_stmt = if self.eat_word(K::Else) {
                    self.statement(child)?
                } else {
                    NodeId::NONE
                };
                self.ast.push_if_stmt(cond, then_stmt, else_stmt, self.through_previous(start))?
            }
            Some(K::While) => {
                self.pos += 1;
                let cond = self.parenthesized_expression(child)?;
                let body = self.statement(child)?;
                self.ast.push_while_stmt(cond, body, self.through_previous(start))?
            }
            Some(K::Do) => {
                self.pos += 1;
                let body = self.statement(child)?;
                if !self.eat_word(K::While) {
                    return Err(self.expected("while after do body"));
                }
                let cond = self.parenthesized_expression(child)?;
                self.require_token(T::Semi)?;
                self.ast.push_do_while_stmt(body, cond, self.through_previous(start))?
            }
            Some(K::For) => {
                self.pos += 1;
                return self.for_statement(start, child);
            }
            Some(K::Return) => {
                self.pos += 1;
                let expr = self.optional_expression(T::Semi, child)?;
                self.ast.push_return_stmt(expr, self.through_previous(start))?
            }
            Some(word @ (K::Break | K::Continue)) => {
                self.pos += 1;
                self.require_token(T::Semi)?;
                let span = self.through_previous(start);
                if word == K::Break {
                    self.ast.push_break_stmt(span)?
                } else {
                    self.ast.push_continue_stmt(span)?
                }
            }
            Some(K::Asm) => {
                let span = self.asm(true)?;
                self.ast.push_asm_stmt(span)?
            }
            None | Some(
                K::Auto | K::Case | K::Char | K::Const | K::Default | K::Double | K::Else
                | K::Enum | K::Extern | K::Float | K::Goto | K::Inline | K::Int | K::Long
                | K::Register | K::Restrict | K::Short | K::Signed | K::Sizeof | K::Static
                | K::Struct | K::Switch | K::Typedef | K::Union | K::Unsigned | K::Void
                | K::Volatile | K::Alignas | K::Alignof | K::Atomic | K::Bool | K::Complex
                | K::Generic | K::Imaginary | K::Noreturn | K::StaticAssert | K::ThreadLocal
                | K::BitInt | K::Constexpr | K::False | K::Nullptr | K::True | K::Typeof
                | K::TypeofUnqual | K::Extension | K::Attribute | K::AutoType | K::Int128
                | K::Float16 | K::Float128 | K::Nonnull | K::Nullable | K::NullUnspecified
                | K::Class | K::Namespace | K::Template | K::Typename | K::Public | K::Private
                | K::Protected | K::Virtual | K::Override | K::Final | K::Using | K::Noexcept
                | K::Operator | K::Friend | K::Explicit | K::Mutable | K::New | K::Delete
                | K::This | K::Throw | K::Try | K::Catch | K::Decltype | K::ConstCast
                | K::DynamicCast | K::ReinterpretCast | K::StaticCast | K::WcharT | K::Char8T
                | K::Char16T | K::Char32T
            ) => {
                let expr = self.expression(COMMA, child)?;
                self.require_token(T::Semi)?;
                self.ast.push_expr_stmt(expr, self.through_previous(start))?
            }
        })
    }

    fn expression(
        &mut self,
        minimum: u8,
        depth: usize,
    ) -> Result<NodeId, ParseError> using alloc: Alloc<'_> {
        check_depth(depth)?;
        let start = self.span();
        let mut lhs = self.prefix(depth)?;
        let mut chain = 0;
        loop {
            if minimum <= CONDITIONAL && self.eat(T::Question) {
                chain += 1;
                check_chain(chain)?;
                let yes = self.expression(COMMA, depth + 1)?;
                self.require_token(T::Colon)?;
                let no = self.expression(CONDITIONAL, depth + 1)?;
                lhs = self.ast.push_ternary(lhs, yes, no, self.through_previous(start))?;
                continue;
            }
            let Some((op, rank)) = infix(self.kind(0)) else {
                break;
            };
            if rank < minimum {
                break;
            }
            chain += 1;
            check_chain(chain)?;
            self.pos += 1;
            let rhs_minimum = rank + u8::from(rank != ASSIGNMENT);
            let rhs = self.expression(rhs_minimum, depth + 1)?;
            lhs = self.ast.push_binary(op, lhs, rhs, self.through_previous(start))?;
        }
        Ok(lhs)
    }

    fn prefix(&mut self, depth: usize) -> Result<NodeId, ParseError> using alloc: Alloc<'_> {
        check_depth(depth)?;
        let start = self.span();
        if self.eat_word(K::Sizeof) {
            if self.kind(0) == T::LParen && self.starts_type(1) {
                self.pos += 1;
                let ty = self.type_name(depth + 1)?;
                self.require_token(T::RParen)?;
                return Ok(self.ast.push_sizeof_type(ty, self.through_previous(start))?);
            }
            let expr = self.prefix(depth + 1)?;
            return Ok(self.ast.push_sizeof_expr(expr, self.through_previous(start))?);
        }
        if self.kind(0) == T::LParen && self.starts_type(1) {
            self.pos += 1;
            let ty = self.type_name(depth + 1)?;
            self.require_token(T::RParen)?;
            let expr = self.prefix(depth + 1)?;
            return Ok(self.ast.push_cast(ty, expr, self.through_previous(start))?);
        }
        let op = match self.kind(0) {
            T::Plus => Some(UnaryOp::Plus),
            T::Minus => Some(UnaryOp::Neg),
            T::Tilde => Some(UnaryOp::BitNot),
            T::Bang => Some(UnaryOp::LogNot),
            T::Star => Some(UnaryOp::Deref),
            T::Amp => Some(UnaryOp::AddrOf),
            T::PlusPlus => Some(UnaryOp::PreInc),
            T::MinusMinus => Some(UnaryOp::PreDec),
            T::Ident if self.keyword(0) == Some(K::Extension) => Some(UnaryOp::Extension),
            T::Eof | T::Newline | T::Ident | T::Number | T::StrLit | T::U8StrLit | T::U16StrLit
            | T::U32StrLit | T::WideStrLit | T::CharLit | T::U8CharLit | T::U16CharLit
            | T::U32CharLit | T::WideCharLit | T::HeaderNameAngle | T::HeaderNameQuote
            | T::LParen | T::RParen | T::LBracket | T::RBracket | T::LBrace | T::RBrace | T::Dot
            | T::Ellipsis | T::Arrow | T::Comma | T::Semi | T::Colon | T::Question | T::BangEq
            | T::PlusEq | T::MinusEq | T::StarEq | T::Slash | T::SlashEq | T::Percent
            | T::PercentEq | T::AmpAmp | T::AmpEq | T::Pipe | T::PipePipe | T::PipeEq | T::Caret
            | T::CaretEq | T::Eq | T::EqEq | T::Lt | T::LtEq | T::LtLt | T::LtLtEq | T::Gt
            | T::GtEq | T::GtGt | T::GtGtEq | T::Hash | T::HashHash | T::ColonColon
            | T::ArrowStar | T::DotStar | T::Spaceship | T::Invalid => None,
        };
        if let Some(op) = op {
            self.pos += 1;
            let expr = self.prefix(depth + 1)?;
            return Ok(self.ast.push_unary(op, expr, self.through_previous(start))?);
        }
        self.postfix(depth)
    }

    fn postfix(&mut self, depth: usize) -> Result<NodeId, ParseError> using alloc: Alloc<'_> {
        let start = self.span();
        let mut expr = self.primary(depth)?;
        let mut chain = 0;
        loop {
            expr = match self.kind(0) {
                T::LParen => {
                    self.pos += 1;
                    let mut args = LinearGuard::new(
                        CompactVec::new(),
                        |v: CompactVec<NodeId>| v.drop_with(alloc),
                    );
                    if !self.eat(T::RParen) {
                        loop {
                            let arg = self.expression(ASSIGNMENT, depth + 1)?;
                            args.try_push(arg)?;
                            if !self.eat(T::Comma) {
                                break;
                            }
                        }
                        self.require_token(T::RParen)?;
                    }
                    let list = self.ast.push_list(args.as_slice())?;
                    self.ast.push_call(expr, list, self.through_previous(start))?
                }
                T::LBracket => {
                    self.pos += 1;
                    let index = self.expression(COMMA, depth + 1)?;
                    self.require_token(T::RBracket)?;
                    self.ast.push_index(expr, index, self.through_previous(start))?
                }
                kind @ (T::Dot | T::Arrow) => {
                    self.pos += 1;
                    let member = self.name()?;
                    self.ast.push_member(expr, member, kind == T::Arrow, self.through_previous(start))?
                }
                kind @ (T::PlusPlus | T::MinusMinus) => {
                    self.pos += 1;
                    let op = if kind == T::PlusPlus { UnaryOp::PostInc } else { UnaryOp::PostDec };
                    self.ast.push_unary(op, expr, self.through_previous(start))?
                }
                T::Eof | T::Newline | T::Ident | T::Number | T::StrLit | T::U8StrLit
                | T::U16StrLit | T::U32StrLit | T::WideStrLit | T::CharLit | T::U8CharLit
                | T::U16CharLit | T::U32CharLit | T::WideCharLit | T::HeaderNameAngle
                | T::HeaderNameQuote | T::RParen | T::RBracket | T::LBrace | T::RBrace
                | T::Ellipsis | T::Comma | T::Semi | T::Colon | T::Question | T::Tilde | T::Bang
                | T::BangEq | T::Plus | T::PlusEq | T::Minus | T::MinusEq | T::Star | T::StarEq
                | T::Slash | T::SlashEq | T::Percent | T::PercentEq | T::Amp | T::AmpAmp
                | T::AmpEq | T::Pipe | T::PipePipe | T::PipeEq | T::Caret | T::CaretEq | T::Eq
                | T::EqEq | T::Lt | T::LtEq | T::LtLt | T::LtLtEq | T::Gt | T::GtEq | T::GtGt
                | T::GtGtEq | T::Hash | T::HashHash | T::ColonColon | T::ArrowStar | T::DotStar
                | T::Spaceship | T::Invalid => break,
            };
            chain += 1;
            check_chain(chain)?;
        }
        Ok(expr)
    }

    fn primary(&mut self, depth: usize) -> Result<NodeId, ParseError> using alloc: Alloc<'_> {
        let token = self.token(0).ok_or_else(|| self.expected("expression"))?;
        let span = token.span;
        if token.kind == T::LParen {
            return self.parenthesized_expression(depth + 1);
        }
        let expr = if token.kind == T::Number {
            let literal = self.pp.integer_literal(token)
                .ok_or_else(|| self.expected("integer literal"))?;
            let (unsigned, wide) = literal.ordinary_type(self.pp.long_is_64)
                .ok_or_else(|| self.expected("representable C integer literal"))?;
            self.ast.push_typed_int_lit(literal.bits, unsigned, wide, span)?
        } else if token.kind.is_char_lit() {
            let value = self.pp.char_literal(token)
                .ok_or_else(|| self.expected("character literal"))?;
            // The lexer returns a sign- or zero-extended 32-bit C value.
            // Store its bit pattern, including negative plain-char promotions.
            let (bits, _) = crate::model::split(u64::from_ne_bytes(value.to_ne_bytes()));
            self.ast.push_char_lit(bits, span)?
        } else if token.kind == T::Ident {
            let keyword = self.keyword(0);
            if matches!(keyword, Some(K::True | K::False)) {
                self.ast.push_bool_lit(keyword == Some(K::True), span)?
            } else if keyword == Some(K::Nullptr) {
                self.ast.push_nullptr(span)?
            } else if keyword.is_none() {
                self.ast.push_ident(token.sym, span)?
            } else {
                return Err(self.expected("expression"));
            }
        } else {
            return Err(self.expected("expression"));
        };
        self.pos += 1;
        Ok(expr)
    }
}
