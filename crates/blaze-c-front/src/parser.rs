//! Depth-bounded C parser over preprocessed tokens. Allocation is explicit, and
//! a failed parse restores the AST to its previous contents.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;

use blaze_c::{CSafetyMode, FrontState, NONE};
use blaze_own::{BrandedAlloc, LinearGuard, Refused, UnmanagedVec};

use crate::ast::{
    Ast, AstError, BinaryOp, BuiltinTyKind, DeclFlags, MOST_DEPTH, NodeId, NodeKind, NodeRange,
    UnaryOp,
};
use crate::lex::{Keyword as K, TokenKind as T, parse_char_literal, parse_int_literal};
use crate::pp::{PpError, PpToken, Preprocessor, Sym};
use crate::source::Span;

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

impl<T> From<Refused<T>> for ParseError {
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
pub fn parse_tokens<'id, A: Allocator>(
    alloc: &BrandedAlloc<'id, A>,
    pp: &Preprocessor<'id>,
    ast: &mut Ast<'id>,
) -> Result<NodeId, ParseError> {
    if pp.state() != FrontState::Done {
        return Err(ParseError::PreprocessorIncomplete { state: pp.state() });
    }
    let checkpoint = ast.checkpoint();
    let mut bindings = LinearGuard::new(
        UnmanagedVec::new(),
        |v: UnmanagedVec<'id, Binding>| v.free(alloc),
    );
    let mut parser = Parser { pp, ast, bindings: &mut bindings, packed_record: None, pos: 0 };
    let result = parser.translation_unit(alloc);
    if result.is_err() {
        ast.rollback(checkpoint);
    }
    result
}

#[derive(Clone, Copy)]
struct Binding {
    name: Sym,
    is_typedef: bool,
}

struct Parser<'a, 'id> {
    pp: &'a Preprocessor<'id>,
    ast: &'a mut Ast<'id>,
    bindings: &'a mut UnmanagedVec<'id, Binding>,
    packed_record: Option<(u32, Span)>,
    pos: usize,
}

const QUALIFIERS: u16 = DeclFlags::CONST | DeclFlags::VOLATILE | DeclFlags::RESTRICT;
const COMMA: u8 = 1;
const ASSIGNMENT: u8 = 2;
const CONDITIONAL: u8 = 3;

fn infix(kind: T) -> Option<(BinaryOp, u8)> {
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
        _ => return None,
    })
}

#[derive(Clone, Copy)]
struct Specifiers {
    ty: NodeId,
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

fn check_depth(depth: usize) -> Result<(), ParseError> {
    if depth > MOST_DEPTH {
        return Err(AstError::DepthExceeded { max_depth: MOST_DEPTH }.into());
    }
    Ok(())
}

fn qualifier(word: K) -> Option<u16> {
    match word {
        K::Const => Some(DeclFlags::CONST),
        K::Volatile => Some(DeclFlags::VOLATILE),
        K::Restrict => Some(DeclFlags::RESTRICT),
        _ => None,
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
            _ => return false,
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
                _ => B::Char,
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
                _ => return None,
            },
            _ => return None,
        })
    }
}

impl<'id> Parser<'_, 'id> {
    fn token(&self, offset: usize) -> Option<PpToken> {
        self.pp.tokens().get(self.pos + offset).copied()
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

    fn expect(&mut self, kind: T) -> Result<(), ParseError> {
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
            _ => Err(self.expected("identifier")),
        }
    }

    fn named_type(&self, offset: usize) -> bool {
        let Some(token) = self.token(offset).filter(|token| token.kind == T::Ident) else {
            return false;
        };
        if let Some(binding) = self.bindings.iter().rev().find(|binding| binding.name == token.sym) {
            return binding.is_typedef;
        }
        matches!(self.bytes(token), b"int8_t" | b"uint8_t" | b"int16_t" | b"uint16_t"
            | b"int32_t" | b"uint32_t" | b"int64_t" | b"uint64_t" | b"size_t" | b"ssize_t"
            | b"ptrdiff_t" | b"intptr_t" | b"uintptr_t")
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

    fn bind<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        name: Sym,
        is_typedef: bool,
    ) -> Result<(), ParseError> {
        if !name.is_none() {
            self.bindings.try_push(alloc, Binding { name, is_typedef })?;
        }
        Ok(())
    }

    fn translation_unit<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<NodeId, ParseError> {
        let start = self.span();
        let mut declarations = LinearGuard::new(
            UnmanagedVec::new(),
            |v: UnmanagedVec<'id, NodeId>| v.free(alloc),
        );
        while self.kind(0) != T::Eof {
            if self.keyword(0) == Some(K::Asm) {
                let span = self.asm(false)?;
                let decl = self.ast.push_node(alloc, NodeKind::AsmDecl, 0, NONE, NONE, span)?;
                declarations.try_push(alloc, decl)?;
            } else {
                self.declaration(alloc, &mut declarations, 1)?;
            }
        }
        if let Some((pack, span)) = self.packed_record {
            let marker = self.ast.push_node(alloc, NodeKind::PragmaPack, 0, pack, NONE, span)?;
            declarations.try_push(alloc, marker)?;
        }
        let list = self.ast.push_list(alloc, declarations.as_slice())?;
        let span = self.through_previous(start);
        let root = self.ast.push_translation_unit(alloc, list, span)?;
        // Also bound trees grown by iterative productions, such as a long chain of additions.
        self.ast.max_depth(alloc, root)?;
        for &decl in declarations.iter() {
            self.ast.push_root(alloc, decl)?;
        }
        Ok(root)
    }

    fn safety_attribute(&mut self, safety: &mut Option<CSafetyMode>) -> Result<(), ParseError> {
        while self.eat_word(K::Attribute) {
            self.expect(T::LParen)?;
            self.expect(T::LParen)?;
            if !self.token(0).is_some_and(|token| {
                token.kind == T::Ident && self.bytes(token) == b"blaze_safety"
            }) {
                return Err(self.expected("blaze_safety attribute"));
            }
            self.pos += 1;
            self.expect(T::LParen)?;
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
            self.expect(T::RParen)?;
            self.expect(T::RParen)?;
            self.expect(T::RParen)?;
        }
        Ok(())
    }

    fn specifiers<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        depth: usize,
    ) -> Result<Specifiers, ParseError> {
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
                        _ => 0,
                    };
                    self.pos += 1;
                }
                Some(word) if qualifier(word).is_some() => {
                    flags |= qualifier(word).unwrap_or(0);
                    self.pos += 1;
                }
                Some(word) if BuiltinSpec::recognizes(word) && ty.is_none() => {
                    if !builtin.add(word) {
                        return Err(self.expected("valid combination of C type specifiers"));
                    }
                    self.pos += 1;
                }
                Some(word @ (K::Struct | K::Union)) if ty.is_none() && builtin.is_empty() => {
                    (ty, record) = self.record_type(alloc, word, depth + 1)?;
                }
                None if ty.is_none() && builtin.is_empty() && self.named_type(0) => {
                    let at = self.span();
                    let name = self.name()?;
                    ty = self.ast.push_named_ty(alloc, name, at)?;
                }
                _ => break,
            }
        }
        let quals = flags & QUALIFIERS;
        if ty.is_none() {
            let kind = (!builtin.is_empty()).then(|| builtin.kind()).flatten()
                .ok_or_else(|| self.expected("C type specifier"))?;
            ty = self.ast.push_builtin_ty(alloc, kind, quals as u8, NONE, self.through_previous(span))?;
        } else if quals != 0 {
            ty = self.ast.push_qualified_ty(alloc, ty, quals as u8, self.through_previous(span))?;
        }
        Ok(Specifiers { ty, record, span, flags, is_typedef, safety })
    }

    fn record_type<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        word: K,
        depth: usize,
    ) -> Result<(NodeId, NodeId), ParseError> {
        check_depth(depth)?;
        let start_pos = self.pos;
        let start = self.span();
        self.pos += 1;
        let tag = if self.is_name() { self.name()? } else { Sym::NONE };
        let is_union = word == K::Union;
        let mut decl = NodeId::NONE;
        if self.eat(T::LBrace) {
            let mut fields = LinearGuard::new(
                UnmanagedVec::new(),
                |v: UnmanagedVec<'id, NodeId>| v.free(alloc),
            );
            while !self.eat(T::RBrace) {
                let spec = self.specifiers(alloc, depth + 1)?;
                if spec.is_typedef || spec.safety.is_some() || spec.flags & !QUALIFIERS != 0 {
                    return Err(self.expected("record field type"));
                }
                loop {
                    let (name, ty) = if self.kind(0) == T::Colon {
                        (Sym::NONE, spec.ty)
                    } else {
                        self.object_declarator(alloc, spec.ty, DeclaratorMode::Named, depth + 1)?
                    };
                    let width = if self.eat(T::Colon) {
                        self.expression(alloc, CONDITIONAL, depth + 1)?
                    } else {
                        NodeId::NONE
                    };
                    let span = self.through_previous(spec.span);
                    let field = self.ast.push_field_decl(alloc, name, ty, width, span)?;
                    fields.try_push(alloc, field)?;
                    if !self.eat(T::Comma) {
                        break;
                    }
                }
                self.expect(T::Semi)?;
            }
            let range = self.ast.push_list(alloc, fields.as_slice())?;
            let span = self.through_previous(start);
            decl = self.ast.push_record_decl(alloc, is_union, tag, range, span)?;
            if self.packed_record.is_none()
                && let Some(pack) = self.record_pack(start_pos)
            {
                self.packed_record = Some((pack, span));
            }
        } else if tag.is_none() {
            return Err(self.expected("record tag or definition"));
        }
        let ty = self.ast.push_record_ty(alloc, is_union, tag, decl, self.through_previous(start))?;
        Ok((ty, decl))
    }

    fn record_pack(&self, start_pos: usize) -> Option<u32> {
        let events = self.pp.pack_events();
        let start = events.partition_point(|event| event.token_index as usize <= start_pos);
        let previous = start.checked_sub(1).and_then(|i| events[i].pack);
        previous.or_else(|| {
            events[start..].iter()
                .take_while(|event| (event.token_index as usize) < self.pos)
                .find_map(|event| event.pack)
        })
    }

    fn declarator<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        mode: DeclaratorMode,
        ops: &mut UnmanagedVec<'id, Derived>,
        depth: usize,
    ) -> Result<Sym, ParseError> {
        check_depth(depth)?;
        let start = ops.len();
        while self.kind(0) == T::Star {
            check_depth(depth + ops.len())?;
            let span = self.span();
            self.pos += 1;
            let quals = self.qualifiers();
            ops.try_push(alloc, Derived::Pointer { quals, span: self.through_previous(span) })?;
        }
        let pointer_end = ops.len();
        // In an abstract declarator, a parenthesis followed by a type starts
        // a parameter list. In a named declarator it groups the name and its operators.
        let name = if self.kind(0) == T::LParen
            && (matches!(mode, DeclaratorMode::Named)
                || !(self.kind(1) == T::RParen || self.starts_type(1)))
        {
            self.pos += 1;
            let name = self.declarator(alloc, mode, ops, depth + 1)?;
            self.expect(T::RParen)?;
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
                T::LBracket => {
                    check_depth(depth + ops.len())?;
                    self.pos += 1;
                    let len = if self.kind(0) == T::RBracket {
                        NodeId::NONE
                    } else {
                        self.expression(alloc, ASSIGNMENT, depth + 1)?
                    };
                    self.expect(T::RBracket)?;
                    Derived::Array { len, span: self.through_previous(span) }
                }
                T::LParen => {
                    check_depth(depth + ops.len())?;
                    self.pos += 1;
                    let (params, variadic) = self.parameters(alloc, depth + 1)?;
                    Derived::Function { params, variadic, span: self.through_previous(span) }
                }
                _ => break,
            };
            ops.try_push(alloc, op)?;
        }
        // Operators are ordered from the name outwards. Move the pointer
        // prefix after the direct declarator and reverse its lexical order.
        let pointers = pointer_end - start;
        if pointers != 0 {
            let ops = &mut ops.as_mut_slice()[start..];
            ops.rotate_left(pointers);
            let suffix_end = ops.len() - pointers;
            ops[suffix_end..].reverse();
        }
        Ok(name)
    }

    fn qualifiers(&mut self) -> u8 {
        let mut quals = 0;
        while let Some(flag) = self.keyword(0).and_then(qualifier) {
            quals |= flag as u8;
            self.pos += 1;
        }
        quals
    }

    fn apply_declarator<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        mut ty: NodeId,
        ops: &[Derived],
        mode: DeclaratorMode,
    ) -> Result<NodeId, ParseError> {
        for (index, op) in ops.iter().enumerate().rev() {
            let adjust = index == 0 && matches!(mode, DeclaratorMode::Parameter);
            ty = match *op {
                Derived::Pointer { quals, span } => self.ast.push_pointer_ty(alloc, ty, quals, span)?,
                Derived::Array { span, .. } if adjust => self.ast.push_pointer_ty(alloc, ty, 0, span)?,
                Derived::Array { len, span } => self.ast.push_array_ty(alloc, ty, len, span)?,
                Derived::Function { params, variadic, span } => {
                    let function = self.ast.push_function_ty(alloc, ty, params, variadic, span)?;
                    if adjust {
                        self.ast.push_pointer_ty(alloc, function, 0, span)?
                    } else {
                        function
                    }
                }
            };
        }
        Ok(ty)
    }

    fn object_declarator<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        base: NodeId,
        mode: DeclaratorMode,
        depth: usize,
    ) -> Result<(Sym, NodeId), ParseError> {
        let mut ops = LinearGuard::new(
            UnmanagedVec::new(),
            |v: UnmanagedVec<'id, Derived>| v.free(alloc),
        );
        let name = self.declarator(alloc, mode, &mut ops, depth)?;
        let ty = self.apply_declarator(alloc, base, ops.as_slice(), mode)?;
        Ok((name, ty))
    }

    fn parameters<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        depth: usize,
    ) -> Result<(NodeRange, bool), ParseError> {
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
            UnmanagedVec::new(),
            |v: UnmanagedVec<'id, NodeId>| v.free(alloc),
        );
        let variadic = loop {
            if self.kind(0) == T::Ellipsis {
                let param = self.ast.push_variadic_param(alloc, self.span())?;
                self.pos += 1;
                params.try_push(alloc, param)?;
                break true;
            }
            let spec = self.specifiers(alloc, depth)?;
            if spec.is_typedef || spec.safety.is_some() || spec.flags & !QUALIFIERS != 0 {
                return Err(self.expected("parameter type"));
            }
            let (name, ty) = self.object_declarator(alloc, spec.ty, DeclaratorMode::Parameter, depth + 1)?;
            self.bind(alloc, name, false)?;
            let span = self.through_previous(spec.span);
            let param = self.ast.push_param_decl(alloc, name, ty, span)?;
            params.try_push(alloc, param)?;
            if !self.eat(T::Comma) {
                break false;
            }
        };
        self.expect(T::RParen)?;
        self.bindings.truncate(scope);
        Ok((self.ast.push_list(alloc, params.as_slice())?, variadic))
    }

    fn type_name<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        depth: usize,
    ) -> Result<NodeId, ParseError> {
        let spec = self.specifiers(alloc, depth)?;
        if spec.is_typedef || spec.safety.is_some() || spec.flags & !QUALIFIERS != 0 {
            return Err(self.expected("type name"));
        }
        let (_, ty) = self.object_declarator(alloc, spec.ty, DeclaratorMode::Abstract, depth + 1)?;
        Ok(ty)
    }

    fn declaration<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        out: &mut UnmanagedVec<'id, NodeId>,
        depth: usize,
    ) -> Result<(), ParseError> {
        let spec = self.specifiers(alloc, depth)?;
        if self.kind(0) == T::Semi && !spec.is_typedef && spec.safety.is_none() {
            let record = if spec.record.is_some() {
                spec.record
            } else if let Some(row) = self.ast.get(spec.ty).filter(|row| row.kind == NodeKind::TyRecord) {
                self.ast.push_record_decl(alloc, row.flags != 0, Sym(row.lhs), NodeRange::EMPTY, row.span)?
            } else {
                return Err(self.expected("declarator"));
            };
            self.pos += 1;
            out.try_push(alloc, record)?;
            return Ok(());
        }
        // A tagged definition also introduces a tag when a declarator follows it.
        if spec.record.is_some() {
            out.try_push(alloc, spec.record)?;
        }
        let mut ops = LinearGuard::new(
            UnmanagedVec::new(),
            |v: UnmanagedVec<'id, Derived>| v.free(alloc),
        );
        let mut first = true;
        loop {
            ops.clear();
            let name = self.declarator(alloc, DeclaratorMode::Named, &mut ops, depth + 1)?;
            let mut safety = spec.safety;
            self.safety_attribute(&mut safety)?;
            self.bind(alloc, name, spec.is_typedef)?;
            if !spec.is_typedef
                && let [Derived::Function { params, .. }, ret_ops @ ..] = ops.as_slice()
            {
                let ret = self.apply_declarator(alloc, spec.ty, ret_ops, DeclaratorMode::Named)?;
                let body = if self.kind(0) == T::LBrace {
                    if !first || depth != 1 {
                        return Err(self.expected("function definition at file scope"));
                    }
                    self.function_body(alloc, *params, depth + 1)?
                } else {
                    NodeId::NONE
                };
                let span = self.through_previous(spec.span);
                let decl = self.ast.push_fn_decl(alloc, name, safety, ret, *params, body, span)?;
                out.try_push(alloc, decl)?;
                if body.is_some() {
                    return Ok(());
                }
            } else {
                if safety.is_some() {
                    return Err(self.expected("function declaration for blaze_safety attribute"));
                }
                let ty = self.apply_declarator(alloc, spec.ty, ops.as_slice(), DeclaratorMode::Named)?;
                let decl = if spec.is_typedef {
                    let span = self.through_previous(spec.span);
                    self.ast.push_typedef_decl(alloc, name, ty, span)?
                } else {
                    let init = if self.eat(T::Eq) {
                        self.initializer(alloc, depth + 1)?
                    } else {
                        NodeId::NONE
                    };
                    let span = self.through_previous(spec.span);
                    self.ast.push_var_decl(alloc, name, spec.flags, ty, init, span)?
                };
                out.try_push(alloc, decl)?;
            }
            if !self.eat(T::Comma) {
                break;
            }
            first = false;
        }
        self.expect(T::Semi)
    }

    fn function_body<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        params: NodeRange,
        depth: usize,
    ) -> Result<NodeId, ParseError> {
        let scope = self.bindings.len();
        for index in 0..params.len as usize {
            let param = self.ast.list(params)[index];
            let row = self.ast.get(param).ok_or(AstError::InvalidNode { id: param })?;
            self.bind(alloc, Sym(row.lhs), false)?;
        }
        let body = self.compound(alloc, depth)?;
        self.bindings.truncate(scope);
        Ok(body)
    }

    fn initializer<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        depth: usize,
    ) -> Result<NodeId, ParseError> {
        check_depth(depth)?;
        let span = self.span();
        if !self.eat(T::LBrace) {
            return self.expression(alloc, ASSIGNMENT, depth);
        }
        let mut values = LinearGuard::new(
            UnmanagedVec::new(),
            |v: UnmanagedVec<'id, NodeId>| v.free(alloc),
        );
        while self.kind(0) != T::RBrace {
            let value = self.initializer(alloc, depth + 1)?;
            values.try_push(alloc, value)?;
            if !self.eat(T::Comma) {
                break;
            }
        }
        self.expect(T::RBrace)?;
        let list = self.ast.push_list(alloc, values.as_slice())?;
        Ok(self.ast.push_init_list(alloc, list, self.through_previous(span))?)
    }

    fn compound<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        depth: usize,
    ) -> Result<NodeId, ParseError> {
        check_depth(depth)?;
        let start = self.span();
        self.expect(T::LBrace)?;
        let scope = self.bindings.len();
        let mut statements = LinearGuard::new(
            UnmanagedVec::new(),
            |v: UnmanagedVec<'id, NodeId>| v.free(alloc),
        );
        while !self.eat(T::RBrace) {
            if self.starts_declaration() {
                self.declaration(alloc, &mut statements, depth + 1)?;
            } else {
                let statement = self.statement(alloc, depth + 1)?;
                statements.try_push(alloc, statement)?;
            }
        }
        self.bindings.truncate(scope);
        let list = self.ast.push_list(alloc, statements.as_slice())?;
        Ok(self.ast.push_compound_stmt(alloc, list, self.through_previous(start))?)
    }

    fn optional_expression<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        end: T,
        depth: usize,
    ) -> Result<NodeId, ParseError> {
        let expr = if self.kind(0) == end {
            NodeId::NONE
        } else {
            self.expression(alloc, COMMA, depth)?
        };
        self.expect(end)?;
        Ok(expr)
    }

    fn parenthesized_expression<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        depth: usize,
    ) -> Result<NodeId, ParseError> {
        self.expect(T::LParen)?;
        let expr = self.expression(alloc, COMMA, depth)?;
        self.expect(T::RParen)?;
        Ok(expr)
    }

    fn for_statement<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        start: Span,
        depth: usize,
    ) -> Result<NodeId, ParseError> {
        self.expect(T::LParen)?;
        let scope = self.bindings.len();
        let init_start = self.span();
        let init = if self.starts_declaration() {
            let mut declarations = LinearGuard::new(
                UnmanagedVec::new(),
                |v: UnmanagedVec<'id, NodeId>| v.free(alloc),
            );
            self.declaration(alloc, &mut declarations, depth)?;
            match declarations.as_slice() {
                [only] => *only,
                many => {
                    // This list has the for statement's scope, including the condition and body.
                    let list = self.ast.push_list(alloc, many)?;
                    self.ast.push_compound_stmt(alloc, list, self.through_previous(init_start))?
                }
            }
        } else {
            let expr = self.optional_expression(alloc, T::Semi, depth)?;
            if expr.is_none() {
                expr
            } else {
                self.ast.push_expr_stmt(alloc, expr, self.through_previous(init_start))?
            }
        };
        let cond = self.optional_expression(alloc, T::Semi, depth)?;
        let step = self.optional_expression(alloc, T::RParen, depth)?;
        let body = self.statement(alloc, depth)?;
        self.bindings.truncate(scope);
        Ok(self.ast.push_for_stmt(alloc, init, cond, step, body, self.through_previous(start))?)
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
        self.expect(T::LParen)?;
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
                _ => {}
            }
            self.pos += 1;
        }
        self.expect(T::Semi)?;
        Ok(self.through_previous(start))
    }

    fn statement<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        depth: usize,
    ) -> Result<NodeId, ParseError> {
        check_depth(depth)?;
        let start = self.span();
        if self.kind(0) == T::LBrace {
            return self.compound(alloc, depth);
        }
        if self.eat(T::Semi) {
            return Ok(self.ast.push_empty_stmt(alloc, start)?);
        }
        let child = depth + 1;
        Ok(match self.keyword(0) {
            Some(K::If) => {
                self.pos += 1;
                let cond = self.parenthesized_expression(alloc, child)?;
                let then_stmt = self.statement(alloc, child)?;
                let else_stmt = if self.eat_word(K::Else) {
                    self.statement(alloc, child)?
                } else {
                    NodeId::NONE
                };
                self.ast.push_if_stmt(alloc, cond, then_stmt, else_stmt, self.through_previous(start))?
            }
            Some(K::While) => {
                self.pos += 1;
                let cond = self.parenthesized_expression(alloc, child)?;
                let body = self.statement(alloc, child)?;
                self.ast.push_while_stmt(alloc, cond, body, self.through_previous(start))?
            }
            Some(K::Do) => {
                self.pos += 1;
                let body = self.statement(alloc, child)?;
                if !self.eat_word(K::While) {
                    return Err(self.expected("while after do body"));
                }
                let cond = self.parenthesized_expression(alloc, child)?;
                self.expect(T::Semi)?;
                self.ast.push_do_while_stmt(alloc, body, cond, self.through_previous(start))?
            }
            Some(K::For) => {
                self.pos += 1;
                return self.for_statement(alloc, start, child);
            }
            Some(K::Return) => {
                self.pos += 1;
                let expr = self.optional_expression(alloc, T::Semi, child)?;
                self.ast.push_return_stmt(alloc, expr, self.through_previous(start))?
            }
            Some(word @ (K::Break | K::Continue)) => {
                self.pos += 1;
                self.expect(T::Semi)?;
                let span = self.through_previous(start);
                if word == K::Break {
                    self.ast.push_break_stmt(alloc, span)?
                } else {
                    self.ast.push_continue_stmt(alloc, span)?
                }
            }
            Some(K::Asm) => {
                let span = self.asm(true)?;
                self.ast.push_asm_stmt(alloc, span)?
            }
            _ => {
                let expr = self.expression(alloc, COMMA, child)?;
                self.expect(T::Semi)?;
                self.ast.push_expr_stmt(alloc, expr, self.through_previous(start))?
            }
        })
    }

    fn expression<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        minimum: u8,
        depth: usize,
    ) -> Result<NodeId, ParseError> {
        check_depth(depth)?;
        let start = self.span();
        let mut lhs = self.prefix(alloc, depth)?;
        loop {
            if minimum <= CONDITIONAL && self.eat(T::Question) {
                let yes = self.expression(alloc, COMMA, depth + 1)?;
                self.expect(T::Colon)?;
                let no = self.expression(alloc, CONDITIONAL, depth + 1)?;
                lhs = self.ast.push_ternary(alloc, lhs, yes, no, self.through_previous(start))?;
                continue;
            }
            let Some((op, rank)) = infix(self.kind(0)) else {
                break;
            };
            if rank < minimum {
                break;
            }
            self.pos += 1;
            let rhs_minimum = rank + u8::from(rank != ASSIGNMENT);
            let rhs = self.expression(alloc, rhs_minimum, depth + 1)?;
            lhs = self.ast.push_binary(alloc, op, lhs, rhs, self.through_previous(start))?;
        }
        Ok(lhs)
    }

    fn prefix<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        depth: usize,
    ) -> Result<NodeId, ParseError> {
        check_depth(depth)?;
        let start = self.span();
        if self.eat_word(K::Sizeof) {
            if self.kind(0) == T::LParen && self.starts_type(1) {
                self.pos += 1;
                let ty = self.type_name(alloc, depth + 1)?;
                self.expect(T::RParen)?;
                return Ok(self.ast.push_sizeof_type(alloc, ty, self.through_previous(start))?);
            }
            let expr = self.prefix(alloc, depth + 1)?;
            return Ok(self.ast.push_sizeof_expr(alloc, expr, self.through_previous(start))?);
        }
        if self.kind(0) == T::LParen && self.starts_type(1) {
            self.pos += 1;
            let ty = self.type_name(alloc, depth + 1)?;
            self.expect(T::RParen)?;
            let expr = self.prefix(alloc, depth + 1)?;
            return Ok(self.ast.push_cast(alloc, ty, expr, self.through_previous(start))?);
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
            _ => None,
        };
        if let Some(op) = op {
            self.pos += 1;
            let expr = self.prefix(alloc, depth + 1)?;
            return Ok(self.ast.push_unary(alloc, op, expr, self.through_previous(start))?);
        }
        self.postfix(alloc, depth)
    }

    fn postfix<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        depth: usize,
    ) -> Result<NodeId, ParseError> {
        let start = self.span();
        let mut expr = self.primary(alloc, depth)?;
        loop {
            expr = match self.kind(0) {
                T::LParen => {
                    self.pos += 1;
                    let mut args = LinearGuard::new(
                        UnmanagedVec::new(),
                        |v: UnmanagedVec<'id, NodeId>| v.free(alloc),
                    );
                    if !self.eat(T::RParen) {
                        loop {
                            let arg = self.expression(alloc, ASSIGNMENT, depth + 1)?;
                            args.try_push(alloc, arg)?;
                            if !self.eat(T::Comma) {
                                break;
                            }
                        }
                        self.expect(T::RParen)?;
                    }
                    let list = self.ast.push_list(alloc, args.as_slice())?;
                    self.ast.push_call(alloc, expr, list, self.through_previous(start))?
                }
                T::LBracket => {
                    self.pos += 1;
                    let index = self.expression(alloc, COMMA, depth + 1)?;
                    self.expect(T::RBracket)?;
                    self.ast.push_index(alloc, expr, index, self.through_previous(start))?
                }
                kind @ (T::Dot | T::Arrow) => {
                    self.pos += 1;
                    let member = self.name()?;
                    self.ast.push_member(alloc, expr, member, kind == T::Arrow, self.through_previous(start))?
                }
                kind @ (T::PlusPlus | T::MinusMinus) => {
                    self.pos += 1;
                    let op = if kind == T::PlusPlus { UnaryOp::PostInc } else { UnaryOp::PostDec };
                    self.ast.push_unary(alloc, op, expr, self.through_previous(start))?
                }
                _ => break,
            };
        }
        Ok(expr)
    }

    fn primary<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        depth: usize,
    ) -> Result<NodeId, ParseError> {
        let token = self.token(0).ok_or_else(|| self.expected("expression"))?;
        let span = token.span;
        if token.kind == T::LParen {
            return self.parenthesized_expression(alloc, depth + 1);
        }
        let expr = match token.kind {
            T::Number => {
                let spelling = self.bytes(token);
                let (bits, unsigned) = parse_int_literal(spelling)
                    .ok_or_else(|| self.expected("integer literal"))?;
                let explicit_long = spelling.iter().any(|b| matches!(b, b'l' | b'L'));
                let non_decimal = spelling.first() == Some(&b'0');
                if spelling.iter().any(|b| matches!(b, b'w' | b'W'))
                    || (!unsigned && !non_decimal && bits > i64::MAX as u64)
                {
                    return Err(self.expected("representable C integer literal"));
                }
                let unsigned = unsigned || (!explicit_long && non_decimal
                    && (i32::MAX as u64 + 1..=u32::MAX as u64).contains(&bits));
                let max_narrow = if unsigned { u32::MAX as u64 } else { i32::MAX as u64 };
                let wide = explicit_long || bits > max_narrow;
                // Bit zero remains the sign flag read by Ast::int_lit_value.
                let flags = u16::from(unsigned) | (u16::from(wide) << 1);
                self.ast.push_node(alloc, NodeKind::ExprIntLit, flags, bits as u32, (bits >> 32) as u32, span)?
            }
            kind if kind.is_char_lit() => {
                let value = parse_char_literal(self.bytes(token))
                    .ok_or_else(|| self.expected("character literal"))?;
                self.ast.push_char_lit(alloc, value as u32, span)?
            }
            T::Ident => match self.keyword(0) {
                Some(K::True) => self.ast.push_bool_lit(alloc, true, span)?,
                Some(K::False) => self.ast.push_bool_lit(alloc, false, span)?,
                Some(K::Nullptr) => self.ast.push_nullptr(alloc, span)?,
                None => self.ast.push_ident(alloc, token.sym, span)?,
                _ => return Err(self.expected("expression")),
            },
            _ => return Err(self.expected("expression")),
        };
        self.pos += 1;
        Ok(expr)
    }
}
