use alloc::string::ToString;
use alloc::vec;
use alloc::vec::Vec;

use blaze_zir::ZirFile;

use crate::{AirFunc, Error, Op, Place, StageA, Ty};

#[derive(Clone, Copy)]
struct Token<'a> {
    text: &'a str,
    index: usize,
}

struct Cursor<'a> {
    tokens: Vec<Token<'a>>,
    at: usize,
}

impl<'a> Cursor<'a> {
    fn new(file: &'a ZirFile, start: u32, end: u32) -> Self {
        let view = file.view();
        let mut tokens = Vec::new();
        let mut index = start as usize;
        let end = end as usize;
        while index < end {
            let mut text = view.raw_token_text(index);
            let first = index;
            index += 1;
            if index < end && view.token_ranges[first].end == view.token_ranges[index].start {
                let pair = (text, view.raw_token_text(index));
                if matches!(pair, ("<", "<" | "=") | (">", ">" | "=") | ("=" | "!", "=") | ("-", ">")) {
                    let lo = view.token_ranges[first].start as usize;
                    let hi = view.token_ranges[index].end as usize;
                    text = core::str::from_utf8(&view.strings[lo..hi]).expect("ZIR token text");
                    index += 1;
                }
            }
            if !text.trim().is_empty() && !text.starts_with("//") && !text.starts_with("/*") {
                tokens.push(Token { text, index: first });
            }
        }
        Self { tokens, at: 0 }
    }
    fn peek(&self) -> &str {
        self.tokens.get(self.at).map_or("", |t| t.text)
    }
    fn next_is(&self, n: usize, text: &str) -> bool {
        self.tokens.get(self.at + n).is_some_and(|t| t.text == text)
    }
    fn position(&self) -> usize {
        self.tokens
            .get(self.at)
            .map_or_else(|| self.tokens.last().map_or(0, |t| t.index + 1), |t| t.index)
    }
    fn eat(&mut self, text: &str) -> bool {
        if self.peek() == text {
            self.at += 1;
            true
        } else {
            false
        }
    }
    fn expect(&mut self, text: &'static str) -> Result<(), Error> {
        if self.eat(text) {
            Ok(())
        } else {
            Err(Error::Syntax { token: self.position(), expected: text })
        }
    }
    fn unsupported(&self) -> Error {
        Error::Unsupported { token: self.position(), feature: self.peek().to_string() }
    }
    fn name(&mut self) -> Result<&'a str, Error> {
        let token = *self
            .tokens
            .get(self.at)
            .ok_or(Error::Syntax { token: self.position(), expected: "identifier" })?;
        if !identifier(token.text) {
            return Err(self.unsupported());
        }
        self.at += 1;
        Ok(token.text)
    }
    fn ty(&mut self) -> Result<Ty, Error> {
        let ty = match self.peek() {
            "i64" => Ty::I64,
            "u64" => Ty::U64,
            "usize" if usize::BITS == 64 => Ty::U64,
            "bool" => Ty::Bool,
            "(" if self.next_is(1, ")") => {
                self.at += 2;
                return Ok(Ty::Unit);
            }
            "&" => {
                self.at += 1;
                let mutable = self.eat("mut");
                self.expect("i64")?;
                return Ok(if mutable { Ty::MutRef } else { Ty::SharedRef });
            }
            _ => return Err(self.unsupported()),
        };
        self.at += 1;
        Ok(ty)
    }
}

fn identifier(text: &str) -> bool {
    let text = text.strip_prefix("r#").unwrap_or(text);
    let mut chars = text.chars();
    chars.next().is_some_and(|c| c == '_' || c.is_alphabetic())
        && chars.all(|c| c == '_' || c.is_alphanumeric())
        && !matches!(
            text,
            "fn" | "let"
                | "if"
                | "else"
                | "while"
                | "loop"
                | "match"
                | "return"
                | "break"
                | "continue"
                | "move"
                | "async"
                | "unsafe"
                | "mut"
                | "true"
                | "false"
        )
}

#[derive(Clone)]
struct Binding<'a> {
    name: &'a str,
    place: u32,
}

struct Compiler<'a> {
    cursor: Cursor<'a>,
    air: AirFunc<StageA>,
    bindings: Vec<Binding<'a>>,
    scopes: Vec<usize>,
    terminated: bool,
}

/// Compile one function directly from its ZIR token ranges. This rung admits
/// scalar i64/bool functions, lexical locals, control flow, and local borrows.
/// It refuses resolution-dependent calls, generics, macros, and other types.
pub fn compile(file: &ZirFile, item: usize) -> Result<AirFunc<StageA>, Error> {
    if item >= file.item_kind.len() {
        return Err(Error::InvalidItem(item));
    }
    // These are token ranges, while item_sig_range/item_body_range address the
    // structural instruction plane. Never use an instruction ID as a token ID.
    let sig = *file.item_sig_tokens.get(item).ok_or(Error::InvalidItem(item))?;
    let all = *file.item_tokens.get(item).ok_or(Error::InvalidItem(item))?;
    let body = *file.item_body_range.get(item).ok_or(Error::InvalidItem(item))?;
    if body.start == body.end {
        return Err(Error::InvalidItem(item));
    }
    let mut cursor = Cursor::new(file, sig.start, sig.end);
    // Inert attributes do not affect the scalar semantics. Other attributes
    // require expansion/resolution and cannot be silently ignored here.
    while cursor.eat("#") {
        cursor.expect("[")?;
        if !matches!(cursor.peek(), "inline" | "allow" | "warn" | "deny" | "doc") {
            return Err(cursor.unsupported());
        }
        let mut depth = 1;
        while depth != 0 {
            match cursor.peek() {
                "[" => depth += 1,
                "]" => depth -= 1,
                "" => return Err(cursor.unsupported()),
                _ => (),
            }
            cursor.at += 1;
        }
    }
    if cursor.eat("pub") && cursor.eat("(") {
        while cursor.peek() != ")" && !cursor.peek().is_empty() {
            cursor.at += 1;
        }
        cursor.expect(")")?;
    }
    cursor.eat("const");
    cursor.expect("fn")?;
    cursor.name()?;
    cursor.expect("(")?;
    let mut params = Vec::new();
    let mut names = Vec::new();
    while cursor.peek() != ")" {
        let mutable = cursor.eat("mut");
        let name = cursor.name()?;
        if names.iter().any(|(old, _)| *old == name) {
            return Err(Error::DuplicateName { token: cursor.position() });
        }
        cursor.expect(":")?;
        let ty = cursor.ty()?;
        if matches!(ty, Ty::Unit | Ty::SharedRef | Ty::MutRef) {
            return Err(cursor.unsupported());
        }
        names.push((name, mutable));
        params.push(ty);
        if !cursor.eat(",") {
            break;
        }
    }
    cursor.expect(")")?;
    let return_ty = if cursor.eat("->") || (cursor.eat("-") && cursor.eat(">")) {
        cursor.ty()?
    } else {
        Ty::Unit
    };
    if !cursor.peek().is_empty() && cursor.peek() != "{" {
        return Err(cursor.unsupported());
    }
    let mut compiler = Compiler {
        cursor: Cursor::new(file, sig.end, all.end),
        air: AirFunc::new(params, return_ty),
        bindings: Vec::new(),
        scopes: vec![0],
        terminated: false,
    };
    // A ZIR signature range may include its opening brace; take the body range
    // from the item token stream if that brace was already consumed.
    if compiler.cursor.peek() != "{" {
        let tokens = Cursor::new(file, all.start, all.end);
        let at =
            tokens.tokens.iter().position(|t| t.text == "{").ok_or(Error::InvalidItem(item))?;
        compiler.cursor = Cursor { tokens: tokens.tokens, at };
    }
    for (index, (name, mutable)) in names.into_iter().enumerate() {
        let ty = compiler.air.params[index];
        let place = compiler.place(ty, mutable, None);
        let value = compiler.emit(Op::Param, ty, &[index as u32]);
        compiler.emit(Op::StorePlace, Ty::Unit, &[place, value]);
        compiler.bindings.push(Binding { name, place });
    }
    let value = compiler.block()?;
    if !compiler.terminated {
        if compiler.air.tys[value as usize] != return_ty {
            return Err(Error::Type { inst: value as usize });
        }
        compiler.cleanup(0);
        compiler.emit(Op::Return, Ty::Unit, &[value]);
    }
    if !compiler.cursor.peek().is_empty() {
        return Err(compiler.cursor.unsupported());
    }
    Ok(compiler.air)
}

impl<'a> Compiler<'a> {
    fn emit(&mut self, op: Op, ty: Ty, args: &[u32]) -> u32 {
        let i = self.air.push(op, ty, args);
        self.air.locs[i as usize] = self.cursor.position() as u32;
        if op.terminator() {
            self.terminated = true;
        }
        i
    }
    fn constant(&mut self, value: i64, ty: Ty) -> u32 {
        let bits = value as u64;
        self.emit(Op::Const, ty, &[bits as u32, (bits >> 32) as u32])
    }
    fn place(&mut self, ty: Ty, mutable: bool, drop_id: Option<u32>) -> u32 {
        let place = self.air.places.len() as u32;
        self.air.places.push(Place { ty, mutable, drop_id });
        self.emit(Op::StorageLive, Ty::Unit, &[place]);
        place
    }
    fn lookup(&self, name: &str) -> Result<u32, Error> {
        self.bindings.iter().rev().find(|b| b.name == name).map(|b| b.place).ok_or_else(|| {
            Error::UnknownName { token: self.cursor.position(), name: name.to_string() }
        })
    }
    fn cleanup(&mut self, from: usize) {
        let places: Vec<_> = self.bindings[from..].iter().rev().map(|b| b.place).collect();
        for place in places {
            self.emit(Op::DropPlace, Ty::Unit, &[place]);
            self.emit(Op::StorageDead, Ty::Unit, &[place]);
        }
    }
    fn start_block(&mut self) -> u32 {
        let start = self.air.ops.len() as u32;
        if self.air.block_starts.last() != Some(&start) {
            self.air.block_starts.push(start);
            self.air.block_kinds.push(0);
        }
        self.terminated = false;
        start
    }
    fn patch(&mut self, inst: u32, arg: usize, value: u32) {
        let offset = self.air.data[inst as usize] as usize;
        self.air.extra[offset + arg] = value;
    }
    fn block(&mut self) -> Result<u32, Error> {
        self.cursor.expect("{")?;
        let scope = self.bindings.len();
        self.scopes.push(scope);
        let mut value = self.constant(0, Ty::Unit);
        while self.cursor.peek() != "}" {
            if self.cursor.peek().is_empty() {
                return Err(Error::Syntax { token: self.cursor.position(), expected: "}" });
            }
            // Unreachable source still requires parsing/type checking; this rung
            // explicitly rejects it instead of manufacturing executable blocks.
            if self.terminated {
                return Err(self.cursor.unsupported());
            }
            if self.cursor.eat(";") {
                continue;
            }
            if self.cursor.eat("let") {
                self.let_binding()?;
                value = self.constant(0, Ty::Unit);
                continue;
            }
            if self.cursor.eat("return") {
                let ret = if matches!(self.cursor.peek(), ";" | "}") {
                    self.constant(0, Ty::Unit)
                } else {
                    self.expression(0)?
                };
                if self.air.tys[ret as usize] != self.air.return_ty {
                    return Err(Error::Type { inst: ret as usize });
                }
                self.cleanup(0);
                self.emit(Op::Return, Ty::Unit, &[ret]);
                self.cursor.eat(";");
                value = ret;
                continue;
            }
            if self.cursor.eat("while") {
                self.while_loop()?;
                value = self.constant(0, Ty::Unit);
                continue;
            }
            if identifier(self.cursor.peek()) && self.cursor.next_is(1, "=") {
                let name = self.cursor.name()?;
                let place = self.lookup(name)?;
                self.cursor.expect("=")?;
                let rhs = self.expression(0)?;
                self.emit(Op::StorePlace, Ty::Unit, &[place, rhs]);
                self.cursor.expect(";")?;
                value = self.constant(0, Ty::Unit);
                continue;
            }
            if self.cursor.peek() == "*" && self.cursor.next_is(2, "=") {
                self.cursor.at += 1;
                let name = self.cursor.name()?;
                let place = self.lookup(name)?;
                let reference =
                    self.emit(Op::LoadPlace, self.air.places[place as usize].ty, &[place]);
                self.cursor.expect("=")?;
                let rhs = self.expression(0)?;
                self.emit(Op::Write, Ty::Unit, &[reference, rhs]);
                self.cursor.expect(";")?;
                value = self.constant(0, Ty::Unit);
                continue;
            }
            let block_like = matches!(self.cursor.peek(), "if" | "{");
            value = self.expression(0)?;
            if self.cursor.eat(";") {
                if !self.terminated {
                    value = self.constant(0, Ty::Unit);
                }
            } else if self.cursor.peek() != "}" {
                if !block_like {
                    return Err(Error::Syntax { token: self.cursor.position(), expected: ";" });
                }
            }
        }
        self.cursor.expect("}")?;
        if !self.terminated {
            self.cleanup(scope);
        }
        self.bindings.truncate(scope);
        self.scopes.pop();
        Ok(value)
    }
    fn let_binding(&mut self) -> Result<(), Error> {
        let mutable = self.cursor.eat("mut");
        let name = self.cursor.name()?;
        let declared = if self.cursor.eat(":") { Some(self.cursor.ty()?) } else { None };
        let rhs = if self.cursor.eat("=") { Some(self.expression(0)?) } else { None };
        let ty =
            declared.or_else(|| rhs.map(|v| self.air.tys[v as usize])).ok_or(Error::Syntax {
                token: self.cursor.position(),
                expected: "type or initializer",
            })?;
        if let Some(value) = rhs {
            if self.air.tys[value as usize] != ty {
                return Err(Error::Type { inst: value as usize });
            }
        }
        let place = self.place(ty, mutable, None);
        if let Some(value) = rhs {
            self.emit(Op::StorePlace, Ty::Unit, &[place, value]);
        }
        self.bindings.push(Binding { name, place });
        self.cursor.expect(";")
    }
    fn expression(&mut self, min: u8) -> Result<u32, Error> {
        let mut lhs = self.prefix()?;
        loop {
            let Some((op, precedence)) = operator(self.cursor.peek()) else {
                break;
            };
            if precedence < min {
                break;
            }
            self.cursor.at += 1;
            let rhs = self.expression(precedence + 1)?;
            let ty = if matches!(op, Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge) {
                Ty::Bool
            } else {
                self.air.tys[lhs as usize]
            };
            lhs = self.emit(op, ty, &[lhs, rhs]);
        }
        Ok(lhs)
    }
    fn prefix(&mut self) -> Result<u32, Error> {
        if self.cursor.eat("(") {
            if self.cursor.eat(")") {
                return Ok(self.constant(0, Ty::Unit));
            }
            let value = self.expression(0)?;
            self.cursor.expect(")")?;
            return Ok(value);
        }
        if self.cursor.eat("-") {
            // The magnitude of MIN is not representable as a positive i64.
            if self.cursor.peek().replace('_', "").trim_end_matches("i64") == "9223372036854775808"
            {
                self.cursor.at += 1;
                return Ok(self.constant(i64::MIN, Ty::I64));
            }
            let value = self.expression(12)?;
            return Ok(self.emit(Op::Neg, Ty::I64, &[value]));
        }
        if self.cursor.eat("!") {
            let value = self.expression(12)?;
            return Ok(self.emit(Op::Not, self.air.tys[value as usize], &[value]));
        }
        if self.cursor.eat("&") {
            let mutable = self.cursor.eat("mut");
            let name = self.cursor.name()?;
            let place = self.lookup(name)?;
            return Ok(self.emit(
                Op::BorrowPlace,
                if mutable { Ty::MutRef } else { Ty::SharedRef },
                &[place],
            ));
        }
        if self.cursor.eat("*") {
            if identifier(self.cursor.peek()) {
                let name = self.cursor.name()?;
                let place = self.lookup(name)?;
                let reference =
                    self.emit(Op::LoadPlace, self.air.places[place as usize].ty, &[place]);
                return Ok(self.emit(Op::Read, Ty::I64, &[reference]));
            }
            let reference = self.expression(12)?;
            return Ok(self.emit(Op::Read, Ty::I64, &[reference]));
        }
        if self.cursor.eat("true") {
            return Ok(self.constant(1, Ty::Bool));
        }
        if self.cursor.eat("false") {
            return Ok(self.constant(0, Ty::Bool));
        }
        if self.cursor.eat("if") {
            return self.if_expression();
        }
        if self.cursor.peek() == "{" {
            return self.block();
        }
        if self.cursor.peek() == "drop" && self.cursor.next_is(1, "(") {
            self.cursor.at += 2;
            let name = self.cursor.name()?;
            let place = self.lookup(name)?;
            self.cursor.expect(")")?;
            if self.air.places[place as usize].ty == Ty::MutRef {
                self.emit(Op::MovePlace, Ty::MutRef, &[place]);
            } else {
                self.emit(Op::LoadPlace, self.air.places[place as usize].ty, &[place]);
            }
            return Ok(self.constant(0, Ty::Unit));
        }
        if self.cursor.peek().starts_with(|c: char| c.is_ascii_digit()) {
            let text = self.cursor.peek().replace('_', "");
            let (text, ty) = if let Some(text) = text.strip_suffix("i64") {
                (text, Ty::I64)
            } else if let Some(text) = text.strip_suffix("u64") {
                (text, Ty::U64)
            } else {
                (text.as_str(), if self.air.return_ty == Ty::U64 { Ty::U64 } else { Ty::I64 })
            };
            let parsed = if let Some(s) = text.strip_prefix("0x") {
                i64::from_str_radix(s, 16)
            } else if let Some(s) = text.strip_prefix("0b") {
                i64::from_str_radix(s, 2)
            } else if let Some(s) = text.strip_prefix("0o") {
                i64::from_str_radix(s, 8)
            } else {
                text.parse::<i64>()
            };
            let value = parsed.map_err(|_| self.cursor.unsupported())?;
            self.cursor.at += 1;
            return Ok(self.constant(value, ty));
        }
        if identifier(self.cursor.peek()) {
            let name = self.cursor.name()?;
            if matches!(self.cursor.peek(), "(" | "::" | "." | "!") {
                return Err(self.cursor.unsupported());
            }
            let place = self.lookup(name)?;
            let ty = self.air.places[place as usize].ty;
            return Ok(self.emit(
                if ty == Ty::MutRef { Op::MovePlace } else { Op::LoadPlace },
                ty,
                &[place],
            ));
        }
        Err(self.cursor.unsupported())
    }
    fn if_expression(&mut self) -> Result<u32, Error> {
        let condition = self.expression(0)?;
        if self.air.tys[condition as usize] != Ty::Bool {
            return Err(Error::Type { inst: condition as usize });
        }
        // The merge slot is scoped to the expression, with branch-local stores.
        // Its type is patched after the first returning branch is known.
        let slot = self.place(Ty::Unit, true, None);
        let branch = self.emit(Op::Branch, Ty::Unit, &[condition, 0, 0]);
        let yes = self.start_block();
        let yes_value = self.block()?;
        let yes_returns = self.terminated;
        let mut yes_jump = None;
        if !yes_returns {
            self.emit(Op::StorePlace, Ty::Unit, &[slot, yes_value]);
            yes_jump = Some(self.emit(Op::Jump, Ty::Unit, &[0]));
        }
        let no = self.start_block();
        let no_value = if self.cursor.eat("else") {
            if self.cursor.eat("if") { self.if_expression()? } else { self.block()? }
        } else {
            self.constant(0, Ty::Unit)
        };
        let no_returns = self.terminated;
        let ty = if !yes_returns {
            self.air.tys[yes_value as usize]
        } else {
            self.air.tys[no_value as usize]
        };
        self.air.places[slot as usize].ty = ty;
        if !no_returns {
            if self.air.tys[no_value as usize] != ty {
                return Err(Error::Type { inst: no_value as usize });
            }
            self.emit(Op::StorePlace, Ty::Unit, &[slot, no_value]);
        }
        let no_jump = if !no_returns { Some(self.emit(Op::Jump, Ty::Unit, &[0])) } else { None };
        self.patch(branch, 1, yes);
        self.patch(branch, 2, no);
        if yes_returns && no_returns {
            self.terminated = true;
            return Ok(no_value);
        }
        let merge = self.start_block();
        if let Some(jump) = yes_jump {
            self.patch(jump, 0, merge);
        }
        if let Some(jump) = no_jump {
            self.patch(jump, 0, merge);
        }
        let value = self.emit(Op::LoadPlace, ty, &[slot]);
        self.emit(Op::StorageDead, Ty::Unit, &[slot]);
        Ok(value)
    }
    fn while_loop(&mut self) -> Result<(), Error> {
        let entry = self.emit(Op::Jump, Ty::Unit, &[0]);
        let head = self.start_block();
        self.patch(entry, 0, head);
        let condition = self.expression(0)?;
        if self.air.tys[condition as usize] != Ty::Bool {
            return Err(Error::Type { inst: condition as usize });
        }
        let branch = self.emit(Op::Branch, Ty::Unit, &[condition, 0, 0]);
        let body = self.start_block();
        let value = self.block()?;
        if !self.terminated {
            if self.air.tys[value as usize] != Ty::Unit {
                return Err(Error::Type { inst: value as usize });
            }
            self.emit(Op::Jump, Ty::Unit, &[head]);
        }
        let exit = self.start_block();
        self.patch(branch, 1, body);
        self.patch(branch, 2, exit);
        Ok(())
    }
}

fn operator(text: &str) -> Option<(Op, u8)> {
    Some(match text {
        "|" => (Op::BitOr, 3),
        "^" => (Op::BitXor, 4),
        "&" => (Op::BitAnd, 5),
        "==" => (Op::Eq, 6),
        "!=" => (Op::Ne, 6),
        "<" => (Op::Lt, 6),
        "<=" => (Op::Le, 6),
        ">" => (Op::Gt, 6),
        ">=" => (Op::Ge, 6),
        "<<" => (Op::Shl, 7),
        ">>" => (Op::Shr, 7),
        "+" => (Op::Add, 8),
        "-" => (Op::Sub, 8),
        "*" => (Op::Mul, 9),
        "/" => (Op::Div, 9),
        "%" => (Op::Rem, 9),
        _ => return None,
    })
}
