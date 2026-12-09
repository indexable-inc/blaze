#[cfg(test)]
use blaze_own::Heap;
use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_zir::{ItemKind, ZirFile};

use crate::{AirFunc, Error, Op, Place, StageA, Ty};

mod calls;
mod closures;
mod matching;
mod methods;

fn guard<'a, T: DropWith<Alloc<'a>>>(
    #[blaze::consumes] value: T,
    alloc: Alloc<'a>,
) -> LinearGuard<T, impl FnOnce(T) + 'a> {
    LinearGuard::new(value, move |value: T| value.drop_with(alloc))
}

fn numeric_token(text: &str) -> String using alloc: Alloc<'_> {
    let mut result = String::with_capacity(text.len());
    for ch in text.chars().filter(|&ch| ch != '_') {
        result.push(ch);
    }
    result
}

impl Ty {
    fn moves_from_place(self) -> bool {
        matches!(self, Self::MutRef | Self::MutSlice | Self::Newtype(_) | Self::MutNewtypeRef(_))
    }
}

#[derive(Clone, Copy)]
struct Token<'a> {
    text: &'a str,
    index: usize,
}

struct Cursor<'a> {
    tokens: Vec<Token<'a>>,
    at: usize,
}

impl DropWith<Alloc<'_>> for Cursor<'_> {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.tokens.drop_with(alloc);
    }
}

impl<'a> Cursor<'a> {
    fn new(file: &'a ZirFile, start: u32, end: u32) -> Self using alloc: Alloc<'_> {
        let view = file.view();
        let mut tokens = guard(Vec::new(), alloc);
        let mut index = start as usize;
        let end = end as usize;
        while index < end {
            let mut text = view.raw_token_text(index);
            let first = index;
            index += 1;
            if index < end && view.token_ranges[first].end == view.token_ranges[index].start {
                let pair = (text, view.raw_token_text(index));
                if matches!(pair, ("<", "<" | "=") | (">", ">" | "=") | ("=" | "!", "=") | ("-" | "=", ">") | (".", ".") | (":", ":")) {
                    if pair == (".", ".") && index + 1 < end
                        && view.token_ranges[index].end == view.token_ranges[index + 1].start
                        && view.raw_token_text(index + 1) == "="
                    {
                        index += 1;
                    }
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
        Self { tokens: LinearGuard::dismiss(tokens), at: 0 }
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
    fn unsupported(&self) -> Error using alloc: Alloc<'_> {
        Error::Unsupported { token: self.position(), feature: String::from_str(self.peek()) }
    }
    fn name(&mut self) -> Result<&'a str, Error> using alloc: Alloc<'_> {
        let token = *self
            .tokens
            .get(self.at)
            .ok_or_else(|| Error::Syntax { token: self.position(), expected: "identifier" })?;
        if !identifier(token.text) {
            return Err(self.unsupported());
        }
        self.at += 1;
        Ok(token.text)
    }
    fn ty(&mut self, enums: &matching::Enums<'a>) -> Result<Ty, Error> using alloc: Alloc<'_> {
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
                if self.eat("[") {
                    self.expect("i64")?;
                    self.expect("]")?;
                    return Ok(if mutable { Ty::MutSlice } else { Ty::Slice });
                }
                self.expect("i64")?;
                return Ok(if mutable { Ty::MutRef } else { Ty::SharedRef });
            }
            "[" => {
                self.at += 1;
                self.expect("i64")?;
                self.expect(";")?;
                let count = self.count()?;
                self.expect("]")?;
                return Ok(Ty::Array(count));
            }
            "*" => {
                self.at += 1;
                let mutable = self.eat("mut");
                if !mutable { self.expect("const")?; }
                self.expect("i64")?;
                return Ok(if mutable { Ty::RawMut } else { Ty::RawConst });
            }
            _ => return enums.parse_type(self),
        };
        self.at += 1;
        Ok(ty)
    }

    fn count(&mut self) -> Result<u32, Error> using alloc: Alloc<'_> {
        let text = guard(numeric_token(self.peek()), alloc);
        let text = text.strip_suffix("usize").or_else(|| text.strip_suffix("u64")).unwrap_or(&text);
        let count = if let Some(text) = text.strip_prefix("0x") {
            u32::from_str_radix(text, 16)
        } else if let Some(text) = text.strip_prefix("0b") {
            u32::from_str_radix(text, 2)
        } else if let Some(text) = text.strip_prefix("0o") {
            u32::from_str_radix(text, 8)
        } else { text.parse::<u32>() }.map_err(|_| self.unsupported())?;
        self.at += 1;
        Ok(count)
    }

    fn indexed_assignment(&self) -> bool {
        if !identifier(self.peek()) || !self.next_is(1, "[") { return false; }
        let mut depth = 0;
        for at in self.at + 1..self.tokens.len() {
            match self.tokens[at].text {
                "[" => depth += 1,
                "]" => {
                    depth -= 1;
                    if depth == 0 { return self.tokens.get(at + 1).is_some_and(|t| t.text == "="); }
                }
                _ => (),
            }
        }
        false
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

#[derive(Clone, Copy)]
struct Parameter<'a> {
    name: &'a str,
    mutable: bool,
    ty: Ty,
}

struct Signature<'a> {
    params: Vec<Parameter<'a>>,
    ordinary: usize,
    return_ty: Ty,
    body: Cursor<'a>,
}

impl DropWith<Alloc<'_>> for Signature<'_> {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.params.drop_with(alloc);
        self.body.drop_with(alloc);
    }
}

struct Frame {
    item: usize,
    method: Option<methods::MethodContext>,
    bindings: usize,
    return_ty: Ty,
    return_slot: Option<u32>,
    exits: Vec<u32>,
}

impl DropWith<Alloc<'_>> for Frame {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.exits.drop_with(alloc);
    }
}

struct LoopScope {
    frame_depth: usize,
    bindings: usize,
    unsafe_depth: u32,
    breaks: Vec<u32>,
    continues: Vec<u32>,
}

impl DropWith<Alloc<'_>> for LoopScope {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.breaks.drop_with(alloc);
        self.continues.drop_with(alloc);
    }
}

struct Compiler<'a, 'air> {
    file: &'a ZirFile,
    enums: &'air matching::Enums<'a>,
    cursor: Cursor<'a>,
    air: &'air mut AirFunc<StageA>,
    bindings: Vec<Binding<'a>>,
    terminated: bool,
    unsafe_depth: u32,
    literal_hint: Option<Ty>,
    frames: Vec<Frame>,
    loops: Vec<LoopScope>,
    closures: Vec<closures::Closure<'a>>,
    active_closures: Vec<(usize, usize)>,
}

impl DropWith<Alloc<'_>> for Compiler<'_, '_> {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.cursor.drop_with(alloc);
        self.bindings.drop_with(alloc);
        self.frames.drop_with_alloc_elems(alloc);
        self.loops.drop_with_alloc_elems(alloc);
        self.closures.drop_with_alloc_elems(alloc);
        self.active_closures.drop_with(alloc);
    }
}

fn signature<'a>(
    file: &'a ZirFile,
    enums: &matching::Enums<'a>,
    item: usize,
    receiver: Option<Ty>,
) -> Result<Signature<'a>, Error> using alloc: Alloc<'_> {
    if file.item_kind.get(item) != Some(&(ItemKind::Fn as u8)) {
        return Err(Error::InvalidItem(item));
    }
    // These are token ranges, while item_sig_range/item_body_range address the
    // structural instruction plane. Never use an instruction ID as a token ID.
    let sig = *file.item_sig_tokens.get(item).ok_or_else(|| Error::InvalidItem(item))?;
    let all = *file.item_tokens.get(item).ok_or_else(|| Error::InvalidItem(item))?;
    let body = *file.item_body_range.get(item).ok_or_else(|| Error::InvalidItem(item))?;
    if body.start == body.end && receiver.is_none() {
        return Err(Error::InvalidItem(item));
    }
    let mut cursor = guard(Cursor::new(file, sig.start, all.end), alloc);
    // Inert attributes do not affect the scalar semantics. Other attributes
    // require expansion/resolution and cannot be silently ignored here.
    while cursor.eat("#") {
        cursor.expect("[")?;
        let pure = cursor.peek() == "blaze"
            && cursor.next_is(1, "::") && cursor.next_is(2, "pure")
            && cursor.next_is(3, "]");
        if !pure && !matches!(cursor.peek(), "inline" | "allow" | "warn" | "deny" | "doc") {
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
    let mut params = guard(Vec::new(), alloc);
    let scope = methods::namespace(file, item);
    if let Some(Ty::Newtype(id)) = receiver {
        let borrowed = cursor.peek() == "&";
        let has_mut = cursor.next_is(usize::from(borrowed), "mut");
        if cursor.next_is(usize::from(borrowed) + usize::from(has_mut), "self") {
            cursor.at += usize::from(borrowed) + usize::from(has_mut) + 1;
            let ty = match (borrowed, has_mut) {
                (true, true) => Ty::MutNewtypeRef(id),
                (true, false) => Ty::SharedNewtypeRef(id),
                (false, _) => Ty::Newtype(id),
            };
            params.push(Parameter { name: "self", mutable: has_mut && !borrowed, ty });
            if cursor.peek() != ")" { cursor.expect(",")?; }
        }
    }
    while cursor.peek() != ")" {
        let mutable = cursor.eat("mut");
        let name = cursor.name()?;
        if params.iter().any(|old: &Parameter<'_>| old.name == name) {
            return Err(Error::DuplicateName { token: cursor.position() });
        }
        cursor.expect(":")?;
        let ty = methods::type_in_scope(&mut cursor, enums, file, scope, receiver)?;
        if !matches!(ty, Ty::I64 | Ty::U64 | Ty::Bool | Ty::Enum(_) | Ty::Newtype(_)) {
            return Err(cursor.unsupported());
        }
        params.push(Parameter { name, mutable, ty });
        if !cursor.eat(",") {
            break;
        }
    }
    cursor.expect(")")?;
    let mut signature = guard(Signature {
        ordinary: params.len(),
        params: LinearGuard::dismiss(params),
        return_ty: Ty::Unit,
        body: LinearGuard::dismiss(cursor),
    }, alloc);
    let leading_using = signature.body.eat("using");
    if leading_using {
        signature.capability_params(file)?;
    }
    if signature.body.eat("->") || (signature.body.eat("-") && signature.body.eat(">")) {
        signature.return_ty = methods::type_in_scope(&mut signature.body, enums, file, scope, receiver)?;
    }
    if !leading_using && signature.body.eat("using") {
        signature.capability_params(file)?;
    }
    if signature.body.peek() != "{" && !(receiver.is_some() && signature.body.peek() == ";") {
        return Err(signature.body.unsupported());
    }
    Ok(LinearGuard::dismiss(signature))
}

impl Signature<'_> {
    fn capability_params(&mut self, file: &ZirFile) -> Result<(), Error> using alloc: Alloc<'_> {
        let cursor = &mut self.body;
        let closing = if cursor.eat("{") { Some("}") } else if cursor.eat("(") { Some(")") } else { None };
        while closing != Some(cursor.peek()) {
            let name = cursor.name()?;
            if self.params.iter().any(|old| old.name == name) {
                return Err(Error::DuplicateName { token: cursor.position() });
            }
            cursor.expect(":")?;
            let type_name = cursor.name()?;
            let item = (0..file.item_count()).find(|&i| {
                file.item_kind[i] == ItemKind::Struct as u8 && file.item_name_text(i) == type_name
            }).ok_or_else(|| Error::UnknownName { token: cursor.position(), name: String::from_str(type_name) })?;
            self.params.push(Parameter { name, mutable: false, ty: Ty::Capability(item as u32) });
            if !cursor.eat(",") {
                break;
            }
        }
        if let Some(closing) = closing {
            cursor.expect(closing)?;
        }
        Ok(())
    }
}

/// Compile one function directly from its ZIR token ranges.
pub fn compile(file: &ZirFile, item: usize) -> Result<AirFunc<StageA>, Error> using alloc: Alloc<'_> {
    let enums = guard(matching::Enums::new(file), alloc);
    let Signature { params, return_ty, body, .. } = signature(file, &enums, item, None)?;
    let params = guard(params, alloc);
    let cursor = guard(body, alloc);
    let mut param_tys = guard(Vec::with_capacity(params.len()), alloc);
    param_tys.extend_from_iter(params.iter().map(|param| param.ty));
    let mut air = guard(AirFunc::new(&param_tys, return_ty), alloc);
    compile_body(file, &enums, item, return_ty, &params, LinearGuard::dismiss(cursor), &mut air)?;
    Ok(LinearGuard::dismiss(air))
}

fn compile_body<'a>(
    file: &'a ZirFile,
    enums: &matching::Enums<'a>,
    item: usize,
    return_ty: Ty,
    params: &[Parameter<'a>],
    #[blaze::consumes] cursor: Cursor<'a>,
    air: &mut AirFunc<StageA>,
) -> Result<(), Error> using alloc: Alloc<'_> {
    let mut compiler = LinearGuard::new(
        Compiler {
            file,
            enums,
            cursor,
            air,
            bindings: Vec::new(),
            terminated: false,
            unsafe_depth: 0,
            literal_hint: None,
            frames: Vec::new(),
            loops: Vec::new(),
            closures: Vec::new(),
            active_closures: Vec::new(),
        },
        |compiler: Compiler<'a, '_>| compiler.drop_with(alloc),
    );
    compiler.frames.push(Frame {
        item,
        method: None,
        bindings: 0,
        return_ty,
        return_slot: None,
        exits: Vec::new(),
    });
    compiler.air.metadata = file.item_metadata(item);
    for (index, &param) in params.iter().enumerate() {
        let value = compiler.emit(Op::Param, param.ty, &[index as u32]);
        compiler.bind(param, value);
    }
    let value = compiler.block()?;
    if !compiler.terminated {
        compiler.return_value(value)?;
    }
    if !compiler.cursor.peek().is_empty() {
        return Err(compiler.cursor.unsupported());
    }
    Ok(())
}

impl<'a> Compiler<'a, '_> {
    fn emit(&mut self, op: Op, ty: Ty, args: &[u32]) -> u32 using alloc: Alloc<'_> {
        let i = self.air.push(op, ty, args);
        self.air.locs[i as usize] = self.cursor.position() as u32;
        if op.terminator() {
            self.terminated = true;
        }
        i
    }
    fn constant(&mut self, value: i64, ty: Ty) -> u32 using alloc: Alloc<'_> {
        let bits = value as u64;
        self.emit(Op::Const, ty, &[bits as u32, (bits >> 32) as u32])
    }
    fn place(&mut self, ty: Ty, mutable: bool, drop_id: Option<u32>) -> u32 using alloc: Alloc<'_> {
        let place = self.air.places.len() as u32;
        self.air.places.push(Place { ty, mutable, drop_id });
        self.emit(Op::StorageLive, Ty::Unit, &[place]);
        place
    }
    fn find_binding(&self, name: &str) -> Option<u32> {
        self.bindings[self.frame().bindings..].iter().rev()
            .find(|b| b.name == name)
            .map(|b| b.place)
            .or_else(|| self.capture_place(name))
    }
    fn lookup(&self, name: &str) -> Result<u32, Error> using alloc: Alloc<'_> {
        self.find_binding(name).ok_or_else(|| Error::UnknownName {
            token: self.cursor.position(),
            name: String::from_str(name),
        })
    }
    fn bind(&mut self, parameter: Parameter<'a>, value: u32) using alloc: Alloc<'_> {
        let place = self.place(parameter.ty, parameter.mutable, None);
        self.emit(Op::StorePlace, Ty::Unit, &[place, value]);
        self.bindings.push(Binding { name: parameter.name, place });
    }

    fn frame(&self) -> &Frame {
        self.frames.last().expect("function frame")
    }

    fn return_value(&mut self, value: u32) -> Result<(), Error> using alloc: Alloc<'_> {
        let Frame { bindings, return_ty, return_slot, .. } = *self.frame();
        if self.air.tys[value as usize] != return_ty {
            return Err(Error::Type { inst: value as usize });
        }
        self.cleanup(bindings);
        for _ in 0..self.unsafe_depth {
            self.emit(Op::UnsafeExit, Ty::Unit, &[]);
        }
        if let Some(slot) = return_slot {
            self.emit(Op::StorePlace, Ty::Unit, &[slot, value]);
            let jump = self.emit(Op::Jump, Ty::Unit, &[0]);
            let frame = self.frames.len() - 1;
            self.frames[frame].exits.push(jump);
        } else {
            self.emit(Op::Return, Ty::Unit, &[value]);
        }
        Ok(())
    }

    fn question_mark(&mut self, value: u32) -> Result<u32, Error> using alloc: Alloc<'_> {
        self.check_closure_return()?;
        let ty = self.air.tys[value as usize];
        let Some((tag, payload)) = self.enums.try_spec(ty) else {
            return Err(self.cursor.unsupported());
        };
        let output = self.frame().return_ty;
        let residual = if ty == output { None } else {
            Some(self.enums.residual(ty, output).ok_or_else(|| Error::Type { inst: value as usize })?)
        };
        let discr = self.emit(Op::Discriminant, Ty::I64, &[value]);
        let tag = self.constant(i64::from(tag), Ty::I64);
        let success = self.emit(Op::Eq, Ty::Bool, &[discr, tag]);
        let branch = self.emit(Op::Branch, Ty::Unit, &[success, 0, 0]);

        let failure = self.start_block();
        self.patch(branch, 2, failure);
        let failure = if let Some((_, tag, payload)) = residual {
            let result = self.emit(Op::EnumStart, output, &[tag]);
            if let Some(payload) = payload {
                let error = self.emit(Op::Payload, payload, &[value, 0]);
                self.emit(Op::EnumAppend, output, &[result, error])
            } else {
                result
            }
        } else {
            value
        };
        self.return_value(failure)?;

        let continuation = self.start_block();
        self.patch(branch, 1, continuation);
        Ok(self.emit(Op::Payload, payload, &[value, 0]))
    }
    fn cleanup(&mut self, from: usize) using alloc: Alloc<'_> {
        for binding in (from..self.bindings.len()).rev() {
            let place = self.bindings[binding].place;
            self.emit(Op::DropPlace, Ty::Unit, &[place]);
            self.emit(Op::StorageDead, Ty::Unit, &[place]);
        }
    }
    fn start_block(&mut self) -> u32 using alloc: Alloc<'_> {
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
    fn block(&mut self) -> Result<u32, Error> using alloc: Alloc<'_> {
        self.cursor.expect("{")?;
        let scope = self.bindings.len();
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
                if !self.terminated {
                    value = self.constant(0, Ty::Unit);
                }
                continue;
            }
            if self.cursor.eat("while") {
                self.repeat_loop(true)?;
                value = self.constant(0, Ty::Unit);
                continue;
            }
            if self.cursor.eat("loop") {
                self.repeat_loop(false)?;
                if !self.terminated { value = self.constant(0, Ty::Unit); }
                continue;
            }
            if matches!(self.cursor.peek(), "break" | "continue") {
                let breaking = self.cursor.eat("break");
                if !breaking { self.cursor.expect("continue")?; }
                if self.cursor.peek() != "}" { self.cursor.expect(";")?; }
                self.loop_exit(breaking)?;
                continue;
            }
            if self.cursor.eat("for") {
                self.for_range()?;
                value = self.constant(0, Ty::Unit);
                continue;
            }
            if identifier(self.cursor.peek()) && self.cursor.next_is(1, "=") {
                let name = self.cursor.name()?;
                let place = self.lookup(name)?;
                self.cursor.expect("=")?;
                let rhs = self.expression(0)?;
                self.assign_local(place, rhs)?;
                self.cursor.expect(";")?;
                value = self.constant(0, Ty::Unit);
                continue;
            }
            if self.try_field_assignment()? {
                value = self.constant(0, Ty::Unit);
                continue;
            }
            if self.cursor.indexed_assignment() {
                let name = self.cursor.name()?;
                let place = self.lookup(name)?;
                self.cursor.expect("[")?;
                let index = self.expression(0)?;
                self.cursor.expect("]")?;
                self.cursor.expect("=")?;
                let old_hint = self.literal_hint.replace(Ty::I64);
                let rhs = self.expression(0)?;
                self.literal_hint = old_hint;
                self.emit(Op::SetIndex, Ty::Unit, &[place, index, rhs]);
                self.cursor.expect(";")?;
                value = self.constant(0, Ty::Unit);
                continue;
            }
            if self.cursor.peek() == "*" && self.cursor.next_is(2, "=") {
                self.cursor.at += 1;
                let name = self.cursor.name()?;
                let place = self.lookup(name)?;
                if self.borrowed_capture(place) {
                    return Err(self.cursor.unsupported());
                }
                let reference =
                    self.emit(Op::LoadPlace, self.air.places[place as usize].ty, &[place]);
                self.cursor.expect("=")?;
                let old_hint = self.literal_hint.replace(Ty::I64);
                let rhs = self.expression(0)?;
                self.literal_hint = old_hint;
                let op = self.dereference(reference, true)?;
                self.emit(op, Ty::Unit, &[reference, rhs]);
                self.cursor.expect(";")?;
                value = self.constant(0, Ty::Unit);
                continue;
            }
            let block_like = matches!(self.cursor.peek(), "if" | "match" | "{" | "unsafe");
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
        Ok(value)
    }
    fn let_binding(&mut self) -> Result<(), Error> using alloc: Alloc<'_> {
        let mutable = self.cursor.eat("mut");
        let name = self.cursor.name()?;
        let declared = if self.cursor.eat(":") { Some(self.local_type()?) } else { None };
        if declared.is_none() && self.cursor.peek() == "=" && self.closure_ahead() {
            self.cursor.expect("=")?;
            return self.declare_closure(name, mutable);
        }
        let old_hint = self.literal_hint;
        if matches!(declared, Some(Ty::I64 | Ty::U64 | Ty::Enum(_))) { self.literal_hint = declared; }
        let rhs = if self.cursor.eat("=") { Some(self.expression(0)?) } else { None };
        self.literal_hint = old_hint;
        if self.terminated {
            return self.cursor.expect(";");
        }
        let ty =
            declared.or_else(|| rhs.map(|v| self.air.tys[v as usize])).ok_or_else(|| Error::Syntax {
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
    fn expression(&mut self, min: u8) -> Result<u32, Error> using alloc: Alloc<'_> {
        let mut lhs = self.prefix()?;
        if self.terminated {
            return Ok(lhs);
        }
        loop {
            if self.cursor.eat("?") {
                lhs = self.question_mark(lhs)?;
                continue;
            }
            if self.cursor.peek() == "as" && min <= 11 {
                self.cursor.at += 1;
                let target = self.cursor.ty(&self.enums)?;
                let source = self.air.tys[lhs as usize];
                if !matches!((source, target),
                    (Ty::SharedRef | Ty::MutRef, Ty::RawConst) | (Ty::MutRef, Ty::RawMut))
                {
                    return Err(self.cursor.unsupported());
                }
                lhs = self.emit(Op::RefToRaw, target, &[lhs]);
                continue;
            }
            let Some((op, precedence)) = operator(self.cursor.peek()) else {
                break;
            };
            if precedence < min {
                break;
            }
            self.cursor.at += 1;
            let rhs = self.expression(precedence + 1)?;
            if self.terminated {
                return Ok(rhs);
            }
            let ty = if matches!(op, Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge) {
                Ty::Bool
            } else {
                self.air.tys[lhs as usize]
            };
            lhs = self.emit(op, ty, &[lhs, rhs]);
        }
        Ok(lhs)
    }
    fn prefix(&mut self) -> Result<u32, Error> using alloc: Alloc<'_> {
        if self.cursor.eat("return") {
            self.check_closure_return()?;
            let value = if matches!(self.cursor.peek(), ";" | "}" | ")" | "," | "]") {
                self.constant(0, Ty::Unit)
            } else {
                let hint = self.literal_hint.replace(self.frame().return_ty);
                let value = self.expression(0)?;
                self.literal_hint = hint;
                value
            };
            if !self.terminated {
                self.return_value(value)?;
            }
            return Ok(value);
        }
        if self.cursor.eat("unsafe") {
            self.emit(Op::UnsafeEnter, Ty::Unit, &[]);
            self.unsafe_depth += 1;
            let value = self.block()?;
            self.unsafe_depth -= 1;
            if !self.terminated { self.emit(Op::UnsafeExit, Ty::Unit, &[]); }
            return Ok(value);
        }
        if self.cursor.eat("[") {
            if self.cursor.eat("]") { return Ok(self.emit(Op::ArrayEmpty, Ty::Array(0), &[])); }
            let old_hint = self.literal_hint.replace(Ty::I64);
            let first = self.expression(0)?;
            if self.air.tys[first as usize] != Ty::I64 { return Err(Error::Type { inst: first as usize }); }
            if self.cursor.eat(";") {
                let count = self.cursor.count()?;
                self.cursor.expect("]")?;
                self.literal_hint = old_hint;
                return Ok(self.emit(Op::ArrayRepeat, Ty::Array(count), &[first, count]));
            }
            let mut array = self.emit(Op::ArrayEmpty, Ty::Array(0), &[]);
            array = self.emit(Op::ArrayAppend, Ty::Array(1), &[array, first]);
            let mut len = 1u32;
            while self.cursor.eat(",") && self.cursor.peek() != "]" {
                let value = self.expression(0)?;
                if self.air.tys[value as usize] != Ty::I64 { return Err(Error::Type { inst: value as usize }); }
                len = len.checked_add(1).ok_or_else(|| Error::Type { inst: value as usize })?;
                array = self.emit(Op::ArrayAppend, Ty::Array(len), &[array, value]);
            }
            self.cursor.expect("]")?;
            self.literal_hint = old_hint;
            return Ok(array);
        }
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
            let text = guard(numeric_token(self.cursor.peek()), alloc);
            if text.trim_end_matches("i64") == "9223372036854775808"
            {
                self.cursor.at += 1;
                return Ok(self.constant(i64::MIN, Ty::I64));
            }
            let old_hint = self.literal_hint.replace(Ty::I64);
            let value = self.expression(12)?;
            self.literal_hint = old_hint;
            return Ok(self.emit(Op::Neg, Ty::I64, &[value]));
        }
        if self.cursor.eat("!") {
            let value = self.expression(12)?;
            return Ok(self.emit(Op::Not, self.air.tys[value as usize], &[value]));
        }
        if self.cursor.eat("&") {
            let raw = self.cursor.eat("raw");
            let mutable = self.cursor.eat("mut");
            if raw && !mutable { self.cursor.expect("const")?; }
            let name = self.cursor.name()?;
            let place = self.lookup(name)?;
            if let Ty::Newtype(id) = self.air.places[place as usize].ty {
                if raw || matches!(self.cursor.peek(), "." | "[") {
                    return Err(self.cursor.unsupported());
                }
                let ty = if mutable { Ty::MutNewtypeRef(id) } else { Ty::SharedNewtypeRef(id) };
                return Ok(self.emit(Op::BorrowPlace, ty, &[place]));
            }
            if let Some(reference) = self.capture_ref(place) {
                if !raw && !mutable && self.air.tys[reference as usize] == Ty::SharedRef {
                    return Ok(reference);
                }
                return Err(self.cursor.unsupported());
            }
            if !raw && self.cursor.eat("[") {
                let Ty::Array(len) = self.air.places[place as usize].ty else { return Err(self.cursor.unsupported()); };
                let old_hint = self.literal_hint.replace(Ty::U64);
                let start = if matches!(self.cursor.peek(), ".." | "..=") {
                    self.constant(0, Ty::U64)
                } else { self.expression(0)? };
                let inclusive = self.cursor.eat("..=");
                if !inclusive { self.cursor.expect("..")?; }
                let mut end = if self.cursor.peek() == "]" && !inclusive {
                    self.constant(i64::from(len), Ty::U64)
                } else { self.expression(0)? };
                if inclusive {
                    let one = self.constant(1, self.air.tys[end as usize]);
                    end = self.emit(Op::Add, self.air.tys[end as usize], &[end, one]);
                }
                self.cursor.expect("]")?;
                self.literal_hint = old_hint;
                return Ok(self.emit(Op::Slice, if mutable { Ty::MutSlice } else { Ty::Slice }, &[place, start, end]));
            }
            if self.air.places[place as usize].ty != Ty::I64 { return Err(self.cursor.unsupported()); }
            return Ok(self.emit(
                if raw { Op::RawAddress } else { Op::BorrowPlace },
                if raw { if mutable { Ty::RawMut } else { Ty::RawConst } }
                else if mutable { Ty::MutRef } else { Ty::SharedRef },
                &[place],
            ));
        }
        if self.cursor.eat("*") {
            if identifier(self.cursor.peek()) {
                let name = self.cursor.name()?;
                let place = self.lookup(name)?;
                if self.borrowed_capture(place) {
                    return Err(self.cursor.unsupported());
                }
                let reference =
                    self.emit(Op::LoadPlace, self.air.places[place as usize].ty, &[place]);
                let op = self.dereference(reference, false)?;
                return Ok(self.emit(op, Ty::I64, &[reference]));
            }
            let reference = self.expression(12)?;
            let op = self.dereference(reference, false)?;
            return Ok(self.emit(op, Ty::I64, &[reference]));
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
        if self.cursor.eat("match") {
            return self.match_expression();
        }
        if self.cursor.peek() == "{" {
            return self.block();
        }
        if self.cursor.peek() == "drop" && self.cursor.next_is(1, "(") {
            self.cursor.at += 2;
            let name = self.cursor.name()?;
            let place = self.lookup(name)?;
            self.cursor.expect(")")?;
            if self.captured_read(place)?.is_none() {
                let ty = self.air.places[place as usize].ty;
                let op = if ty.moves_from_place() { Op::MovePlace } else { Op::LoadPlace };
                self.emit(op, ty, &[place]);
            }
            return Ok(self.constant(0, Ty::Unit));
        }
        if self.cursor.peek().starts_with(|c: char| c.is_ascii_digit()) {
            let text = guard(numeric_token(self.cursor.peek()), alloc);
            let (text, ty) = if let Some(text) = text.strip_suffix("i64") {
                (text, Ty::I64)
            } else if let Some(text) = text.strip_suffix("u64") {
                (text, Ty::U64)
            } else if let Some(text) = text.strip_suffix("usize") {
                (text, Ty::U64)
            } else {
                (text.as_str(), self.literal_hint.filter(|ty| matches!(ty, Ty::I64 | Ty::U64))
                    .unwrap_or(if self.frame().return_ty == Ty::U64 { Ty::U64 } else { Ty::I64 }))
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
            if let Some(value) = self.try_type_call(name)? {
                return Ok(value);
            }
            if let Some(value) = self.try_enum_constructor(name)? {
                return Ok(value);
            }
            if self.cursor.eat("(") {
                if let Some(value) = self.try_closure_call(name)? {
                    return Ok(value);
                }
                return self.call(name);
            }
            if matches!(self.cursor.peek(), "::" | "!") {
                return Err(self.cursor.unsupported());
            }
            let place = self.lookup(name)?;
            let ty = self.air.places[place as usize].ty;
            if self.cursor.eat("[") {
                let index = self.expression(0)?;
                self.cursor.expect("]")?;
                return Ok(self.emit(Op::Index, Ty::I64, &[place, index]));
            }
            if self.cursor.eat(".") {
                if let Some(value) = self.try_receiver_member(place, ty)? {
                    return Ok(value);
                }
                if matches!(ty, Ty::Capability(_)) {
                    return self.capability_value(place, ty);
                }
                self.cursor.expect("len")?;
                self.cursor.expect("(")?;
                self.cursor.expect(")")?;
                return Ok(self.emit(Op::Len, Ty::U64, &[place]));
            }
            if let Some(value) = self.captured_read(place)? {
                return Ok(value);
            }
            return Ok(self.emit(
                if ty.moves_from_place() {
                    Op::MovePlace
                } else {
                    Op::LoadPlace
                },
                ty,
                &[place],
            ));
        }
        Err(self.cursor.unsupported())
    }
    fn dereference(&self, value: u32, write: bool) -> Result<Op, Error> {
        match (self.air.tys[value as usize], write) {
            (Ty::SharedRef | Ty::MutRef, false) => Ok(Op::Read),
            (Ty::MutRef, true) => Ok(Op::Write),
            (Ty::RawConst | Ty::RawMut, false) | (Ty::RawMut, true) => {
                if self.unsafe_depth == 0 { return Err(Error::Unsafe { inst: value as usize }); }
                Ok(if write { Op::RawWrite } else { Op::RawRead })
            }
            _ => Err(Error::Type { inst: value as usize }),
        }
    }
    fn condition(&mut self) -> Result<u32, Error> using alloc: Alloc<'_> {
        let condition = if self.cursor.eat("let") {
            // Scalar literal patterns need no binding scope or place projection.
            if !matches!(self.cursor.peek(), "true" | "false" | "-")
                && !self.cursor.peek().starts_with(|c: char| c.is_ascii_digit())
            {
                return Err(self.cursor.unsupported());
            }
            let pattern = self.prefix()?;
            self.cursor.expect("=")?;
            let scrutinee = self.expression(0)?;
            self.emit(Op::Eq, Ty::Bool, &[scrutinee, pattern])
        } else {
            self.expression(0)?
        };
        if self.air.tys[condition as usize] != Ty::Bool {
            return Err(Error::Type { inst: condition as usize });
        }
        Ok(condition)
    }

    fn if_expression(&mut self) -> Result<u32, Error> using alloc: Alloc<'_> {
        let condition = self.condition()?;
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
    fn loop_scope(&mut self, bindings: usize) using alloc: Alloc<'_> {
        self.loops.push(LoopScope {
            frame_depth: self.frames.len(),
            bindings,
            unsafe_depth: self.unsafe_depth,
            breaks: Vec::new(),
            continues: Vec::new(),
        });
    }

    fn loop_exit(&mut self, breaking: bool) -> Result<(), Error> using alloc: Alloc<'_> {
        let scope = self.loops.last().filter(|scope| scope.frame_depth == self.frames.len())
            .ok_or_else(|| self.cursor.unsupported())?;
        let unsafe_depth = scope.unsafe_depth;
        self.cleanup(scope.bindings);
        for _ in unsafe_depth..self.unsafe_depth {
            self.emit(Op::UnsafeExit, Ty::Unit, &[]);
        }
        let jump = self.emit(Op::Jump, Ty::Unit, &[0]);
        let index = self.loops.len() - 1;
        let scope = &mut self.loops[index];
        if breaking { scope.breaks.push(jump); } else { scope.continues.push(jump); }
        Ok(())
    }

    fn repeat_loop(&mut self, conditional: bool) -> Result<(), Error> using alloc: Alloc<'_> {
        let entry = self.emit(Op::Jump, Ty::Unit, &[0]);
        let head = self.start_block();
        self.patch(entry, 0, head);
        let branch = if conditional {
            let condition = self.condition()?;
            let branch = self.emit(Op::Branch, Ty::Unit, &[condition, 0, 0]);
            let body = self.start_block();
            self.patch(branch, 1, body);
            Some(branch)
        } else {
            None
        };
        self.loop_scope(self.bindings.len());
        let value = self.block()?;
        let scope = guard(self.loops.pop().expect("loop scope"), alloc);
        if !self.terminated {
            if self.air.tys[value as usize] != Ty::Unit {
                return Err(Error::Type { inst: value as usize });
            }
            self.emit(Op::Jump, Ty::Unit, &[head]);
        }
        for &jump in scope.continues.iter() { self.patch(jump, 0, head); }
        if branch.is_none() && scope.breaks.is_empty() { return Ok(()); }
        let exit = self.start_block();
        if let Some(branch) = branch { self.patch(branch, 2, exit); }
        for &jump in scope.breaks.iter() { self.patch(jump, 0, exit); }
        Ok(())
    }

    fn for_range(&mut self) -> Result<(), Error> using alloc: Alloc<'_> {
        let mutable = self.cursor.eat("mut");
        let name = self.cursor.name()?;
        self.cursor.expect("in")?;
        let first = self.expression(0)?;
        let inclusive = self.cursor.eat("..=");
        if !inclusive {
            self.cursor.expect("..")?;
        }
        let last = self.expression(0)?;
        let ty = self.air.tys[first as usize];
        if !matches!(ty, Ty::I64 | Ty::U64) || self.air.tys[last as usize] != ty {
            return Err(Error::Type { inst: last as usize });
        }
        let index = self.place(ty, true, None);
        self.emit(Op::StorePlace, Ty::Unit, &[index, first]);
        let entry = self.emit(Op::Jump, Ty::Unit, &[0]);
        let head = self.start_block();
        self.patch(entry, 0, head);
        let current = self.emit(Op::LoadPlace, ty, &[index]);
        let cmp = if inclusive { Op::Le } else { Op::Lt };
        let in_range = self.emit(cmp, Ty::Bool, &[current, last]);
        let branch = self.emit(Op::Branch, Ty::Unit, &[in_range, 0, 0]);

        let body = self.start_block();
        self.patch(branch, 1, body);
        let place = self.place(ty, mutable, None);
        self.emit(Op::StorePlace, Ty::Unit, &[place, current]);
        let scope = self.bindings.len();
        self.bindings.push(Binding { name, place });
        self.loop_scope(scope);
        let value = self.block()?;
        let loop_scope = guard(self.loops.pop().expect("range loop scope"), alloc);
        let mut exhausted = None;
        if !self.terminated {
            if self.air.tys[value as usize] != Ty::Unit {
                return Err(Error::Type { inst: value as usize });
            }
            self.cleanup(scope);
            if !loop_scope.continues.is_empty() {
                self.emit(Op::Jump, Ty::Unit, &[self.air.ops.len() as u32 + 1]);
            }
        }
        if !loop_scope.continues.is_empty() {
            let step = self.start_block();
            for &jump in loop_scope.continues.iter() { self.patch(jump, 0, step); }
        }
        if !self.terminated {
            // Inclusive ranges stop at the bound without incrementing MAX.
            if inclusive {
                let at_end = self.emit(Op::Eq, Ty::Bool, &[current, last]);
                let done = self.emit(Op::Branch, Ty::Unit, &[at_end, 0, 0]);
                let step = self.start_block();
                self.patch(done, 2, step);
                exhausted = Some(done);
            }
            let one = self.constant(1, ty);
            let next = self.emit(Op::Add, ty, &[current, one]);
            self.emit(Op::StorePlace, Ty::Unit, &[index, next]);
            self.emit(Op::Jump, Ty::Unit, &[head]);
        }
        self.bindings.truncate(scope);
        let exit = self.start_block();
        self.patch(branch, 2, exit);
        for &jump in loop_scope.breaks.iter() { self.patch(jump, 0, exit); }
        if let Some(done) = exhausted {
            self.patch(done, 1, exit);
        }
        self.emit(Op::StorageDead, Ty::Unit, &[index]);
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

#[cfg(test)]
pub(crate) fn fixture(source: &str) -> Result<AirFunc<StageA>, Error> using alloc: Alloc<'_> {
    let file = guard(ZirFile::parse(source).expect("AIR source fixture parses"), alloc);
    compile(&file, 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn aggregate_and_pointer_sources_execute_through_stage_b() {
        for (source, expected) in [
            ("fn f() -> i64 { let mut a: [i64; 3] = [1, 2, 3]; let b = a; a[1] = 7; b[1] * 10 + a[1] }", 27),
            ("fn f() -> i64 { let mut a = [6; 4]; a[2] = 9; a[0] + a[2] }", 15),
            ("fn f() -> i64 { let mut a = [2, 4, 6, 8]; { let s: &mut [i64] = &mut a[1..3]; s[0] = 10; s[1] = s[0] + 3; } a[1] * 10 + a[2] }", 113),
            ("fn f() -> i64 { let a = [3, 5, 7]; let s: &[i64] = &a[..]; s[2] }", 7),
            ("fn f() -> usize { let a = [1, 2, 3]; let s = &a[1..=2]; s.len() + a.len() }", 5),
            ("fn f() -> usize { let a: [i64; 0] = []; let s = &a[..]; s.len() }", 0),
            ("fn f() -> i64 { let a = [3, 5, 7]; let s = &a[1..]; s[0] }", 5),
            ("fn f() -> i64 { let mut x = 2; let p: *mut i64 = &raw mut x; let q = p; unsafe { *q = 9; *p } }", 9),
            ("fn f() -> i64 { let x = 4; let r = &x; let p = r as *const i64; unsafe { *p } }", 4),
            ("fn f() -> i64 { let mut x = 3; let p = (&mut x) as *mut i64; unsafe { *p = 8; } x }", 8),
        ] {
            let alloc = Heap::process().alloc();
            with alloc = alloc {
                let a = fixture(source).expect(source);
                let identity = a.buffer_identity();
                let metadata = a.metadata;
                let b = guard(a.lower().expect(source), alloc);
                assert_eq!(identity, b.buffer_identity(), "{source}");
                assert_eq!(metadata, b.metadata, "{source}");
                let outcome = guard(b.verify().expect(source).evaluate(&[]).expect(source), alloc);
                assert_eq!(outcome.value, expected, "{source}");
            }
        }
    }

    #[test]
    fn aggregate_and_pointer_sources_refuse_invalid_types_and_loans() {
        for source in [
            "fn f() -> i64 { let a: [i64; 2] = [1]; a[0] }",
            "fn f() -> i64 { let a = [true, false]; a[0] }",
            "fn f() -> i64 { let a = [1u64; 2]; a[0] }",
            "fn f() -> i64 { let a = [1]; a[0] = 2; a[0] }",
            "fn f() -> i64 { let mut a = [1]; let s = &a[..]; s[0] = 2; a[0] }",
            "fn f() -> i64 { let mut a = [1]; let s = &mut a[..]; a[0] = 2; s[0] }",
            "fn f() -> i64 { let a = [1]; let s = &mut a[..]; s[0] }",
            "fn f() -> i64 { let a = [1]; let r = &a[0]; *r }",
            "fn f() -> i64 { let p = 1 as *const i64; unsafe { *p } }",
            "fn f() -> i64 { let x = 1; let p = &raw const x; *p }",
            "fn f() -> i64 { let x = 1; let p = &raw const x; unsafe { *p = 2; } x }",
            "fn f() -> i64 { let x = 1; let p = &x as *mut i64; unsafe { *p } }",
            "fn f() -> i64 { let p: *const i64; { let x = 1; p = &raw const x; } unsafe { *p } }",
            "fn f() -> i64 { let mut x = 1; let p = &raw mut x; x = 2; unsafe { *p } }",
            "fn f() -> i64 { let s: &[i64]; { let a = [1]; s = &a[..]; } s[0] }",
            "fn f() -> &[i64] { let a = [1]; &a[..] }",
            "fn f(p: *const i64) -> i64 { unsafe { *p } }",
        ] {
            let alloc = Heap::process().alloc();
            with alloc = alloc {
                match fixture(source).and_then(|air| air.lower()) {
                    Ok(air) => {
                        air.drop_with(alloc);
                        panic!("expected an error for {source}");
                    }
                    Err(error) => error.drop_with(alloc),
                }
            }
        }
    }

    #[test]
    fn aggregate_accesses_check_bounds_at_execution() {
        for source in [
            "fn f() -> i64 { let a = [1]; a[1] }",
            "fn f() -> i64 { let a = [1]; a[-1] }",
            "fn f() -> i64 { let mut a = [1]; a[1] = 2; a[0] }",
            "fn f() -> i64 { let a = [1, 2]; let s = &a[1..2]; s[1] }",
            "fn f() -> i64 { let a = [1, 2]; let s = &a[2..1]; s[0] }",
            "fn f() -> i64 { let a = [1, 2]; let s = &a[..3]; s[0] }",
            "fn f() -> i64 { let a = [1, 2]; let s = &a[-1..1]; s[0] }",
        ] {
            let alloc = Heap::process().alloc();
            with alloc = alloc {
                let b = guard(fixture(source).expect(source).lower().expect(source), alloc);
                match b.verify().expect(source).evaluate(&[]) {
                    Ok(outcome) => {
                        outcome.drop_with(alloc);
                        panic!("expected a bounds error for {source}");
                    }
                    Err(error) => {
                        let bounds = matches!(&error, Error::Bounds { .. });
                        error.drop_with(alloc);
                        assert!(bounds, "{source}");
                    }
                }
            }
        }
    }

    #[test]
    fn compilation_and_lowering_preserve_item_metadata() {
        let alloc = Heap::process().alloc();
        with alloc = alloc {
            let file = guard(ZirFile::parse("#[inline] fn f() -> i64 { 7 }").expect("metadata source"), alloc);
            let a = compile(&file, 0).expect("metadata compiles");
            assert_eq!(a.metadata, file.item_metadata(0));
            let b = guard(a.lower().expect("metadata lowers"), alloc);
            assert_eq!(b.metadata, file.item_metadata(0));
            let outcome = guard(
                b.verify().expect("metadata verifies").evaluate(&[]).expect("metadata executes"),
                alloc,
            );
            assert_eq!(outcome.value, 7);
        }
    }
}
