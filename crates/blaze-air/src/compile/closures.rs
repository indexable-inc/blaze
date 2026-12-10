use super::*;
use blaze_zir::{ZirTag, inst_flags};
use core::mem;

#[derive(Clone, Copy)]
enum CaptureMode {
    Owned,
    Shared,
    Exclusive,
}

#[derive(Clone, Copy)]
struct Capture<'a> {
    name: &'a str,
    slot: u32,
    mode: CaptureMode,
}

#[derive(Clone, Copy)]
struct ClosureParam<'a> {
    name: &'a str,
    mutable: bool,
    ty: Option<Ty>,
}

pub(super) struct Closure<'a> {
    marker: u32,
    params: Vec<ClosureParam<'a>>,
    captures: Vec<Capture<'a>>,
    body: Vec<Token<'a>>,
    result: Option<Ty>,
    mutates: bool,
    unsafe_body: bool,
}

impl DropWith<Alloc<'_>> for Closure<'_> {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.params.drop_with(alloc);
        self.captures.drop_with(alloc);
        self.body.drop_with(alloc);
    }
}

impl<'a> Compiler<'a, '_> {
    pub(super) fn closure_ahead(&self) -> bool {
        self.cursor.next_is(1, "|")
            || (self.cursor.next_is(1, "move") && self.cursor.next_is(2, "|"))
    }

    pub(super) fn declare_closure(&mut self, name: &'a str, mutable: bool) -> Result<(), Error> using alloc: Alloc<'_> {
        let token = self.cursor.position() as u32;
        let inst = self.file.item_body_range[self.frame().item].as_range().find(|&inst| {
            self.file.tags[inst] == ZirTag::Closure as u8
                && self.file.inst_tokens[inst].start == token
        }).ok_or_else(|| self.cursor.unsupported())?;
        let range = self.file.inst_tokens[inst];
        let owned = self.file.flags[inst] & inst_flags::MOVE != 0;
        if self.cursor.eat("move") != owned {
            return Err(self.cursor.unsupported());
        }
        self.cursor.expect("|")?;
        let mut params = guard(Vec::new(), alloc);
        while !self.cursor.eat("|") {
            let mutable = self.cursor.eat("mut");
            let name = self.cursor.name()?;
            let ty = if self.cursor.eat(":") { Some(self.cursor.ty(&self.enums)?) } else { None };
            if name != "_" && params.iter().any(|param: &ClosureParam<'_>| param.name == name) {
                return Err(self.cursor.unsupported());
            }
            params.push(ClosureParam { name, mutable, ty });
            if !self.cursor.eat(",") {
                self.cursor.expect("|")?;
                break;
            }
        }
        let result = if self.cursor.eat("->") { Some(self.cursor.ty(&self.enums)?) } else { None };
        let end = self.cursor.tokens.partition_point(|token| token.index < range.end as usize);
        let body = guard(Vec::from_slice(&self.cursor.tokens[self.cursor.at..end]), alloc);
        let visible = self.bindings.len()
            + self.current_closure().map_or(0, |closure| closure.captures.len());
        let mut free = guard(Vec::from_elem(None, visible), alloc);
        self.free_locals(inst, range.end, &body, &params, &mut free)?;
        let mut captures = guard(Vec::new(), alloc);
        let mut mutates = false;
        for &(capture_name, place, writes) in free.iter().flatten() {
            let ty = self.air.places[place as usize].ty;
            let is_mutable = self.air.places[place as usize].mutable;
            let (mode, ty, op) = if owned {
                let op = match ty {
                    Ty::MutRef | Ty::MutSlice => Op::MovePlace,
                    Ty::Newtype(_) | Ty::MutNewtypeRef(_) => return Err(self.cursor.unsupported()),
                    _ => Op::LoadPlace,
                };
                (CaptureMode::Owned, ty, op)
            } else if ty == Ty::I64 {
                if writes { (CaptureMode::Exclusive, Ty::MutRef, Op::BorrowPlace) }
                else { (CaptureMode::Shared, Ty::SharedRef, Op::BorrowPlace) }
            } else {
                return Err(self.cursor.unsupported());
            };
            if writes && !is_mutable && !matches!(ty, Ty::MutRef | Ty::MutSlice) {
                return Err(Error::Type { inst: self.air.ops.len() });
            }
            mutates |= writes;
            let value = self.emit(op, ty, &[place]);
            let slot = self.place(ty, is_mutable, None);
            self.emit(Op::StorePlace, Ty::Unit, &[slot, value]);
            self.bindings.push(Binding { name: "", place: slot });
            captures.push(Capture { name: capture_name, slot, mode });
        }
        self.cursor.at = end;
        self.cursor.expect(";")?;
        let tag = self.constant(0, Ty::Unit);
        let marker = self.place(Ty::Unit, mutable, None);
        self.emit(Op::StorePlace, Ty::Unit, &[marker, tag]);
        self.bindings.push(Binding { name, place: marker });
        self.closures.reserve(1);
        self.closures.push(Closure {
            marker,
            params: LinearGuard::dismiss(params),
            captures: LinearGuard::dismiss(captures),
            body: LinearGuard::dismiss(body),
            result,
            mutates,
            unsafe_body: self.unsafe_depth > 0,
        });
        Ok(())
    }

    fn free_locals(
        &self,
        inst: usize,
        end: u32,
        body: &[Token<'a>],
        params: &[ClosureParam<'a>],
        captures: &mut [Option<(&'a str, u32, bool)>],
    ) -> Result<(), Error> using alloc: Alloc<'_> {
        let mut shadows = guard(Vec::with_capacity(8), alloc);
        let mut declarations = guard(Vec::with_capacity(8), alloc);
        let mut count = 0;
        let children = (inst + 1..self.file.inst_count()).take_while(|&child| {
            self.file.inst_tokens[child].start < end
        });
        for child in children {
            let tokens = self.file.inst_tokens[child];
            if body.first().is_none_or(|first| (tokens.start as usize) < first.index) {
                continue;
            }
            let at = body.partition_point(|token| token.index < tokens.start as usize);
            let Some(token) = body.get(at) else { continue };
            let text = token.text;
            match ZirTag::from_byte(self.file.tags[child]) {
                Some(ZirTag::Closure | ZirTag::Loop | ZirTag::MatchArm) => {
                    // Loop/arm pattern scopes and nested environments require
                    // a separate binding analysis.
                    return Err(self.cursor.unsupported());
                }
                Some(ZirTag::Bind) if text == "let" => {
                    let name_index = at + 1 + usize::from(body.get(at + 1).is_some_and(|t| t.text == "mut"));
                    let name = body.get(name_index).ok_or_else(|| self.cursor.unsupported())?;
                    if !identifier(name.text) || !body.get(name_index + 1).is_some_and(|t| matches!(t.text, ":" | "=" | ";")) {
                        return Err(self.cursor.unsupported());
                    }
                    declarations.push(name.index);
                    let mut depth = 0;
                    let statement_end = body.partition_point(|t| t.index < tokens.end as usize);
                    let scope_end = body[statement_end..].iter().find(|t| {
                        match t.text {
                            "{" => depth += 1,
                            "}" if depth == 0 => return true,
                            "}" => depth -= 1,
                            _ => {}
                        }
                        false
                    }).map_or(end as usize, |t| t.index);
                    shadows.push((name.text, tokens.end as usize, scope_end));
                }
                Some(ZirTag::Name) if identifier(text)
                    && !declarations.contains(&token.index)
                    && !params.iter().any(|param| param.name == text)
                    && !shadows.iter().any(|&(name, start, end)| name == text && (start..end).contains(&token.index))
                    && !at.checked_sub(1).is_some_and(|prev| matches!(body[prev].text, "." | "::"))
                    && !body.get(at + 1).is_some_and(|t| t.text == "::") =>
                {
                    let Some(place) = self.find_binding(text) else { continue };
                    if self.closures.iter().any(|closure| closure.marker == place) {
                        return Err(self.cursor.unsupported());
                    }
                    let writes = body.get(at + 1).is_some_and(|t| t.text == "=")
                        || (at >= 2 && body[at - 2].text == "&" && body[at - 1].text == "mut");
                    if let Some(capture) = captures[..count].iter_mut().flatten().find(|c| c.1 == place) {
                        capture.2 |= writes;
                    } else {
                        // Each distinct place comes from a visible binding or enclosing capture.
                        captures[count] = Some((text, place, writes));
                        count += 1;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn current_closure(&self) -> Option<&Closure<'a>> {
        self.active_closures.last().and_then(|&(depth, closure)| {
            (depth == self.frames.len()).then(|| &self.closures[closure])
        })
    }

    pub(super) fn capture_place(&self, name: &str) -> Option<u32> {
        self.current_closure()?.captures.iter().find(|c| c.name == name).map(|c| c.slot)
    }

    fn capture_mode(&self, slot: u32) -> Option<CaptureMode> {
        self.current_closure()?.captures.iter().find(|c| c.slot == slot).map(|c| c.mode)
    }

    pub(super) fn borrowed_capture(&self, place: u32) -> bool {
        matches!(self.capture_mode(place), Some(CaptureMode::Shared | CaptureMode::Exclusive))
    }

    pub(super) fn check_closure_return(&self) -> Result<(), Error> using alloc: Alloc<'_> {
        if self.current_closure().is_some_and(|closure| closure.result.is_none()) {
            return Err(self.cursor.unsupported());
        }
        Ok(())
    }

    pub(super) fn captured_read(&mut self, place: u32) -> Result<Option<u32>, Error> using alloc: Alloc<'_> {
        if self.closures.iter().any(|closure| closure.marker == place) {
            return Err(self.cursor.unsupported());
        }
        Ok(self.capture_ref(place).map(|reference| self.emit(Op::Read, Ty::I64, &[reference])))
    }

    pub(super) fn capture_ref(&mut self, place: u32) -> Option<u32> using alloc: Alloc<'_> {
        let ty = match self.capture_mode(place)? {
            CaptureMode::Owned => return None,
            CaptureMode::Shared => Ty::SharedRef,
            CaptureMode::Exclusive => Ty::MutRef,
        };
        Some(self.emit(Op::LoadPlace, ty, &[place]))
    }

    pub(super) fn assign_local(&mut self, place: u32, rhs: u32) -> Result<(), Error> using alloc: Alloc<'_> {
        if self.closures.iter().any(|closure| closure.marker == place) {
            return Err(self.cursor.unsupported());
        }
        if let Some(reference) = self.capture_ref(place) {
            self.emit(Op::Write, Ty::Unit, &[reference, rhs]);
        } else {
            self.emit(Op::StorePlace, Ty::Unit, &[place, rhs]);
        }
        Ok(())
    }

    pub(super) fn try_closure_call(&mut self, name: &str) -> Result<Option<u32>, Error> using alloc: Alloc<'_> {
        let Some(index) = self.find_binding(name).and_then(|place| {
            self.closures.iter().position(|closure| closure.marker == place)
        }) else { return Ok(None) };
        let closure = &self.closures[index];
        if closure.mutates && !self.air.places[closure.marker as usize].mutable {
            return Err(Error::Type { inst: self.air.ops.len() });
        }
        let params = guard(closure.params.clone_in(), alloc);
        let result = closure.result;
        let unsafe_body = closure.unsafe_body;
        let body = guard(Cursor { tokens: closure.body.clone_in(), at: 0 }, alloc);
        let mut args = guard(Vec::with_capacity(params.len()), alloc);
        for (i, parameter) in params.iter().enumerate() {
            if i != 0 { self.cursor.expect(",")?; }
            let old = mem::replace(&mut self.literal_hint, parameter.ty);
            let arg = self.expression(0)?;
            self.literal_hint = old;
            let ty = self.air.tys[arg as usize];
            if parameter.ty.is_some_and(|parameter| parameter != ty) {
                return Err(Error::Type { inst: arg as usize });
            }
            self.closures[index].params[i].ty = Some(ty);
            args.push(arg);
        }
        if !params.is_empty() { self.cursor.eat(","); }
        self.cursor.expect(")")?;

        let slot = result.map(|ty| self.place(ty, true, None));
        let bindings = self.bindings.len();
        let item = self.frame().item;
        for (&param, &arg) in params.iter().zip(args.iter()) {
            self.bind(Parameter { name: param.name, mutable: param.mutable, ty: self.air.tys[arg as usize] }, arg);
        }
        self.frames.push(Frame {
            item, bindings, return_ty: result.unwrap_or(Ty::I64), return_slot: slot,
            exits: Vec::new(), method: None,
        });
        self.active_closures.push((self.frames.len(), index));
        let old_cursor = guard(
            blaze_own::replace_linear(&mut self.cursor, LinearGuard::dismiss(body)),
            alloc,
        );
        let old_hint = mem::replace(&mut self.literal_hint, result);
        let old_unsafe = mem::replace(&mut self.unsafe_depth, u32::from(unsafe_body));
        if unsafe_body {
            self.emit(Op::UnsafeEnter, Ty::Unit, &[]);
        }
        let value = self.expression(0)?;
        if !self.cursor.peek().is_empty() {
            return Err(self.cursor.unsupported());
        }
        if result.is_some() && !self.terminated {
            self.return_value(value)?;
        } else if !self.terminated {
            self.cleanup(bindings);
            if unsafe_body {
                self.emit(Op::UnsafeExit, Ty::Unit, &[]);
            }
        }
        if self.active_closures.pop().is_none() {
            return Err(self.cursor.unsupported());
        }
        let popped = self.frames.pop().ok_or_else(|| self.cursor.unsupported())?;
        let frame = guard(popped, alloc);
        self.bindings.truncate(bindings);
        blaze_own::replace_linear(&mut self.cursor, LinearGuard::dismiss(old_cursor)).drop_with(alloc);
        self.literal_hint = old_hint;
        self.unsafe_depth = old_unsafe;
        if let (Some(slot), Some(ty)) = (slot, result) {
            let continuation = self.start_block();
            for &exit in frame.exits.iter() {
                self.patch(exit, 0, continuation);
            }
            let value = self.emit(Op::LoadPlace, ty, &[slot]);
            self.emit(Op::StorageDead, Ty::Unit, &[slot]);
            Ok(Some(value))
        } else {
            Ok(Some(value))
        }
    }
}
