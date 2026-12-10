use super::{methods::MethodContext, *};
use core::mem;

impl<'a> Compiler<'a, '_> {
    /// Resolve a direct call in the current item namespace. Each invocation
    /// has its own continuation and lexical places in the enclosing AIR body.
    pub(super) fn call(&mut self, name: &str) -> Result<u32, Error> using alloc: Alloc<'_> {
        if self.find_binding(name).is_some() {
            return Err(self.cursor.unsupported());
        }
        let parent = methods::namespace(self.file, self.frame().item);
        let mut candidates = (0..self.file.item_count()).filter(|&item| {
            self.file.item_parent[item] == parent
                && self.file.item_kind[item] == ItemKind::Fn as u8
                && self.file.item_name_text(item) == name
        });
        let item = candidates.next().ok_or_else(|| Error::UnknownName {
            token: self.cursor.position(),
            name: String::from_str(name),
        })?;
        if candidates.next().is_some() {
            return Err(self.cursor.unsupported());
        }
        let signature = signature(self.file, &self.enums, item, None)?;
        self.invoke(item, None, signature, None)
    }

    pub(super) fn invoke(
        &mut self,
        item: usize,
        method: Option<MethodContext>,
        signature: Signature<'a>,
        receiver: Option<u32>,
    ) -> Result<u32, Error> using alloc: Alloc<'_> {
        let Signature { params, ordinary, return_ty, body } = signature;
        let params = guard(params, alloc);
        let body = guard(body, alloc);
        if body.peek() != "{" || self.frames.iter().any(|frame| frame.item == item) {
            return Err(self.cursor.unsupported());
        }
        let mut args = guard(Vec::with_capacity(params.len()), alloc);
        args.extend_from_iter(receiver);
        let explicit = &params[args.len()..ordinary];
        for (index, parameter) in explicit.iter().enumerate() {
            if index != 0 {
                self.cursor.expect(",")?;
            }
            let hint = self.literal_hint.replace(parameter.ty);
            let value = self.expression(0)?;
            self.literal_hint = hint;
            let actual = self.air.tys[value as usize];
            if actual != parameter.ty && !matches!((actual, parameter.ty),
                (Ty::MutNewtypeRef(from), Ty::SharedNewtypeRef(to)) if from == to) {
                return Err(Error::Type { inst: value as usize });
            }
            args.push(value);
        }
        if !explicit.is_empty() {
            self.cursor.eat(",");
        }
        self.cursor.expect(")")?;
        for parameter in &params[ordinary..] {
            let place = self.resolve_capability(parameter)?;
            args.push(self.emit(Op::LoadPlace, parameter.ty, &[place]));
        }

        // CallArg records the callee and its flattened SSA argument index.
        // Resolve and expand the callee before the Stage A columns are sealed.
        let slot = self.place(return_ty, true, None);
        let bindings = self.bindings.len();
        for (index, (&parameter, &arg)) in params.iter().zip(args.iter()).enumerate() {
            let value = self.emit(Op::CallArg, parameter.ty, &[item as u32, index as u32, arg]);
            self.bind(parameter, value);
        }
        self.frames.push(Frame {
            item,
            method,
            bindings,
            return_ty,
            return_slot: Some(slot),
            exits: Vec::new(),
        });
        let caller = guard(
            blaze_own::replace_linear(&mut self.cursor, LinearGuard::dismiss(body)),
            alloc,
        );
        let caller_hint = self.literal_hint.take();
        let caller_unsafe = mem::take(&mut self.unsafe_depth);
        let result = self.block()?;
        if !self.terminated {
            self.return_value(result)?;
        }
        if !self.cursor.peek().is_empty() {
            return Err(self.cursor.unsupported());
        }
        let popped = self.frames.pop().ok_or_else(|| self.cursor.unsupported())?;
        let frame = guard(popped, alloc);
        self.bindings.truncate(bindings);
        self.unsafe_depth = caller_unsafe;
        self.literal_hint = caller_hint;
        blaze_own::replace_linear(&mut self.cursor, LinearGuard::dismiss(caller)).drop_with(alloc);
        let continuation = self.start_block();
        for &exit in frame.exits.iter() {
            self.patch(exit, 0, continuation);
        }
        let value = self.emit(Op::LoadPlace, return_ty, &[slot]);
        self.emit(Op::StorageDead, Ty::Unit, &[slot]);
        Ok(value)
    }

    fn resolve_capability(&self, parameter: &Parameter<'_>) -> Result<u32, Error> using alloc: Alloc<'_> {
        let mut matches = self.bindings[self.frame().bindings..].iter().rev().filter(|binding| {
            self.air.places[binding.place as usize].ty == parameter.ty
                && self.find_binding(binding.name) == Some(binding.place)
        });
        let binding = matches.next().ok_or_else(|| Error::UnknownName {
            token: self.cursor.position(),
            name: String::from_str(parameter.name),
        })?;
        if matches.next().is_some() {
            return Err(self.cursor.unsupported());
        }
        Ok(binding.place)
    }

    pub(super) fn capability_value(&mut self, place: u32, ty: Ty) -> Result<u32, Error> using alloc: Alloc<'_> {
        let Ty::Capability(item) = ty else {
            return Err(self.cursor.unsupported());
        };
        let decl = self.file.item_tokens[item as usize];
        let mut cursor = guard(Cursor::new(self.file, decl.start, decl.end), alloc);
        while !matches!(cursor.peek(), "struct" | "") {
            cursor.at += 1;
        }
        cursor.expect("struct")?;
        cursor.name()?;
        cursor.expect("(")?;
        cursor.eat("pub");
        cursor.expect("i64")?;
        cursor.eat(",");
        cursor.expect(")")?;
        self.cursor.expect("0")?;
        let value = self.emit(Op::LoadPlace, ty, &[place]);
        Ok(self.emit(Op::CapabilityValue, Ty::I64, &[value]))
    }
}
