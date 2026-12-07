//! Static dispatch for concrete, single-i64-field structs. A resolved call is
//! expanded into the enclosing AIR body, carrying the selected ZIR item in its
//! `CallArg` rows and preserving ordinary place ownership for the receiver.

use super::*;

#[derive(Clone, Copy)]
pub(super) struct MethodContext {
    id: u32,
    trait_item: Option<usize>,
}

pub(super) fn namespace(file: &ZirFile, item: usize) -> u32 {
    let parent = file.item_parent[item];
    match file.item_kind.get(parent as usize).copied().and_then(ItemKind::from_byte) {
        Some(ItemKind::Impl | ItemKind::Trait) => file.item_parent[parent as usize],
        _ => parent,
    }
}

fn named_item(file: &ZirFile, parent: u32, kind: ItemKind, name: &str) -> Option<usize> {
    let mut items = (0..file.item_count()).filter(|&item| {
        file.item_parent[item] == parent && file.item_kind[item] == kind as u8
            && file.item_name_text(item) == name
    });
    let item = items.next()?;
    items.next().is_none().then_some(item)
}

fn declaration<'a>(file: &'a ZirFile, item: usize) -> Cursor<'a> using alloc: Alloc<'_> {
    let tokens = file.item_tokens[item];
    Cursor::new(file, tokens.start, tokens.end)
}

fn shape<'a>(file: &'a ZirFile, id: u32) -> Option<&'a str> using alloc: Alloc<'_> {
    let mut cursor = guard(declaration(file, id as usize), alloc);
    match parse_shape(&mut cursor) {
        Ok(field) => Some(field),
        Err(error) => {
            error.drop_with(alloc);
            None
        }
    }
}

fn parse_shape<'a>(cursor: &mut Cursor<'a>) -> Result<&'a str, Error> using alloc: Alloc<'_> {
    cursor.eat("pub");
    cursor.expect("struct")?;
    cursor.name()?;
    let (field, end) = if cursor.eat("(") {
        cursor.eat("pub");
        ("0", ")")
    } else {
        cursor.expect("{")?;
        cursor.eat("pub");
        let field = cursor.name()?;
        cursor.expect(":")?;
        (field, "}")
    };
    cursor.expect("i64")?;
    cursor.eat(",");
    cursor.expect(end)?;
    Ok(field)
}

fn concrete(file: &ZirFile, scope: u32, name: &str, self_ty: Option<Ty>) -> Option<u32> using alloc: Alloc<'_> {
    if name == "Self" {
        return match self_ty {
            Some(Ty::Newtype(id)) => Some(id),
            _ => None,
        };
    }
    let id = named_item(file, scope, ItemKind::Struct, name)? as u32;
    shape(file, id)?;
    Some(id)
}

pub(super) fn type_in_scope<'a>(
    cursor: &mut Cursor<'a>,
    enums: &matching::Enums<'a>,
    file: &ZirFile,
    scope: u32,
    self_ty: Option<Ty>,
) -> Result<Ty, Error> using alloc: Alloc<'_> {
    if let Some(id) = concrete(file, scope, cursor.peek(), self_ty) {
        cursor.at += 1;
        return Ok(Ty::Newtype(id));
    }
    cursor.ty(enums)
}

impl<'a> Compiler<'a, '_> {
    fn method_scope(&self) -> u32 {
        namespace(self.file, self.frame().item)
    }

    pub(super) fn local_type(&mut self) -> Result<Ty, Error> using alloc: Alloc<'_> {
        let scope = self.method_scope();
        let self_ty = self.frame().method.map(|method| Ty::Newtype(method.id));
        type_in_scope(&mut self.cursor, &self.enums, self.file, scope, self_ty)
    }

    // Detect a type by its declaration, before the generic path handling for
    // enum constructors and scalar calls.
    pub(super) fn try_type_call(&mut self, name: &str) -> Result<Option<u32>, Error> using alloc: Alloc<'_> {
        let self_ty = self.frame().method.map(|method| Ty::Newtype(method.id));
        let Some(id) = concrete(self.file, self.method_scope(), name, self_ty) else { return Ok(None); };
        if self.cursor.eat("::") {
            let member = self.cursor.name()?;
            self.cursor.expect("(")?;
            let context = if name == "Self" { self.frame().method } else { None };
            return self.method_call(id, member, None, context).map(Some);
        }
        let field = shape(self.file, id).expect("validated struct shape");
        let end = if field == "0" && self.find_binding(name).is_none() && self.cursor.eat("(") {
            ")"
        } else if field != "0" && self.cursor.peek() == "{" && self.cursor.next_is(1, field) {
            self.cursor.expect("{")?;
            self.cursor.name()?;
            self.cursor.expect(":")?;
            "}"
        } else {
            return Ok(None);
        };
        let value = self.field_value()?;
        self.cursor.eat(",");
        self.cursor.expect(end)?;
        Ok(Some(self.emit(Op::NewtypePack, Ty::Newtype(id), &[value])))
    }

    pub(super) fn try_receiver_member(&mut self, place: u32, ty: Ty) -> Result<Option<u32>, Error> using alloc: Alloc<'_> {
        let id = match ty {
            Ty::Newtype(id) | Ty::SharedNewtypeRef(id) | Ty::MutNewtypeRef(id) => id,
            _ => return Ok(None),
        };
        if shape(self.file, id) == Some(self.cursor.peek()) && !self.cursor.next_is(1, "(") {
            self.cursor.at += 1;
            let value = self.emit(Op::LoadPlace, ty, &[place]);
            let op = if ty == Ty::Newtype(id) { Op::NewtypeField } else { Op::Read };
            return Ok(Some(self.emit(op, Ty::I64, &[value])));
        }
        let name = self.cursor.name()?;
        self.cursor.expect("(")?;
        let context = self.frame().method.filter(|context| context.id == id);
        self.method_call(id, name, Some(place), context).map(Some)
    }

    pub(super) fn try_field_assignment(&mut self) -> Result<bool, Error> using alloc: Alloc<'_> {
        if !identifier(self.cursor.peek()) || !self.cursor.next_is(1, ".") || !self.cursor.next_is(3, "=") {
            return Ok(false);
        }
        let place = self.lookup(self.cursor.peek())?;
        let ty = self.air.places[place as usize].ty;
        let id = match ty {
            Ty::Newtype(id) | Ty::MutNewtypeRef(id) => id,
            _ => return Err(self.cursor.unsupported()),
        };
        if !shape(self.file, id).is_some_and(|field| self.cursor.next_is(2, field)) {
            return Err(self.cursor.unsupported());
        }
        self.cursor.at += 4;
        let value = self.field_value()?;
        if ty == Ty::Newtype(id) {
            let wrapped = self.emit(Op::NewtypePack, ty, &[value]);
            self.emit(Op::StorePlace, Ty::Unit, &[place, wrapped]);
        } else {
            let reference = self.emit(Op::LoadPlace, ty, &[place]);
            self.emit(Op::Write, Ty::Unit, &[reference, value]);
        }
        self.cursor.expect(";")?;
        Ok(true)
    }

    fn field_value(&mut self) -> Result<u32, Error> using alloc: Alloc<'_> {
        let hint = self.literal_hint.replace(Ty::I64);
        let value = self.expression(0)?;
        self.literal_hint = hint;
        if self.air.tys[value as usize] != Ty::I64 { return Err(Error::Type { inst: value as usize }); }
        Ok(value)
    }

    fn method_call(&mut self, id: u32, name: &str, place: Option<u32>, context: Option<MethodContext>)
        -> Result<u32, Error> using alloc: Alloc<'_>
    {
        let Some((item, trait_item)) = self.resolve_method(id, name, context)? else {
            return Err(Error::UnknownName { token: self.cursor.position(), name: String::from_str(name) });
        };
        let signature = guard(signature(self.file, &self.enums, item, Some(Ty::Newtype(id)))?, alloc);
        let receiver = match place {
            Some(place) => {
                let expected = signature.params.first().filter(|param| param.name == "self")
                    .ok_or_else(|| self.cursor.unsupported())?.ty;
                let actual = self.air.places[place as usize].ty;
                let (op, ty) = match (actual, expected) {
                    (Ty::Newtype(_), Ty::Newtype(_)) => (Op::MovePlace, actual),
                    (Ty::Newtype(_), Ty::SharedNewtypeRef(_) | Ty::MutNewtypeRef(_)) => (Op::BorrowPlace, expected),
                    (Ty::MutNewtypeRef(_), Ty::SharedNewtypeRef(_) | Ty::MutNewtypeRef(_))
                    | (Ty::SharedNewtypeRef(_), Ty::SharedNewtypeRef(_)) => (Op::LoadPlace, actual),
                    _ => return Err(Error::Type { inst: self.air.ops.len() }),
                };
                Some(self.emit(op, ty, &[place]))
            }
            None => None,
        };
        self.invoke(
            item,
            Some(MethodContext { id, trait_item }),
            LinearGuard::dismiss(signature),
            receiver,
        )
    }

    fn resolve_method(&self, id: u32, name: &str, context: Option<MethodContext>)
        -> Result<Option<(usize, Option<usize>)>, Error> using alloc: Alloc<'_>
    {
        let scope = self.method_scope();
        let type_name = self.file.item_name_text(id as usize);
        let preferred = context.and_then(|context| context.trait_item);
        let mut inherent = None;
        let mut trait_method = None;
        let mut ambiguous_traits = false;
        for item in 0..self.file.item_count() {
            if self.file.item_kind[item] != ItemKind::Impl as u8 || self.file.item_parent[item] != scope {
                continue;
            }
            let mut cursor = guard(declaration(self.file, item), alloc);
            if !cursor.eat("impl") { continue; }
            let head = match cursor.name() {
                Ok(head) => head,
                Err(error) => {
                    error.drop_with(alloc);
                    continue;
                }
            };
            if cursor.eat("for") {
                if cursor.name()? != type_name || !cursor.eat("{") { continue; }
                let Some(trait_item) = named_item(self.file, scope, ItemKind::Trait, head) else { continue; };
                let Some(declared) = self.method_item(trait_item, name)? else { continue; };
                self.check_impl(item, trait_item, id)?;
                let method = self.method_item(item, name)?.unwrap_or(declared);
                if Some(trait_item) == preferred {
                    return Ok(Some((method, Some(trait_item))));
                }
                ambiguous_traits |= trait_method.replace((method, Some(trait_item))).is_some();
            } else if head == type_name && cursor.eat("{") {
                if let Some(method) = self.method_item(item, name)? {
                    if inherent.replace((method, None)).is_some() { return Err(self.cursor.unsupported()); }
                }
            }
        }
        if inherent.is_none() && ambiguous_traits { return Err(self.cursor.unsupported()); }
        Ok(inherent.or(trait_method))
    }

    fn method_item(&self, owner: usize, name: &str) -> Result<Option<usize>, Error> using alloc: Alloc<'_> {
        let mut items = self.methods(owner).filter(|&item| self.file.item_name_text(item) == name);
        let item = items.next();
        if items.next().is_some() { return Err(self.cursor.unsupported()); }
        Ok(item)
    }

    fn methods(&self, owner: usize) -> impl Iterator<Item = usize> + '_ {
        (0..self.file.item_count()).filter(move |&item| self.file.item_parent[item] == owner as u32
            && self.file.item_kind[item] == ItemKind::Fn as u8)
    }

    fn check_impl(&self, implementation: usize, trait_item: usize, id: u32) -> Result<(), Error> using alloc: Alloc<'_> {
        let receiver = Some(Ty::Newtype(id));
        for item in self.methods(trait_item) {
            let declared = guard(signature(self.file, &self.enums, item, receiver)?, alloc);
            let name = self.file.item_name_text(item);
            let Some(method) = self.method_item(implementation, name)? else {
                if declared.body.peek() == "{" { continue; }
                return Err(Error::InvalidItem(implementation));
            };
            let defined = guard(signature(self.file, &self.enums, method, receiver)?, alloc);
            if defined.body.peek() != "{" || declared.return_ty != defined.return_ty
                || declared.ordinary != defined.ordinary
                || !declared.params.iter().map(|p| (p.name == "self", p.ty))
                    .eq(defined.params.iter().map(|p| (p.name == "self", p.ty)))
            {
                return Err(Error::InvalidItem(method));
            }
        }
        for item in self.methods(implementation) {
            if self.method_item(trait_item, self.file.item_name_text(item))?.is_none() {
                return Err(Error::InvalidItem(item));
            }
        }
        Ok(())
    }
}
