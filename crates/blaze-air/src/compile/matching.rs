use alloc::vec;
use alloc::vec::Vec;
use blaze_zir::{ItemKind, ZirFile, ZirTag};

use super::{Binding, Compiler, Cursor, identifier};
use crate::{Error, Op, Ty};

// Built-in generic sums have identities determined by their scalar arguments.
// User enum identities are source item indices, bounded by the source length.
const RESULT: u32 = u32::MAX - 31;
const OPTION: u32 = u32::MAX - 15;
const SCALARS: [Ty; 4] = [Ty::Unit, Ty::I64, Ty::U64, Ty::Bool];

struct Variant<'a> {
    name: &'a str,
    fields: Vec<Ty>,
}

struct Enum<'a> {
    id: u32,
    name: &'a str,
    variants: Vec<Variant<'a>>,
}

#[derive(Clone, Copy)]
struct VariantView<'a> {
    name: &'a str,
    fields: &'a [Ty],
}

enum Variants<'a> {
    Declared(&'a [Variant<'a>]),
    Builtin([VariantView<'a>; 2]),
}

impl<'a> Variants<'a> {
    fn len(&self) -> usize {
        match self {
            Self::Declared(variants) => variants.len(),
            Self::Builtin(variants) => variants.len(),
        }
    }

    fn get(&self, index: usize) -> VariantView<'a> {
        match *self {
            Self::Declared(variants) => {
                let variant = &variants[index];
                VariantView { name: variant.name, fields: &variant.fields }
            }
            Self::Builtin(variants) => variants[index],
        }
    }

    fn find(&self, name: &str) -> Option<(usize, VariantView<'a>)> {
        (0..self.len()).map(|index| (index, self.get(index)))
            .find(|(_, variant)| variant.name == name)
    }
}

pub(super) struct Enums<'a>(Vec<Enum<'a>>);

fn scalar(ty: Ty) -> Option<u32> {
    SCALARS.iter().position(|&scalar| scalar == ty).map(|i| i as u32)
}

impl<'a> Enums<'a> {
    pub(super) fn new(file: &'a ZirFile) -> Self {
        let mut enums = Vec::new();
        for i in 0..file.item_count() {
            if file.item_kind[i] != ItemKind::Enum as u8 { continue; }
            let range = file.item_sig_tokens[i];
            let mut cursor = Cursor::new(file, range.start, range.end);
            if let Ok(declaration) = Self::declaration(&mut cursor, i as u32, file.item_name_text(i)) {
                enums.push(declaration);
            }
        }
        Self(enums)
    }

    fn declaration(cursor: &mut Cursor<'a>, id: u32, name: &'a str) -> Result<Enum<'a>, Error> {
        cursor.eat("pub");
        cursor.expect("enum")?;
        cursor.name()?;
        cursor.expect("{")?;
        let mut variants = Vec::new();
        let empty = Self(Vec::new());
        while !cursor.eat("}") {
            let name = cursor.name()?;
            let mut fields = Vec::new();
            if cursor.eat("(") {
                while !cursor.eat(")") {
                    let ty = cursor.ty(&empty)?;
                    if scalar(ty).is_none() { return Err(cursor.unsupported()); }
                    fields.push(ty);
                    if !cursor.eat(",") {
                        cursor.expect(")")?;
                        break;
                    }
                }
            }
            if variants.iter().any(|v: &Variant<'_>| v.name == name) {
                return Err(Error::DuplicateName { token: cursor.position() });
            }
            variants.push(Variant { name, fields });
            if !cursor.eat(",") {
                cursor.expect("}")?;
                break;
            }
        }
        Ok(Enum { id, name, variants })
    }

    pub(super) fn parse_type(&self, cursor: &mut Cursor<'a>) -> Result<Ty, Error> {
        if let Some(id) = self.named(cursor.peek()) {
            cursor.at += 1;
            return Ok(Ty::Enum(id));
        }
        let is_result = match cursor.peek() {
            "Result" => true,
            "Option" => false,
            _ => return Err(cursor.unsupported()),
        };
        cursor.at += 1;
        cursor.expect("<")?;
        let ok = scalar(cursor.ty(self)?).ok_or_else(|| cursor.unsupported())?;
        let id = if is_result {
            cursor.expect(",")?;
            let err = scalar(cursor.ty(self)?).ok_or_else(|| cursor.unsupported())?;
            RESULT + ok + 4 * err
        } else {
            OPTION + ok
        };
        cursor.expect(">")?;
        Ok(Ty::Enum(id))
    }

    fn named(&self, name: &str) -> Option<u32> {
        self.0.iter().find(|e| e.name == name).map(|e| e.id)
    }

    fn variants(&self, id: u32) -> Option<Variants<'_>> {
        static FIELDS: [[Ty; 1]; 4] = [[Ty::Unit], [Ty::I64], [Ty::U64], [Ty::Bool]];
        match id {
            RESULT..OPTION => {
                let i = (id - RESULT) as usize;
                Some(Variants::Builtin([
                    VariantView { name: "Ok", fields: &FIELDS[i % 4] },
                    VariantView { name: "Err", fields: &FIELDS[i / 4] },
                ]))
            }
            OPTION..=u32::MAX => {
                let payload = FIELDS.get((id - OPTION) as usize)?;
                Some(Variants::Builtin([
                    VariantView { name: "None", fields: &[] },
                    VariantView { name: "Some", fields: payload },
                ]))
            }
            _ => self.0.iter().find(|e| e.id == id).map(|e| Variants::Declared(&e.variants)),
        }
    }

    pub(super) fn try_spec(&self, ty: Ty) -> Option<(u32, Ty)> {
        let Ty::Enum(id) = ty else { return None; };
        let variants = self.variants(id)?;
        if variants.len() != 2 {
            return None;
        }
        let names = (variants.get(0).name, variants.get(1).name);
        let success = match names {
            ("Ok", "Err") | ("Some", "None") => 0,
            ("Err", "Ok") | ("None", "Some") => 1,
            _ => return None,
        };
        match variants.get(success).fields {
            &[ty] => Some((success as u32, ty)),
            _ => None,
        }
    }

    pub(super) fn residual(&self, input: Ty, output: Ty) -> Option<(u32, u32, Option<Ty>)> {
        let failure = |ty| {
            let Ty::Enum(id) = ty else { return None; };
            let (success, _) = self.try_spec(ty)?;
            let tag = 1 - success;
            let variants = self.variants(id)?;
            let variant = variants.get(tag as usize);
            let payload = match variant.fields {
                &[ty] if variant.name == "Err" => Some(ty),
                &[] if variant.name == "None" => None,
                _ => return None,
            };
            Some((tag, variant.name, payload))
        };
        let (input_tag, input_kind, input_payload) = failure(input)?;
        let (output_tag, output_kind, output_payload) = failure(output)?;
        if input_kind == output_kind && input_payload == output_payload {
            Some((input_tag, output_tag, input_payload))
        } else {
            None
        }
    }
}

enum FieldPattern<'a> {
    Bind(&'a str),
    Ignore,
    Literal(u32),
}

enum Pattern<'a> {
    Variant { tag: usize, fields: Vec<FieldPattern<'a>> },
    Value(FieldPattern<'a>),
}

impl<'a> Compiler<'a> {
    pub(super) fn try_enum_constructor(&mut self, name: &str) -> Result<Option<u32>, Error> {
        let hint = self.literal_hint.filter(|ty| matches!(ty, Ty::Enum(_)))
            .unwrap_or(self.frame().return_ty);
        let Ty::Enum(expected) = hint else {
            return self.qualified_enum_constructor(name);
        };
        if self.cursor.peek() == "::" {
            if self.enums.named(name).is_some() {
                return self.qualified_enum_constructor(name);
            }
            if (name == "Result" && (RESULT..OPTION).contains(&expected))
                || (name == "Option" && expected >= OPTION)
            {
                self.cursor.expect("::")?;
                let variant = self.cursor.name()?;
                return self.enum_constructor(expected, variant).map(Some);
            }
            return Ok(None);
        }
        if (RESULT..OPTION).contains(&expected) && matches!(name, "Ok" | "Err")
            || expected >= OPTION && matches!(name, "Some" | "None")
        {
            return self.enum_constructor(expected, name).map(Some);
        }
        Ok(None)
    }

    fn qualified_enum_constructor(&mut self, name: &str) -> Result<Option<u32>, Error> {
        if let Some(id) = self.enums.named(name) {
            if self.cursor.eat("::") {
                let variant = self.cursor.name()?;
                return self.enum_constructor(id, variant).map(Some);
            }
        }
        Ok(None)
    }

    fn enum_constructor(&mut self, id: u32, name: &str) -> Result<u32, Error> {
        let enums = self.enums;
        let variants = enums.variants(id).ok_or_else(|| self.cursor.unsupported())?;
        let (tag, variant) = variants.find(name)
            .ok_or_else(|| self.cursor.unsupported())?;
        let ty = Ty::Enum(id);
        let mut value = self.emit(Op::EnumStart, ty, &[tag as u32]);
        if !variant.fields.is_empty() {
            self.cursor.expect("(")?;
            for (index, &field) in variant.fields.iter().enumerate() {
                if index != 0 { self.cursor.expect(",")?; }
                let hint = self.literal_hint.replace(field);
                let payload = self.expression(0)?;
                self.literal_hint = hint;
                if self.air.tys[payload as usize] != field {
                    return Err(Error::Type { inst: payload as usize });
                }
                value = self.emit(Op::EnumAppend, ty, &[value, payload]);
            }
            self.cursor.eat(",");
            self.cursor.expect(")")?;
        }
        Ok(value)
    }

    fn field_pattern(&mut self, ty: Ty) -> Result<FieldPattern<'a>, Error> {
        if self.cursor.eat("_") {
            return Ok(FieldPattern::Ignore);
        }
        if ty == Ty::Unit && self.cursor.peek() == "(" && self.cursor.next_is(1, ")") {
            self.cursor.at += 2;
            return Ok(FieldPattern::Ignore);
        }
        if identifier(self.cursor.peek()) {
            return Ok(FieldPattern::Bind(self.cursor.name()?));
        }
        if matches!(self.cursor.peek(), "true" | "false" | "-")
            || self.cursor.peek().starts_with(|c: char| c.is_ascii_digit())
        {
            let hint = self.literal_hint.replace(ty);
            let literal = self.prefix()?;
            self.literal_hint = hint;
            if self.air.tys[literal as usize] != ty {
                return Err(Error::Type { inst: literal as usize });
            }
            return Ok(FieldPattern::Literal(literal));
        }
        Err(self.cursor.unsupported())
    }

    fn match_pattern(&mut self, ty: Ty, variants: &Variants<'_>) -> Result<Pattern<'a>, Error> {
        if let Ty::Enum(id) = ty {
            if self.cursor.peek() != "_" && identifier(self.cursor.peek()) {
                let first = self.cursor.name()?;
                let qualified = self.cursor.eat("::");
                let name = if qualified {
                    if !(self.enums.named(first) == Some(id)
                        || first == "Result" && (RESULT..OPTION).contains(&id)
                        || first == "Option" && id >= OPTION)
                    {
                        return Err(self.cursor.unsupported());
                    }
                    self.cursor.name()?
                } else {
                    first
                };
                if let Some((tag, variant)) = variants.find(name) {
                    let mut fields = Vec::new();
                    if !variant.fields.is_empty() {
                        self.cursor.expect("(")?;
                        for (index, &ty) in variant.fields.iter().enumerate() {
                            if index != 0 { self.cursor.expect(",")?; }
                            fields.push(self.field_pattern(ty)?);
                        }
                        self.cursor.eat(",");
                        self.cursor.expect(")")?;
                    }
                    return Ok(Pattern::Variant { tag, fields });
                }
                if !qualified {
                    return Ok(Pattern::Value(FieldPattern::Bind(name)));
                }
                return Err(self.cursor.unsupported());
            }
        }
        self.field_pattern(ty).map(Pattern::Value)
    }

    fn match_filter(&mut self, condition: u32) -> u32 {
        let branch = self.emit(Op::Branch, Ty::Unit, &[condition, 0, 0]);
        let yes = self.start_block();
        self.patch(branch, 1, yes);
        branch
    }

    fn match_binding(&mut self, name: &'a str, ty: Ty, value: u32, scope: usize) -> Result<(), Error> {
        if self.bindings[scope..].iter().any(|binding| binding.name == name) {
            return Err(Error::DuplicateName { token: self.cursor.position() });
        }
        let place = self.place(ty, false, None);
        self.emit(Op::StorePlace, Ty::Unit, &[place, value]);
        self.bindings.push(Binding { name, place });
        Ok(())
    }

    fn last_arm(&self) -> bool {
        let start = self.cursor.position() as u32;
        let view = self.file.view();
        let first = view.inst_tokens.partition_point(|range| range.start < start);
        let Some((_, range)) = view.tags[first..].iter().zip(&view.inst_tokens[first..])
            .take_while(|(_, range)| range.start == start)
            .find(|(tag, _)| **tag == ZirTag::MatchArm as u8)
        else { return false; };
        let next = self.cursor.tokens[self.cursor.at..]
            .partition_point(|token| token.index < range.end as usize);
        self.cursor.next_is(next, "}")
    }

    pub(super) fn match_expression(&mut self) -> Result<u32, Error> {
        let scrutinee = self.expression(0)?;
        let ty = self.air.tys[scrutinee as usize];
        let enums = self.enums;
        let (discriminant, variants) = if let Ty::Enum(id) = ty {
            let variants = enums.variants(id).ok_or_else(|| self.cursor.unsupported())?;
            (Some(self.emit(Op::Discriminant, Ty::I64, &[scrutinee])), variants)
        } else {
            (None, Variants::Declared(&[]))
        };
        self.cursor.expect("{")?;
        let slot = self.place(Ty::Unit, true, None);
        let scope = self.bindings.len();
        let mut result = None;
        let mut joins = Vec::new();
        let mut covered = vec![false; if ty == Ty::Bool { 2 } else { variants.len() }];
        let mut exhaustive = false;
        let mut catch_all = false;
        let mut last_value = scrutinee;
        while !self.cursor.eat("}") {
            let last_arm = self.last_arm();
            let pattern = self.match_pattern(ty, &variants)?;
            let guarded = self.cursor.eat("if");
            let mut failed_tests = Vec::new();
            let mut arm_bindings = Vec::new();
            match pattern {
                Pattern::Variant { tag, fields } => {
                    if !guarded && fields.iter().all(|f| !matches!(f, FieldPattern::Literal(_))) {
                        covered[tag] = true;
                        exhaustive = last_arm && covered.iter().all(|&covered| covered);
                    }
                    if !exhaustive {
                        let tag = self.constant(tag as i64, Ty::I64);
                        let condition = self.emit(Op::Eq, Ty::Bool, &[discriminant.expect("enum pattern"), tag]);
                        failed_tests.push(self.match_filter(condition));
                    }
                    for (field, pattern) in fields.into_iter().enumerate() {
                        if matches!(pattern, FieldPattern::Ignore) { continue; }
                        let field_ty = variants.get(tag).fields[field];
                        let value = self.emit(Op::Payload, field_ty, &[scrutinee, field as u32]);
                        match pattern {
                            FieldPattern::Literal(literal) => {
                                let condition = self.emit(Op::Eq, Ty::Bool, &[value, literal]);
                                failed_tests.push(self.match_filter(condition));
                            }
                            FieldPattern::Bind(name) => arm_bindings.push((name, field_ty, value)),
                            FieldPattern::Ignore => unreachable!(),
                        }
                    }
                }
                Pattern::Value(FieldPattern::Literal(literal)) => {
                    if ty == Ty::Bool && !guarded {
                        covered[self.air.operands(literal as usize)[0] as usize] = true;
                        exhaustive = last_arm && covered.iter().all(|&covered| covered);
                    }
                    if !exhaustive {
                        let condition = self.emit(Op::Eq, Ty::Bool, &[scrutinee, literal]);
                        failed_tests.push(self.match_filter(condition));
                    }
                }
                Pattern::Value(FieldPattern::Bind(name)) => {
                    catch_all |= !guarded;
                    arm_bindings.push((name, ty, scrutinee));
                }
                Pattern::Value(FieldPattern::Ignore) => catch_all |= !guarded,
            }
            if catch_all && failed_tests.is_empty() && !guarded {
                exhaustive = last_arm;
                if !exhaustive {
                    let always = self.constant(1, Ty::Bool);
                    failed_tests.push(self.match_filter(always));
                }
            }
            for (name, ty, value) in arm_bindings {
                self.match_binding(name, ty, value, scope)?;
            }
            let guard_branch = if guarded {
                let guard = self.condition()?;
                let branch = self.emit(Op::Branch, Ty::Unit, &[guard, 0, 0]);
                let yes = self.start_block();
                self.patch(branch, 1, yes);
                Some(branch)
            } else {
                None
            };
            self.cursor.expect("=>")?;
            let block_like = matches!(self.cursor.peek(), "{" | "if" | "match" | "unsafe");
            last_value = self.expression(0)?;
            if !self.terminated {
                let arm_ty = self.air.tys[last_value as usize];
                if *result.get_or_insert(arm_ty) != arm_ty {
                    return Err(Error::Type { inst: last_value as usize });
                }
                self.cleanup(scope);
                self.emit(Op::StorePlace, Ty::Unit, &[slot, last_value]);
                joins.push(self.emit(Op::Jump, Ty::Unit, &[0]));
            }
            if !self.cursor.eat(",") && !block_like && self.cursor.peek() != "}" {
                self.cursor.expect(",")?;
            }
            let guard_failed = if let Some(guard) = guard_branch {
                let no = self.start_block();
                self.patch(guard, 2, no);
                self.cleanup(scope);
                Some(self.emit(Op::Jump, Ty::Unit, &[0]))
            } else {
                None
            };
            self.bindings.truncate(scope);
            if !exhaustive {
                if self.cursor.peek() == "}" {
                    return Err(Error::Syntax { token: self.cursor.position(), expected: "exhaustive match arm" });
                }
                let next = self.start_block();
                for branch in failed_tests {
                    self.patch(branch, 2, next);
                }
                if let Some(jump) = guard_failed {
                    self.patch(jump, 0, next);
                }
            }
        }
        if !exhaustive {
            return Err(Error::Syntax { token: self.cursor.position(), expected: "exhaustive match arm" });
        }
        let Some(ty) = result else { return Ok(last_value); };
        self.air.places[slot as usize].ty = ty;
        let merge = self.start_block();
        for jump in joins {
            self.patch(jump, 0, merge);
        }
        let value = self.emit(Op::LoadPlace, ty, &[slot]);
        self.emit(Op::StorageDead, Ty::Unit, &[slot]);
        Ok(value)
    }
}
