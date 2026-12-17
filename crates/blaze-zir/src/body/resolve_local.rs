//! Lookup through the items declared in a body's own block scopes.

use blaze_hash::cap::Map;
use blaze_own::Alloc;
use parser::SyntaxKind::{CONST, FN, STATIC, STRUCT, USE};

use super::ValueName;
use super::form::{BadRow, LocalItem, NameIdx, ScopeId};
use super::view::{TextAt, ZirBodyView};
use crate::scratch::{Guarded, guard};

/// Only declarations in the value namespace can stop a pattern's lookup. A function
/// shadows outer values too, though its name remains a binding in a pattern.
pub(super) fn value(
    v: &ZirBodyView<'_>, item: LocalItem, name: NameIdx,
) -> Result<Option<ValueName>, TextAt> {
    let kind = item.syntax;
    Ok(if kind == u16::from(CONST) {
        Some(ValueName::Const)
    } else if kind == u16::from(STATIC) {
        Some(ValueName::Static)
    } else if kind == u16::from(FN) {
        Some(ValueName::Nothing)
    } else if kind == u16::from(STRUCT) {
        // Start after the parsed name, so attributes, comments and raw names cannot
        // masquerade as the keyword or the beginning of the constructor.
        let end = v.name_range(name)?.raw().end;
        let offset = end.checked_sub(item.range.raw().start).ok_or(TextAt::Malformed(item.range))?;
        let offset = usize::try_from(offset).map_err(|_| TextAt::Malformed(item.range))?;
        let tail = v.text_at(item.range)?.get(offset..).ok_or(TextAt::Malformed(item.range))?;
        struct_shape(tail)
    } else {
        None
    })
}

fn struct_shape(tail: &str) -> Option<ValueName> {
    use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind as T, tokenize};

    let mut angles = 0u32;
    let mut groups = 0u32;
    let mut minus = false;
    let mut in_where = false;
    let mut semi = false;
    for token in tokenize(tail, FrontmatterAllowed::No, Cpu::BASELINE) {
        let k = token.kind;
        if matches!(k, T::Whitespace | T::LineComment { .. } | T::BlockComment { .. }) {
            continue;
        }
        semi = k == T::Semi;
        if angles == 0 && !in_where {
            if k == T::OpenParen {
                return Some(ValueName::TupleCtor);
            }
            // A unit struct can also end in a where clause. Its last token is
            // still a semicolon, unlike a braced struct's closing brace.
            in_where = k != T::Lt;
        }
        if groups == 0 && k == T::Lt {
            angles = angles.checked_add(1)?;
        } else if groups == 0 && k == T::Gt && !minus {
            angles = angles.saturating_sub(1);
        } else if matches!(k, T::OpenParen | T::OpenBrace | T::OpenBracket) {
            groups = groups.checked_add(1)?;
        } else if matches!(k, T::CloseParen | T::CloseBrace | T::CloseBracket) {
            groups = groups.saturating_sub(1);
        }
        minus = k == T::Minus;
    }
    semi.then_some(ValueName::UnitStruct)
}

/// Built lazily once per visited block while settling patterns or replaying their reads.
/// The second table records whether the indexed block contains imports.
pub(super) struct Items<'a> {
    values: Guarded<'a, Map<(u32, u64), ValueName>>,
    imports: Guarded<'a, Map<u32, bool>>,
}

impl<'a> Items<'a> {
    pub(super) fn new(alloc: Alloc<'a>) -> Self {
        Self { values: guard(Map::new(), alloc), imports: guard(Map::new(), alloc) }
    }

    /// Nearest value and whether any strictly inner block can shadow it by import.
    pub(super) fn lookup(
        &mut self, v: &ZirBodyView<'_>, scope: ScopeId, name: u64,
    ) -> Result<(Option<(ScopeId, ValueName)>, bool), TextAt> using alloc: Alloc<'a> {
        let mut at = Some(scope);
        let mut uses = false;
        for _ in 0..=v.scopes.len() {
            let Some(s) = at else { return Ok((None, uses)) };
            let block = v.scope(s)?;
            let has_uses = if let Some(&cached) = self.imports.get(&s.0) {
                cached
            } else {
                let mut found = false;
                for &row in v.rows(block.items)? {
                    let item = super::block_uses::scoped_item(v, row, s)?;
                    if item.syntax == u16::from(USE) {
                        found = true;
                    } else if let Some(n) = item.name {
                        if let Some(answer) = value(v, item, n)? {
                            let key = (s.0, v.name(n)?);
                            if !self.values.contains_key(&key) {
                                self.values.insert(key, answer);
                            }
                        }
                    }
                }
                self.imports.insert(s.0, found);
                found
            };
            if let Some(&answer) = self.values.get(&(s.0, name)) {
                return Ok((Some((s, answer)), uses));
            }
            uses |= has_uses;
            at = block.parent;
        }
        Err(TextAt::Row(BadRow { column: "scopes", tag: u16::MAX }))
    }
}

#[cfg(test)]
mod tests {
    use super::{ValueName, struct_shape};

    #[test]
    fn constructor_shape_ignores_comment_delimiters_and_nested_generics() {
        assert_eq!(struct_shape(" /* ( */ ;"), Some(ValueName::UnitStruct));
        assert_eq!(struct_shape("<F: Fn() -> u8> // ;\n (F);"), Some(ValueName::TupleCtor));
        assert_eq!(struct_shape(" /* ; */ { field: u8 }"), None);
    }
}
