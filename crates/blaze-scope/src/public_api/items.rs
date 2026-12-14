//! Ordinary declaration signatures. The binding table alone cannot distinguish
//! two different types or signatures under the same key.

use blaze_hash::HashSet;
use blaze_id::ItemKey;
use blaze_own::{AVec, Alloc, String};
use blaze_surface::{BuildError, ImplFlags, ItemKind, WrittenVis};

use super::{Declaration, MemberView, encode};
use crate::resolve::CrateNames;
use crate::task::{item_attrs, unraw};

pub(super) fn project<'a, 'b>(
    names: &CrateNames<'a>,
    public: &HashSet<ItemKey, Alloc<'b>>,
    rows: &mut AVec<'b, AVec<'b, u8>>,
    alloc: Alloc<'b>,
) -> Result<(), BuildError> {
    // The enclosing writer sorts encoded rows. Traverse only reachable keys,
    // once even when both a type and its constructor are exported.
    let mut positions = AVec::new_in(alloc);
    for &key in public.iter() {
        // Modules and synthetic bindings need not have an outline item.
        let Some(&(source, at)) = names.tables.texts.get(&key) else { continue };
        let missing = BuildError::BadIndex { table: "public item outline", index: source.item.0 };
        let (whole, outline) = names.outline_at(at).ok_or(missing)?;
        let item = outline.items().get(source.item.at()).ok_or(missing)?;
        let kind = item.kind();
        let mut header = item.text(whole, item.signature).trim();
        let mut shape = String::new_in(alloc);
        let mut members = AVec::new_in(alloc);
        match kind {
            ItemKind::Function | ItemKind::Const | ItemKind::Static | ItemKind::TypeAlias | ItemKind::TraitAlias => {}
            ItemKind::Struct | ItemKind::Union | ItemKind::Enum => {
                let tuple = item.body.is_some_and(|body| item.text(whole, body).starts_with('('));
                if tuple {
                    let count = outline.children(Some(source.item)).count();
                    while positions.len() < count {
                        let index = positions.len();
                        positions.push(blaze_own::format_in!(alloc, "{index}"));
                    }
                }
                let mut position = 0usize;
                let mut restricted = false;
                for (_, child) in outline.children(Some(source.item)) {
                    if !item_attrs(&names.cfg, outline, child, whole, alloc).cfg_ok {
                        continue;
                    }
                    let member_kind = child.kind();
                    let name = match member_kind {
                        ItemKind::Field => {
                            // A private tuple field still consumes a public field index.
                            let index = position;
                            position += 1;
                            if !matches!(child.visibility, WrittenVis::Pub) {
                                restricted = true;
                                continue;
                            }
                            match child.name {
                                Some(name) => unraw(child.text(whole, name)),
                                None => positions.get(index).ok_or(missing)?.as_str(),
                            }
                        }
                        ItemKind::Variant => unraw(child.text(whole, child.name.ok_or(missing)?)),
                        _ => continue,
                    };
                    // A variant's fields and discriminant are part of its public shape.
                    members.push(MemberView { kind: member_kind, name, signature: child.range.of(whole).trim(), provided: false });
                }
                if let Some(body) = item.body {
                    // Distinguish unit, record and tuple constructors. A restricted
                    // field prevents construction without disclosing its name or type.
                    shape.push_str(header);
                    shape.push_str(match (tuple, restricted) {
                        (true, true) => "(..)",
                        (true, false) => "()",
                        (false, true) => " { .. }",
                        (false, false) => " {}",
                    });
                    if tuple {
                        // A tuple struct can have a where clause after its fields.
                        let tail = item.range.of(whole).get(body.to_usize().end..).ok_or(missing)?;
                        shape.push_str(tail.trim_end_matches(';').trim_end());
                    }
                    header = shape.as_str();
                }
            }
            _ => continue,
        }
        let row = Declaration {
            kind, self_key: Some(key), trait_key: None, header,
            flags: ImplFlags::NONE, blanket: false, members: &[],
        };
        rows.push(encode(row, &members, alloc)?);
    }
    Ok(())
}
