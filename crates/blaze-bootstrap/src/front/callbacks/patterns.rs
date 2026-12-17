//! Pattern bindings consume the same places as explicit field and dereference expressions.

use super::{
    BodyView, BootstrapWorld, Buffer, CheckError, Checked, Def, Flow, Limit, Malformed, Name,
    PNode, PTy, Pat, PatId, index,
};

impl Flow<'_> {
    pub(super) fn bind(
        &mut self, world: &BootstrapWorld<'_, '_>, body: &BodyView<'_>, proof: &Checked<'_>, pats: &[Pat],
        pat: PatId, source: usize, ty: PTy,
    ) -> Result<(), CheckError> {
        let types = proof.types.view();
        let mut work = Buffer::from_slice_in(&[(pat, source, ty)], self.scratch);
        let mut names = Buffer::<(Name, usize)>::new_in(self.scratch);
        let mut alternatives = false;
        let mut remaining = pats.len();
        while let Some((id, mut place, incoming)) = work.pop() {
            remaining = remaining.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
            let bad = CheckError::Malformed(Malformed::Pat(id));
            let pat = *pats.get(id.ix()).ok_or(bad)?;
            let matched = *proof.pat_ty.get(id.ix()).ok_or(bad)?;
            if destructures(pat) {
                place = self.peel(place, incoming, proof)?;
            }
            match pat {
                Pat::Bind { ann, name, sub, .. } => {
                    let dest = self.binding(id)?;
                    let local = *proof.local_ty.get(id.ix()).ok_or(bad)?;
                    let borrowed = matches!(types.node(local)?, PNode::Ref(_, inner) if inner == matched);
                    if ann.by_ref.is_some() || borrowed {
                        self.borrow(place, dest);
                    } else {
                        self.copy(place, dest);
                    }
                    if alternatives {
                        names.push((name, dest));
                    }
                    if let Some(child) = sub {
                        work.push((child, place, incoming));
                    }
                }
                Pat::Ref { inner, .. } => {
                    let PNode::Ref(_, ty) = types.node(matched)? else { return Err(bad) };
                    work.push((inner, self.deref(place)?, ty));
                }
                Pat::Or { alts } => {
                    alternatives = true;
                    for &alt in body.pat_lists.get(alts.range()).ok_or(bad)? {
                        work.push((alt, place, incoming));
                    }
                }
                Pat::Slice { elems, rest } => {
                    let (PNode::Array(elem, _) | PNode::Slice(elem)) = types.node(matched)? else {
                        return Err(bad);
                    };
                    let slot = self.field(place, Name::of_index(0))?;
                    for (i, &child) in body.pat_lists.get(elems.range()).ok_or(bad)?.iter().enumerate() {
                        if Some(index(i)?) == rest {
                            work.push((child, place, matched));
                        } else {
                            work.push((child, slot, elem));
                        }
                    }
                }
                Pat::Tuple { .. } | Pat::TupleStruct { .. } | Pat::Struct { .. } | Pat::Record { .. } => {
                    let shape = types.node(matched)?;
                    let adt = if let PNode::Adt(key, args) = shape {
                        let def = world.adt_view(key).ok_or(bad)?;
                        let variant = if def.kind == blaze_typeck::AdtKind::Enum {
                            let row = proof.pat_defs.column::<0>().binary_search(&id).map_err(|_| bad)?;
                            let Def::Ctor { variant, .. } = *proof.pat_defs.column::<1>().get(row).ok_or(bad)?
                                else { return Err(bad) };
                            variant
                        } else {
                            0
                        };
                        let fields = def.variants.get(crate::index(variant)).ok_or(bad)?.fields;
                        Some((def.types, def.fields.get(fields.range()).ok_or(bad)?, types.list(args)?))
                    } else {
                        None
                    };
                    let mut project = |name: Name, pos: Option<u32>, child: PatId| -> Result<(), CheckError> {
                        let mut slot = self.field(place, name)?;
                        let mut ty = *proof.pat_ty.get(child.ix()).ok_or(bad)?;
                        if destructures(*pats.get(child.ix()).ok_or(bad)?) {
                            // pat_ty has already peeled references. Recover the incoming
                            // field type, including references around an ADT parameter.
                            if let Some((decl, fields, args)) = adt {
                                let mut field = fields.iter().find(|f| f.name == name).ok_or(bad)?.ty;
                                while let PNode::Ref(_, inner) = decl.node(field)? {
                                    if inner >= field { return Err(bad); }
                                    slot = self.deref(slot)?;
                                    field = inner;
                                }
                                if let PNode::Param(i) = decl.node(field)? {
                                    ty = *args.get(crate::index(i)).ok_or(bad)?;
                                }
                            } else if let PNode::Tuple(list) | PNode::Record(_, list) = shape {
                                let i = if let PNode::Record(schema, _) = shape {
                                    types.record_field_index(schema, name).ok_or(bad)?
                                } else {
                                    pos.ok_or(bad)?
                                };
                                ty = *types.list(list)?.get(crate::index(i)).ok_or(bad)?;
                            }
                        }
                        work.push((child, slot, ty));
                        Ok(())
                    };
                    if let Pat::Tuple { elems, rest } | Pat::TupleStruct { elems, rest, .. } = pat {
                        let count = if let PNode::Tuple(list) = shape {
                            list.len
                        } else {
                            index(adt.ok_or(bad)?.1.len())?
                        };
                        let skipped = count.checked_sub(elems.len).ok_or(bad)?;
                        for (i, &child) in body.pat_lists.get(elems.range()).ok_or(bad)?.iter().enumerate() {
                            let mut i = index(i)?;
                            if rest.is_some_and(|r| i >= r) {
                                i = i.checked_add(skipped).ok_or(bad)?;
                            }
                            project(Name::of_index(i), Some(i), child)?;
                        }
                    } else if let Pat::Struct { fields, .. } | Pat::Record { fields, .. } = pat {
                        for field in body.field_pats.get(fields.range()).ok_or(bad)? {
                            project(field.name, None, field.pat)?;
                        }
                    }
                }
                Pat::Missing | Pat::Wild | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_)
                | Pat::Range { .. } | Pat::Regex { .. } => {}
            }
        }
        // Only or-pattern alternatives may bind the same local more than once.
        names.sort_unstable_by_key(|row| row.0);
        for (&(name, a), &(next, b)) in names.iter().zip(names.iter().skip(1)) {
            if name == next {
                self.alias(a, b);
            }
        }
        Ok(())
    }
}

fn destructures(pat: Pat) -> bool {
    matches!(pat, Pat::Tuple { .. } | Pat::TupleStruct { .. } | Pat::Struct { .. }
        | Pat::Record { .. } | Pat::Slice { .. })
}
