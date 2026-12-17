//! Canonical place-expression classifier and `Def::Static` / `UnsafeCell` no-stack-copy invariant.

use core::alloc::Allocator;

use blaze_own::{Alloc, Erased, cap::Vec};
use blaze_typeck::{Def, Expr, ExprId, ItemKey, Mutbl, PNode, PTy, PTys, PortableTys, UnOp};

use super::{BuildError, Lower, ground, ix, malformed};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum PlaceKind {
    Local,
    Static,
    Field,
    TupleField,
    Index,
    Deref,
}

pub(super) fn classify_place(expr: Expr, def: Option<Def>) -> Option<PlaceKind> {
    match expr {
        Expr::Local(_) => Some(PlaceKind::Local),
        Expr::Path(_) if matches!(def, Some(Def::Static(..))) => Some(PlaceKind::Static),
        Expr::Field { .. } => Some(PlaceKind::Field),
        Expr::TupleField { .. } => Some(PlaceKind::TupleField),
        Expr::Index { .. } => Some(PlaceKind::Index),
        Expr::Unary { op: UnOp::Deref, .. } => Some(PlaceKind::Deref),
        Expr::Missing
        | Expr::Lit(_)
        | Expr::Path(_)
        | Expr::Paren(_)
        | Expr::Block { .. }
        | Expr::If { .. }
        | Expr::Let { .. }
        | Expr::Match { .. }
        | Expr::Loop { .. }
        | Expr::Break { .. }
        | Expr::Continue { .. }
        | Expr::Return { .. }
        | Expr::Become { .. }
        | Expr::Call { .. }
        | Expr::MethodCall { .. }
        | Expr::Unary { op: UnOp::Not | UnOp::Neg, .. }
        | Expr::Binary { .. }
        | Expr::Assign { .. }
        | Expr::AssignOp { .. }
        | Expr::Ref { .. }
        | Expr::Cast { .. }
        | Expr::Tuple { .. }
        | Expr::Array { .. }
        | Expr::Repeat { .. }
        | Expr::Struct { .. }
        | Expr::Record { .. }
        | Expr::Closure { .. }
        | Expr::FormatArgs { .. }
        | Expr::Await(_)
        | Expr::Do(_)
        | Expr::Defer(_)
        | Expr::AsyncBlock { .. }
        | Expr::Underscore
        | Expr::OffsetOf { .. }
        | Expr::RawRef { .. }
        | Expr::OutRef { .. }
        | Expr::ConstBlock { .. }
        | Expr::Asm { .. } => None,
    }
}

/// Iterative structural Copy classification. The callback supplies trait facts for nominal
/// types, closures and generic parameters.
pub(crate) fn is_copy_pty<A: Allocator + Copy>(
    tys: PTys<'_>,
    ty: PTy,
    adt_is_copy: Option<&mut dyn FnMut(PTy) -> bool>,
    alloc: A,
) -> Result<bool, BuildError> {
    all_fields_trivial(tys, ty, false, adt_is_copy, alloc)
}

/// Structural no-drop check for symbolic AIR. Mutable references fail Copy but have no drop glue.
pub(crate) fn symbolic_needs_drop<A: Allocator + Copy>(
    tys: PTys<'_>,
    ty: PTy,
    alloc: A,
) -> Result<bool, BuildError> {
    Ok(!all_fields_trivial(tys, ty, true, None, alloc)?)
}

fn all_fields_trivial<A: Allocator + Copy>(
    tys: PTys<'_>,
    ty: PTy,
    no_drop: bool,
    adt_is_copy: Option<&mut dyn FnMut(PTy) -> bool>,
    alloc: A,
) -> Result<bool, BuildError> {
    let erased = Erased::new(alloc);
    with alloc = erased.handle() {
        trivial_fields(tys, ty, no_drop, adt_is_copy)
    }
}

fn trivial_fields(
    tys: PTys<'_>,
    ty: PTy,
    no_drop: bool,
    mut adt_is_copy: Option<&mut dyn FnMut(PTy) -> bool>,
) -> Result<bool, BuildError> using alloc: Alloc<'_> {
    let mut work = super::scratch(Vec::new(), alloc);
    let mut visited = super::scratch(Vec::new(), alloc);
    let mut next = Some(ty);
    while let Some(ty) = next.take().or_else(|| work.pop()) {
        let node = tys.node(ty).map_err(BuildError::Erasure)?;
        if matches!(node, PNode::Pat(..) | PNode::Array(..) | PNode::Slice(_)
            | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_)
            | PNode::Adt(..) | PNode::Closure { .. } | PNode::Param(_))
        {
            match visited.binary_search(&ty) {
                Ok(_) => continue,
                Err(at) => visited.insert_shift(at, ty),
            }
        }
        match node {
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Never
            | PNode::Ref(Mutbl::Not, _)
            | PNode::Ptr(..)
            | PNode::FnDef(..)
            | PNode::FnPtr(..) => {}
            PNode::Ref(Mutbl::Mut, _) | PNode::OutRef(_) | PNode::Str | PNode::Foreign(_) => {
                if !no_drop {
                    return Ok(false);
                }
            }
            PNode::Pat(base, _) => next = Some(base),
            PNode::Array(elem, len) => {
                // A known empty array drops no elements, but Copy still requires T: Copy.
                if !no_drop || !matches!(
                    tys.node(len).map_err(BuildError::Erasure)?,
                    PNode::ConstValue { bits: 0, .. }
                ) {
                    next = Some(elem);
                }
            }
            PNode::Slice(elem) if no_drop => next = Some(elem),
            PNode::Tuple(fields) | PNode::Record(_, fields) | PNode::Union(fields) => {
                work.extend_from_slice(
                    tys.list(fields).map_err(BuildError::Erasure)?,
                );
            }
            PNode::Adt(..) | PNode::Closure { .. } | PNode::Param(_) => {
                if no_drop || !adt_is_copy.as_mut().map_or(false, |query| query(ty)) {
                    return Ok(false);
                }
            }
            PNode::Slice(_)
            | PNode::Future(..)
            | PNode::Coroutine { .. }
            | PNode::Alias { .. }
            | PNode::Opaque(..)
            | PNode::Infer
            | PNode::Error
            | PNode::ConstValue { .. }
            | PNode::ConstParam(_)
            | PNode::Dynamic(_)
            | PNode::ExTrait(..)
            | PNode::ExProj { .. }
            | PNode::ExAuto(_) => return Ok(false),
        }
    }
    Ok(true)
}

impl<A: Allocator + Copy> Lower<'_, '_, '_, '_, '_, '_, '_, A> {
    pub(super) fn is_extern_weak_static(&self, item: ItemKey) -> bool {
        self.adts.static_item(item).map_or(false, |facts| facts.extern_weak)
    }

    pub(super) fn classify_place_expr(&self, expr: ExprId) -> Result<Option<PlaceKind>, BuildError> {
        let expr = self.unadjusted_parens(expr)?;
        let form = self.expr(expr)?;
        let def = if matches!(form, Expr::Path(_)) {
            self.expr_def(expr).filter(|&def| {
                !matches!(def, Def::Static(item, _) if self.is_extern_weak_static(item))
            })
        } else {
            None
        };
        Ok(classify_place(form, def))
    }

    pub(super) fn contains_interior_mut(&self, ty: PTy) -> Result<bool, BuildError> {
        with alloc = self.air.1 {
            self.check_interior_mut(ty)
        }
    }

    fn check_interior_mut(&self, ty: PTy) -> Result<bool, BuildError> using alloc: Alloc<'_> {
        let scratch = self.subst.scratch;
        // Keep field instantiation local to this query. The overlay preserves the ground ids.
        let mut types = PortableTys::over(self.subst.ground, scratch)
            .map_err(BuildError::Erasure)?;
        let facts = self.adts.facts();
        let mut work = super::scratch(Vec::new(), alloc);
        let mut visited = super::scratch(Vec::new(), alloc);
        work.push(ty);
        while let Some(ty) = work.pop() {
            match visited.binary_search(&ty) {
                Ok(_) => continue,
                Err(at) => visited.insert_shift(at, ty),
            }
            let view = types.view();
            match view.node(ty).map_err(BuildError::Erasure)? {
                PNode::Pat(base, _) | PNode::Array(base, _) | PNode::Slice(base) => work.push(base),
                PNode::Tuple(fields) | PNode::Record(_, fields) | PNode::Union(fields) => {
                    work.extend_from_slice(
                        view.list(fields).map_err(BuildError::Erasure)?,
                    );
                }
                PNode::Adt(item, args) => {
                    if facts.repr(item).map_err(super::missing_record)?.hide_niche {
                        return Ok(true);
                    }
                    let adt = self.adts.adt(item).ok_or(BuildError::NoAdt { adt: item })?;
                    let args = view.list(args).map_err(BuildError::Erasure)?;
                    let generics = usize::try_from(adt.generics)
                        .map_err(|_| malformed("an AIR ADT generic count outside usize"))?;
                    if args.len() != generics {
                        return Err(malformed("AIR ADT generic argument count"));
                    }
                    let owned_args = super::scratch(Vec::from_slice(args), alloc);
                    for (i, field) in adt.fields.iter().enumerate() {
                        let i = ix(i)?;
                        work.push(ground(adt.types, field.ty, &owned_args, &mut types, scratch, facts)
                            .map_err(|error| error.in_field(item, i))?);
                    }
                }
                PNode::Closure { owner, ordinal, args } => {
                    let closure = facts.closure(owner, ordinal).ok_or(malformed("AIR closure fields"))?;
                    let args = view.list(args).map_err(BuildError::Erasure)?;
                    let owned_args = super::scratch(Vec::from_slice(args), alloc);
                    work.push(ground(closure.types, closure.env, &owned_args, &mut types, scratch, facts)?);
                }
                PNode::Future(_, _, interior) => work.push(interior),
                PNode::Coroutine { owner, ordinal, args } => {
                    let coroutine = facts.coroutine(owner, ordinal)
                        .ok_or(malformed("AIR coroutine captures"))?;
                    let args = view.list(args).map_err(BuildError::Erasure)?;
                    let owned_args = super::scratch(Vec::from_slice(args), alloc);
                    work.push(ground(coroutine.types, coroutine.env, &owned_args, &mut types, scratch, facts)?);
                }
                PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
                | PNode::Str | PNode::Never | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..)
                | PNode::FnDef(..) | PNode::FnPtr(..)
                | PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer
                | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(_)
                | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. }
                | PNode::ExAuto(_) | PNode::Foreign(_) => {}
            }
        }
        Ok(false)
    }

    pub(super) fn assert_no_forbidden_stack_copy(
        &self,
        place_kind: Option<PlaceKind>,
        ty: PTy,
    ) -> Result<(), BuildError> {
        let Some(kind) = place_kind else { return Ok(()) };
        if kind == PlaceKind::Static {
            return Err(malformed("a stack temporary copy of a static place for a borrow"));
        }
        if !is_copy_pty(self.subst.ground.view(), ty, None, self.backing)?
            && self.contains_interior_mut(ty)?
        {
            return Err(malformed("a stack temporary copy of an interior-mutable place for a borrow"));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_typeck::typed_body::{ConstKind, Operand, Proj, StmtKind, Value};
    use blaze_own::{DropWith, LinearGuard};
    use blaze_typeck::{
        Adt, AdjustKind, InferCtx, ItemKey, Name, Needs, Outcome, PatId, PathIdx,
        fixture::{Bb, Fx},
    };

    use crate::{Adts, StaticItem, Subst, layout::{LayoutFacts, Missing, ReprAttrs, ValidRange}};

    #[test]
    fn classifies_all_place_kinds() {
        let expr = ExprId(1);
        let path = Expr::Path(PathIdx(0));
        let item = ItemKey(2);
        for (form, def, expected) in [
            (Expr::Local(PatId(0)), None, Some(PlaceKind::Local)),
            (path, Some(Def::Static(item, Mutbl::Not)), Some(PlaceKind::Static)),
            (Expr::Field { base: expr, name: Name::of("field") }, None, Some(PlaceKind::Field)),
            (Expr::TupleField { base: expr, index: 0 }, None, Some(PlaceKind::TupleField)),
            (Expr::Index { base: expr, index: expr }, None, Some(PlaceKind::Index)),
            (Expr::Unary { op: UnOp::Deref, operand: expr }, None, Some(PlaceKind::Deref)),
            (path, Some(Def::Const(item)), None),
            (path, None, None),
            (Expr::Unary { op: UnOp::Not, operand: expr }, None, None),
            (Expr::Paren(expr), None, None),
            (Expr::Missing, None, None),
        ] {
            assert_eq!(classify_place(form, def), expected);
        }
    }

    #[test]
    fn copy_and_symbolic_drop_walk_deep_types_and_cycles() -> Result<(), BuildError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut nodes = [PNode::Bool; 301];
        let mut fields = [PTy(0); 300];
        for (start, (field, node)) in (0u32..).zip(fields.iter_mut().zip(nodes.iter_mut().skip(1))) {
            *field = PTy(start);
            *node = PNode::Tuple(blaze_typeck::List { start, len: 1 });
        }
        let root = PTy(300);
        let view = PTys::flat(&nodes, &fields);
        assert!(is_copy_pty(view, root, None, alloc)?);
        assert!(!symbolic_needs_drop(view, root, alloc)?);

        nodes[0] = PNode::Ref(Mutbl::Mut, PTy(0));
        let view = PTys::flat(&nodes, &fields);
        assert!(!is_copy_pty(view, root, None, alloc)?);
        assert!(!symbolic_needs_drop(view, root, alloc)?);

        nodes[0] = PNode::Param(0);
        let view = PTys::flat(&nodes, &fields);
        assert!(!is_copy_pty(view, root, None, alloc)?);
        assert!(is_copy_pty(view, root, Some(&mut |ty| ty == PTy(0)), alloc)?);
        assert!(symbolic_needs_drop(view, root, alloc)?);

        fields[0] = root;
        let view = PTys::flat(&nodes, &fields);
        assert!(is_copy_pty(view, root, None, alloc)?);
        assert!(!symbolic_needs_drop(view, root, alloc)?);
        Ok(())
    }

    struct CellFacts<'a> {
        world: &'a Fx,
        cell: ItemKey,
        statics: [ItemKey; 2],
    }

    impl LayoutFacts for CellFacts<'_> {
        fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
            self.world.adt_of(key)
        }

        fn repr(&self, key: ItemKey) -> Result<ReprAttrs, Missing> {
            let cell = key == self.cell;
            Ok(ReprAttrs { transparent: cell, hide_niche: cell, ..ReprAttrs::RUST })
        }

        fn discriminant(&self, _: ItemKey, _: u32) -> Result<Option<i128>, Missing> {
            Ok(None)
        }

        fn valid_range(&self, _: ItemKey) -> Result<ValidRange, Missing> {
            Ok(ValidRange::default())
        }
    }

    impl Adts for CellFacts<'_> {
        fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
            self.world.adt_of(key)
        }

        fn facts(&self) -> &dyn LayoutFacts {
            self
        }

        fn static_item(&self, item: ItemKey) -> Option<StaticItem> {
            self.statics.contains(&item).then_some(StaticItem {
                thread_local: false, mutable: false, extern_weak: false,
            })
        }
    }

    #[test]
    fn static_cell_borrows_project_the_static_address() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut world = Fx::new();
        let byte = world.u8();
        let cell = world.strukt("UnsafeCell", 0, &[("value", byte)]);
        let param = world.param(0);
        let wrapper = world.strukt("Wrapper", 1, &[("value", param)]);
        let cell_ty = world.adt(cell, &[]);
        let shared = world.r(Mutbl::Not, cell_ty);
        let storage = world.func("cell_storage", 0, &[], cell_ty, Default::default());
        world.use_path("STATIC_CELL", Def::Static(storage, Mutbl::Not));
        let word = world.u32();
        let word_storage = world.func("word_storage", 0, &[], word, Default::default());
        world.use_path("STATIC_U32", Def::Static(word_storage, Mutbl::Not));
        world.func("take_word", 0, &[word], word, Default::default());
        let methods = world.imp("cell_methods", 0, cell_ty, None, &[], Default::default());
        world.impl_fn(methods, "get", true, &[shared], byte);
        let output = world.tuple(&[shared, byte, word, word]);
        let owner = world.func("test", 0, &[], output, Default::default());
        world.finish();
        let mut body = Bb::new();
        let explicit = body.path(&["STATIC_CELL"]);
        let borrowed = body.borrow(Mutbl::Not, explicit);
        let receiver = body.path(&["STATIC_CELL"]);
        let call = body.method(receiver, "get", &[]);
        let word_binding = body.bind("word");
        let word_init = body.path(&["STATIC_U32"]);
        let word_let = body.let_(word_binding, None, word_init);
        let word_arg = body.path(&["STATIC_U32"]);
        let take_word = body.path(&["take_word"]);
        let word_call = body.call(take_word, &[word_arg]);
        let word_read = body.local(word_binding);
        let tail = body.tuple(&[borrowed, call, word_read, word_call]);
        let root = body.block(&[word_let], Some(tail));
        let body = body.view(owner, root);
        let mut infer = InferCtx::new_in(alloc);
        let checked = match blaze_typeck::check(&body, &world, &mut infer, &Needs::new_in(alloc), alloc) {
            Ok(Outcome::Done(checked)) => checked,
            Ok(Outcome::Need(_)) => panic!("fixture needs additional facts"),
            Err(err) => panic!("type check: {err:?}"),
        };
        assert!(checked.diags.is_empty(), "{:?}", checked.diags);
        assert!(checked.adjusts.column::<0>().iter().zip(checked.adjusts.column::<1>())
            .any(|(&expr, &adjustment)| expr == receiver && matches!(adjustment, AdjustKind::Borrow { .. })));

        let facts = CellFacts { world: &world, cell, statics: [storage, word_storage] };
        let Some(sig) = world.sig_of(owner) else { panic!("missing static borrow fixture signature") };
        let mut ground = PortableTys::new_in(alloc);
        let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
        let air = match crate::lower_checked_to_air(&body, &checked, &sig, &mut subst, &facts, alloc) {
            Ok(air) => air,
            Err(err) => panic!("lower static borrow fixture: {err:?}"),
        };
        let air = LinearGuard::new(air, |air| air.drop_with(alloc));
        let verified = match air.body.verify() {
            Ok(body) => body,
            Err(err) => panic!("verify static borrow fixture: {err:?}"),
        };
        let view = verified.view();

        let from_static = |place: blaze_typeck::typed_body::PlaceId, item_key| {
            let source = view.places[place.index()];
            if source.projection != Some(Proj::Deref) {
                return false;
            }
            view.statements.iter().any(|statement| matches!(
                statement.kind,
                StmtKind::Assign { dest, value: Value::Use(Operand::Const(id)) }
                    if Some(dest) == source.parent && matches!(
                        view.consts[id.index()].kind,
                        ConstKind::StaticAddr(item) if air.refs[item.index()] == item_key
                    )
            ))
        };
        let borrows = view.statements.iter().filter(|statement| matches!(
            statement.kind, StmtKind::BorrowPlace { place, .. } if from_static(place, storage)
        )).count();
        assert_eq!(borrows, 2);
        let loads = view.statements.iter().filter(|statement| matches!(
            statement.kind,
            StmtKind::Assign { value: Value::Use(Operand::Copy(place)), .. }
                if from_static(place, word_storage)
        )).count();
        assert_eq!(loads, 2);
        assert!(view.statements.iter().any(|statement| matches!(statement.kind, StmtKind::CallPoly { .. })));
        assert!(view.locals.iter().all(|local| {
            !matches!(subst.ground.view().node(air.ground_types[local.ty.index()]),
                Ok(PNode::Adt(item, _)) if item == cell)
        }));

        let mut lower = Lower::new(&body, &checked, &mut subst, &facts, alloc, alloc);
        let Ok(receiver_ty) = lower.raw_ty(receiver) else { panic!("missing receiver type") };
        let Ok(cell_ty) = lower.ground_type(receiver_ty) else { panic!("cannot ground receiver type") };
        let Ok(bool_ty) = lower.subst.ground.intern(PNode::Bool) else { panic!("cannot intern bool") };
        let Ok(args) = lower.subst.ground.intern_list(&[cell_ty]) else { panic!("cannot intern cell arguments") };
        let Ok(wrapped) = lower.subst.ground.intern(PNode::Adt(wrapper, args)) else {
            panic!("cannot intern wrapper")
        };
        let Ok(reference) = lower.subst.ground.intern(PNode::Ref(Mutbl::Not, wrapped)) else {
            panic!("cannot intern reference")
        };
        let Ok(captured) = lower.subst.ground.intern(PNode::Future(receiver, bool_ty, wrapped)) else {
            panic!("cannot intern future capturing wrapper")
        };
        let Ok(returned) = lower.subst.ground.intern(PNode::Future(receiver, wrapped, bool_ty)) else {
            panic!("cannot intern future returning wrapper")
        };
        assert!(matches!(lower.contains_interior_mut(wrapped), Ok(true)));
        assert!(matches!(lower.contains_interior_mut(reference), Ok(false)));
        assert!(matches!(lower.contains_interior_mut(captured), Ok(true)));
        assert!(matches!(lower.contains_interior_mut(returned), Ok(false)));
        assert!(matches!(
            lower.assert_no_forbidden_stack_copy(Some(PlaceKind::Static), bool_ty),
            Err(BuildError::Malformed { what: "a stack temporary copy of a static place for a borrow" })
        ));
        assert!(matches!(
            lower.assert_no_forbidden_stack_copy(Some(PlaceKind::Local), wrapped),
            Err(BuildError::Malformed { what: "a stack temporary copy of an interior-mutable place for a borrow" })
        ));
    }
}
