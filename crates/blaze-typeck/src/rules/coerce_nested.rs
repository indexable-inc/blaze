//! When a coercion between two instances of one ADT is an unsizing to ask about.
//!
//! The Reference, "Type coercions", "Unsized Coercions": "Additionally, a type `Foo<T>` can
//! implement `CoerceUnsized<Foo<U>>` when `T` implements `Unsize<U>` or `CoerceUnsized<Foo<U>>`.
//! This allows it to provide an unsized coercion to `Foo<U>`." The pinned library (nightly
//! 2026-10-27) has both forms: alloc/src/boxed.rs
//! `impl<T: ?Sized + Unsize<U>, U: ?Sized, A: Allocator> CoerceUnsized<Box<U, A>> for Box<T, A> {}`
//! (the pointee unsizes), and core/src/pin.rs
//! `impl<Ptr, U> CoerceUnsized<Pin<U>> for Pin<Ptr> where Ptr: CoerceUnsized<U> + PinSafePointer,
//! U: PinSafePointer,` (the argument is itself a pointer that coerces). So the `dyn` or slice
//! that makes a coercion an unsizing may sit any number of pointers down: `Pin<Box<dyn Tr>>`'s
//! argument is `Box<dyn Tr>`, not the object.
//!
//! The coercion site asks ONE question, `Source: CoerceUnsized<Target>`, and the solver answers
//! it from the impls (the nested `Ptr: CoerceUnsized<U>` is the solver's own where-clause goal,
//! then `T: Unsize<dyn ..>` its built-in). What this file decides is only WHEN that question is
//! worth asking: when the target reaches a `dyn` or a slice through ADT arguments, references
//! and raw pointers. That filter is why the question is not asked of `Box<?0>` to `Box<u8>`,
//! where `?0: Unsize<u8>` is ambiguous and would be registered and then fail: the same filter the
//! site had, before only one level deep (an argument of the target that IS a `dyn` or slice),
//! which is the step that refused `Pin<Box<{async block}>>` to
//! `Pin<Box<dyn Future<Output = u8> + Send>>` (tempo's `BoxFuture` bodies).

use crate::error::{Stop, table_alloc};
use crate::machine::Machine;
use crate::ty::{Ty, TyList, TyView, TypeCtx};
use crate::world::World;

/// How many types [`Machine::target_reaches_unsized`] looks at (rule 18). Past it the walk
/// stops filtering and the site asks the solver, whose answer is the rule itself: the filter
/// only spares a question, it never decides one.
const MAX_WALK: u32 = 256;

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// Whether the target's arguments `lb` reach a `dyn` or a slice through ADT arguments,
    /// `&`/`&mut` and raw pointers: `Box<dyn Tr>` (one level), `Pin<Box<dyn Tr>>`,
    /// `Pin<&mut dyn Tr>`, a user `Wrap<Rc<[u8]>>`. A work list, no recursion.
    pub(crate) fn target_reaches_unsized(&mut self, lb: TyList) -> Result<bool, Stop> {
        // Charge before enqueueing. A wide argument list must not allocate and
        // copy its entire contents before the walk gets to inspect its budget.
        let mut remaining = MAX_WALK;
        let mut work = crate::scratch_vec::<Ty>(self.alloc);
        let n = self.ty.list_len(lb);
        if n > remaining {
            return Ok(true);
        }
        remaining -= n;
        for i in 0..n {
            with alloc = self.alloc { work.try_push(self.ty.list_get(lb, i)) }.map_err(|r| table_alloc(r.why))?;
        }
        while let Some(t) = work.pop() {
            let view = self.view(t);
            if matches!(view, TyView::Dynamic(_) | TyView::Slice(_)) {
                return Ok(true);
            }
            if let TyView::Adt(_, args) = view {
                let n = self.ty.list_len(args);
                if n > remaining {
                    return Ok(true);
                }
                remaining -= n;
                for i in 0..n {
                    with alloc = self.alloc { work.try_push(self.ty.list_get(args, i)) }.map_err(|r| table_alloc(r.why))?;
                }
            } else if let TyView::Ref(_, pointee) | TyView::Ptr(_, pointee) = view {
                if remaining == 0 {
                    return Ok(true);
                }
                remaining -= 1;
                with alloc = self.alloc { work.try_push(pointee) }.map_err(|r| table_alloc(r.why))?;
            }
        }
        Ok(false)
    }
}

#[cfg(test)]
#[test]
fn unsizing_filter_defers_to_the_solver_past_its_budget() {
    use crate::fixture::{Bb, Fx};
    use crate::ids::ItemKey;
    use crate::machine::Plant;
    use crate::tests::success;
    use crate::world::Reads;

    let alloc = blaze_own::testing::heap().alloc();
    let world = Fx::new();
    let mut body = Bb::new();
    let root = body.bool();
    let mut cx = crate::InferCtx::new_in(alloc);
    let reads = Reads::new_in(&world, alloc);
    let mut m = success(Machine::new_in(body.view(ItemKey(42), root), reads, &mut cx, Plant::None, alloc));
    let wide = [m.common.u8_; crate::u32_to_usize(MAX_WALK) + 1];
    let exact = success(m.mk_list(&wide[1..]));
    assert_eq!(m.target_reaches_unsized(exact), Ok(false));
    let over = success(m.mk_list(&wide));
    assert_eq!(m.target_reaches_unsized(over), Ok(true));
    let nested = success(m.mk(TyView::Adt(ItemKey(43), exact)));
    let outer = success(m.mk_list(&[nested]));
    assert_eq!(m.target_reaches_unsized(outer), Ok(true));
}
