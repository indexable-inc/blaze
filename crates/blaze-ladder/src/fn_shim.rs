//! A FUNCTION ITEM or a FUNCTION POINTER used as an `Fn*` value (`apply(double, 3)` with
//! `F: Fn(u8) -> u8`): the instance of `Fn::call` / `FnMut::call_mut` / `FnOnce::call_once` at
//! `[callee, (A..)]` is a shim the builder makes ([`blaze_build::build_fn_shim`]), never a
//! selected impl (the Reference, "Function item types": "All function items implement `Fn`,
//! `FnMut`, `FnOnce`, ..."; core's function.rs: `Fn` "is implemented automatically by closures
//! ... as well as (safe) function pointers").
//!
//! Tabled (run.rs's instance loop indexes every instance by a tabled fn): a fn item's shim at
//! the callee's own index, whose signature is the shim's `sig`; a fn pointer's at the `Fn*`
//! trait method's own bodiless row (`Fn::call` / `FnMut::call_mut` / `FnOnce::call_once`),
//! matching `clone_shim.rs`, so every caller of the same fn-pointer signature shares one
//! canonical `tabled` key across the program (preventing `WalkError::TwoTabled`). A self of any
//! other type is no shim: it stays the typed refusal it is.

use blaze_own::cap::Vec;
use crate::guarded::guard;

use blaze_build::{Adts, BuildError, FnTrait, Instance};
use blaze_typeck::{ItemKey, List, PNode, PTy, PortableTys};

use crate::seam::FrontEnd;

/// An `Fn*` method instance whose self is a fn item or a fn pointer.
#[derive(Clone, Copy, Debug)]
pub(crate) struct FnShim {
    pub which: FnTrait,
    /// The fn item or fn pointer type.
    pub callee: PTy,
    /// The argument tuple.
    pub tuple: PTy,
    /// For a fn item: the item and its generic arguments (`FnDef(item, args)`); `None` for a
    /// fn pointer.
    pub item: Option<(ItemKey, List)>,
}

const METHODS: [FnTrait; 3] = [FnTrait::Fn, FnTrait::FnMut, FnTrait::FnOnce];

/// Whether `item` is one of the `Fn*` trait methods (`Fn::call`, `FnMut::call_mut`,
/// `FnOnce::call_once`), whose bodiless head row canonically tables fn-pointer shims.
pub(crate) fn is_fn_trait_method<P: FrontEnd>(program: &P, item: ItemKey) -> bool {
    METHODS.into_iter().any(|w| {
        let (lang, name) = crate::front2::langs::fn_trait_method(w);
        program.lang_trait_fn(lang, name) == Some(item)
    })
}

/// Whether `called` is a fn-pointer `Fn*` shim (`Fn*::call*` with `Self = PNode::FnPtr(..)`),
/// checked directly against `FrontEnd` without constructing an `Adts`.
pub(crate) fn is_fn_ptr_shim<P: FrontEnd>(program: &P, called: Instance, ground: &PortableTys<'_>) -> bool {
    if !is_fn_trait_method(program, called.item) {
        return false;
    }
    let view = ground.view();
    let Ok(&[callee, _tuple]) = view.list(called.args) else { return false };
    matches!(view.node(callee), Ok(PNode::FnPtr(..)))
}

/// A ground list or node an instance names that its ground table does not hold: the instance
/// is malformed, an `Err` naming so, never "not this shim" (a `None`). Shared by the shim
/// readers here and in clone_shim.rs.
pub(crate) fn past_ground(_: blaze_typeck::CheckError) -> BuildError {
    BuildError::Malformed { what: "a shim instance's arguments past the ground table" }
}

/// `called` as a fn item's or fn pointer's `Fn*` method instance; `Ok(None)` for any other
/// call; `Err` when its arguments are not in the ground table.
pub(crate) fn fn_shim_of(adts: &dyn Adts, called: Instance, ground: &PortableTys<'_>) -> Result<Option<FnShim>, BuildError> {
    let Some(which) = METHODS.into_iter().find(|&w| adts.fn_trait_method(w) == Some(called.item)) else { return Ok(None) };
    let view = ground.view();
    let &[callee, tuple] = view.list(called.args).map_err(past_ground)? else { return Ok(None) };
    let node = view.node(callee).map_err(past_ground)?;
    let item = if let PNode::FnDef(item, args) = node {
        Some((item, args))
    } else if let PNode::FnPtr(..) = node {
        None
    } else {
        return Ok(None);
    };
    Ok(Some(FnShim { which, callee, tuple, item }))
}

/// `instance` as a `Fn*` shim tabled at the row matching `is_own_instance`:
/// - a fn-pointer shim (`item.is_none()`) is canonically tabled at the `Fn*` trait method itself
///   (`is_own_instance == true`);
/// - a fn-item shim (`item.is_some()`) is tabled at the callee fn item (`is_own_instance == false`).
pub(crate) fn fn_shim_for(adts: &dyn Adts, instance: Instance, ground: &PortableTys<'_>, is_own_instance: bool) -> Result<Option<FnShim>, BuildError> {
    Ok(fn_shim_of(adts, instance, ground)?.filter(|s| s.item.is_none() == is_own_instance))
}

/// The tabled index of `called` as a shim (module doc): a fn item's own index, or the `Fn*`
/// trait method's own bodiless row for a fn pointer (`Ok(None)` when the program tables no such fn
/// yet: the lazy record walk tables it via [`untabled_owner`], otherwise the call stays refused
/// by name).
pub(crate) fn fn_shim_owner<P: FrontEnd>(program: &P, adts: &dyn Adts, called: Instance, ground: &PortableTys<'_>) -> Result<Option<usize>, BuildError> {
    let Some(shim) = fn_shim_of(adts, called, ground)? else { return Ok(None) };
    Ok(match shim.item {
        Some((item, _)) => program.fn_index(item),
        None => program.fn_index(called.item),
    })
}

/// The item (and its arguments) whose row a LANGUAGE-GIVEN `Fn*` method instance tables at
/// ([`fn_shim_owner`]: a fn item's shim at the item, a fn pointer's shim at the `Fn*` trait
/// method's own bodiless row; run.rs `closure_owner`: a closure's body at its owner) when no row
/// tables that item yet; `None` for any other call, and for one whose row is tabled.
///
/// The class (hello world on the real std, release g194537, 2026-11-17): "`<impl<T>
/// AtomicPtr<T>>::try_update` calls trait fn `FnMut::call_mut` with Self a fn item: .. no impl
/// of trait .. holds". `try_update(.., mut f: impl FnMut(..))` calls `f(prev)` at `F` a fn
/// item. A fn item is a ZERO-SIZED VALUE: the body that passes it (`fetch_update(.., some_fn)`)
/// names the fn only in a type, never as a callee or a reference, so the lazy front end
/// (front2/program/lazy) tabled no row for it; `fn_shim_owner` then found no index, the call
/// fell through to impl selection, and the language's built-in `FnMut` for a fn item has no
/// impl item to select. The fix is the one an untabled CALLEE already takes (run/make_one.rs
/// `Named1::Untabled`, a vtable's untabled word): the item is checked, which tables its row,
/// and the instance is made again; this time `fn_shim_owner` finds the row and the shim is
/// declared. A ctor's fn item (`.map(Some)`) and a fn pointer's `Fn*` trait method are tabled
/// the same way (`MakerState::ensure_one` makes their rows by `head_row`).
pub(crate) fn untabled_owner<P: FrontEnd>(program: &P, adts: &dyn Adts, called: Instance, ground: &PortableTys<'_>) -> Result<Option<Instance>, BuildError> {
    let view = ground.view();
    let (called, vtable_target) = match blaze_build::vtable_shim_of(called, view) {
        Some(target) => (target, Some(target)),
        None => (called, None),
    };
    if let Some(target) = blaze_build::reify_shim_of(called, view) {
        return Ok(program.fn_index(target.item).is_none().then_some(target));
    }
    let fn_owner = if METHODS.into_iter().any(|w| adts.fn_trait_method(w) == Some(called.item)) {
        match view.list(called.args).map_err(past_ground)?.first() {
            None => None,
            Some(&first) => {
                let node = view.node(first).map_err(past_ground)?;
                if let PNode::FnDef(item, args) | PNode::Closure { owner: item, args, .. } = node {
                    Some(Instance { item, args })
                } else if let PNode::FnPtr(..) = node {
                    Some(Instance { item: called.item, args: List::EMPTY })
                } else {
                    None
                }
            }
        }
        .filter(|owner| program.fn_index(owner.item).is_none())
    } else {
        None
    };
    Ok(fn_owner.or_else(|| vtable_target.filter(|target| program.fn_index(target.item).is_none())))
}

/// The shape of an `Fn*` method call's `Self` that reached impl selection although the
/// language, not an impl item, would give its impl: `Some(shape)` names it for the refusal
/// ([`crate::run::RunError::NoBuiltinCall`]); `None` when `called` is no `Fn*` method or its
/// `Self` is a type whose `Fn*` impls are library impl items (`&F`, `&mut F`, `Box<F>`, an
/// ADT): those are selected, and their refusal is selection's own.
///
/// A fn item, fn pointer or closure reaches here only when its rule could not table it
/// ([`fn_shim_owner`] and `closure_owner` gave no row, and [`untabled_owner`]'s check tabled
/// none). An async block, a coroutine or a trait object has no built-in `Fn*` impl the
/// language gives on this path: a call of one is named so, never "no impl .. holds".
pub(crate) fn builtin_shape(adts: &dyn Adts, called: Instance, ground: &PortableTys<'_>) -> Result<Option<&'static str>, BuildError> {
    if !METHODS.into_iter().any(|w| adts.fn_trait_method(w) == Some(called.item)) {
        return Ok(None);
    }
    let view = ground.view();
    let Some(&first) = view.list(called.args).map_err(past_ground)?.first() else { return Ok(None) };
    Ok(Some(match view.node(first).map_err(past_ground)? {
        PNode::FnDef(..) => "a fn item whose fn no row tables",
        PNode::FnPtr(..) => "a fn pointer",
        PNode::Closure { .. } => "a closure whose owner fn no row tables",
        PNode::Coroutine { .. } | PNode::Future(..) => "an async block (a coroutine)",
        PNode::Dynamic(_) => "a trait object",
        PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
        | PNode::Str | PNode::Never | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_)
        | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(_)
        | PNode::Pat(..) | PNode::Adt(..) | PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(..)
        | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(_)
        | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_) => return Ok(None),
    }))
}

/// Whether `called` is an `Fn*` method at a `Self` whose `Fn*` impls the LANGUAGE gives (the
/// Reference, "Function item types", "Function pointer types", "Closure types"): a fn item, a
/// fn pointer or a closure, whose method is a shim (module doc) or the closure's body (run.rs
/// `closure_owner`), never a selected impl item. `Ok(false)` for any other call, `&F`'s and
/// `Box<F>`'s among them (library impls, selected); `Err` when its arguments are not in the
/// ground table.
pub(crate) fn language_callable(adts: &dyn Adts, called: Instance, ground: &PortableTys<'_>) -> Result<bool, BuildError> {
    if !METHODS.into_iter().any(|w| adts.fn_trait_method(w) == Some(called.item)) {
        return Ok(false);
    }
    let view = ground.view();
    let Some(&first) = view.list(called.args).map_err(past_ground)?.first() else { return Ok(false) };
    Ok(matches!(view.node(first).map_err(past_ground)?, PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. }))
}

/// Whether `instance`'s first argument (an `Fn*` method's self) is a fn item or a fn pointer;
/// `Err` when its arguments are not in the ground table.
pub(crate) fn self_is_fn(instance: Instance, ground: &PortableTys<'_>) -> Result<bool, BuildError> {
    let view = ground.view();
    let Some(&first) = view.list(instance.args).map_err(past_ground)?.first() else { return Ok(false) };
    Ok(matches!(view.node(first).map_err(past_ground)?, PNode::FnDef(..) | PNode::FnPtr(..)))
}

/// The list a shim instance is keyed by: the method as a `FnDef`, then the instance's own
/// arguments (the callee type and the tuple). Never equal to the tabled fn's own list: its
/// first is the `Fn*` method's `FnDef`, and the count is hashed.
pub(crate) fn fn_shim_key_args(instance: Instance, ground: &mut PortableTys<'_>) -> Result<List, BuildError> {
    let malformed = |_| BuildError::Malformed { what: "a fn shim instance's arguments past the ground table" };
    let full = |_| BuildError::Malformed { what: "the ground table is full" };
    // Scratch in the ground table's own allocator (D102): the list is interned and dropped.
    let alloc = ground.alloc();
    let mut all = guard(Vec::new(), alloc);
    with alloc = alloc {
        all.0.push(ground.intern(PNode::FnDef(instance.item, List::EMPTY)).map_err(full)?);
        all.0.extend_from_slice(ground.view().list(instance.args).map_err(malformed)?);
    }
    ground.intern_list(all.0.as_slice()).map_err(full)
}

#[cfg(test)]
mod tests {
    use blaze_build::{BuildError, Instance};
    use blaze_typeck::{ItemKey, List, PNode, PortableTys};

    /// THE CLASS: a shim reader that reads an instance's ground list or node it cannot read as
    /// "not this shim" (clone_shim.rs, fn_shim.rs, `.ok()?`). An instance whose argument list is
    /// past its ground table is `Err(Malformed)`; put `.ok()` back in `self_is_fn` (its
    /// `map_err(past_ground)?` on `view.list`) and the first assertion fails with `Ok(false)`.
    /// CONTROL: the same instance read in the table that holds its list is `Ok(false)` (a
    /// tuple self is no fn).
    #[test]
    fn an_instance_past_its_ground_table_is_malformed_not_another_shape() {
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "the test's frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let mut held = PortableTys::new_in(alloc);
        let unit = crate::must_ok(held.intern(PNode::Tuple(List::EMPTY)), "unit");
        let args = crate::must_ok(held.intern_list(&[unit, unit]), "args");
        let instance = Instance { item: ItemKey(0xF001), args };
        let empty = PortableTys::new_in(alloc);
        match super::self_is_fn(instance, &empty) {
            Err(BuildError::Malformed { .. }) => {}
            Err(other) => panic!("an unreadable list is Malformed, not {other:?}"),
            Ok(is) => panic!("an unreadable list was read as an answer ({is})"),
        }
        assert!(matches!(super::self_is_fn(instance, &held), Ok(false)), "control: a tuple self is no fn");
    }
}
