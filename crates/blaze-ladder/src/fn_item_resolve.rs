//! A FUNCTION ITEM of a TRAIT'S METHOD used as an `Fn*` value (`apply(Clone::clone, &x)`,
//! `iter.map(Clone::clone)`, core's `Option::cloned`-style adaptors): the fn item's type is
//! `FnDef(<Trait>::method, [Self, ..])`, and the item it names is the trait's declaration, which
//! has no body (`fn clone(&self) -> Self;`). Which body runs is decided by instance
//! resolution at the ground arguments, exactly as for a direct call (the Reference,
//! "Function item types": a fn item's type "identifies the function"; for a trait's method the
//! function is the selected impl's, "Trait and lifetime bounds"/"Associated items": a trait's
//! method called on a type runs that type's impl's method, or the trait's provided one).
//!
//! The class (hello runner 9d, 21:20): "`Clone::clone` at [fn item ..164d<Uint(U8)>,
//! (&Uint(U8),)] reaches item ..8748 .., which is tabled with no body and is no outside
//! symbol". The instance is `FnOnce::call_once` (or `call_mut`/`call`) at `[FnDef(Clone::clone,
//! [u8]), (&u8,)]`: fn_shim.rs `fn_shim_owner` tabled the shim at the fn item's OWN index, which
//! for a trait's method is the trait's bodiless declaration row, so run.rs `build_from` refused
//! it before the shim was built. A direct call `Clone::clone(&x)` never met this: the call loop
//! resolves a trait's fn to the selected impl's before it tables anything.
//!
//! The fix, in one home: before a shim is tabled, its fn item SELF is resolved like a call is
//! ([`resolved_shim_self`]): `FnDef(Trait::m, args)` becomes `FnDef(<impl>::m, impl_args)` (or
//! the trait's provided method, unchanged). The shim then tables at the impl's fn, whose
//! signature at its own arguments is the shim's, and the shim's body calls that fn. A fn item
//! that is no trait's method resolves to itself and is returned unchanged; a fn pointer has no
//! item and is returned unchanged.

use blaze_build::{Adts, BuildError, Instance};
use blaze_typeck::{ItemKey, PNode, PortableTys, ResolveError};

use crate::clone_shim::NoteError;
use crate::seam::FrontEnd;

/// `called` with its fn item self resolved to the body that runs (module doc); `called` itself
/// when it is no fn item's `Fn*` method instance, or its item already names that body. In fn
/// `caller`'s world, as a call in `caller`'s body is resolved. `Err`: the selection's refusal
/// ([`NoteError::Resolve`]) or a shim instance whose arguments are past the ground table
/// ([`NoteError::Build`], clone_shim.rs and fn_shim.rs), never "not a shim".
pub(crate) fn resolved_shim_self<P: FrontEnd>(
    program: &P,
    adts: &dyn Adts,
    caller: usize,
    called: Instance,
    ground: &mut PortableTys<'_>,
) -> Result<Instance, NoteError> {
    shim_self_resolved_by(program, adts, caller, called, ground, |item, args, ground| program.resolve(caller, item, args, ground))
}

/// What the LANGUAGE gives a call of a fn at its ground arguments where no written impl item is
/// selected (the Reference, "Special types and traits"; core's function.rs and clone.rs: no impl
/// item): [`language_body`]'s answer, THE ONE LIST of those rules for every reader that asks
/// which body a call runs before (or instead of) impl selection: a shim's fn item self
/// ([`resolve_fn_item`]) and a call's `#[track_caller]` (run.rs `track_caller_item`).
///
/// The class (dedup-1127, 3585c56945, hello world on the real std): "`catch_unwind::do_call`:
/// selecting an impl: resolving `FnOnce::call_once`: no impl of trait `FnOnce` holds". Selection
/// finds WRITTEN impls only (blaze-typeck instance.rs `resolve_instance`), so for a body the
/// language gives its `NoImpl` is the expected answer, not a failure; a reader that asks
/// selection first and refuses its `NoImpl` refuses every closure call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LanguageBody {
    /// The fn's own body at its own key: a ctor; the trait's provided `clone_from` at a `Self`
    /// whose `Clone` the language gives (clone_shim.rs `language_clone_from_unconditional`,
    /// `language_clone_from_adt`), a body checked and built as any fn's.
    OwnKey,
    /// A body the BUILDER makes at the fn's own key, never `#[track_caller]`: a builtin
    /// `Clone::clone` (clone_fn.rs), a structural union's `From::from`, a fn pointer's `FnPtr`
    /// method (clone_shim.rs).
    Built,
    /// A callable's `Fn*` method (a closure's body tabled at its owner, a fn item's or fn
    /// pointer's shim: fn_shim.rs `language_callable`) or a coroutine's poll, resume or drop
    /// (front2/coroutines.rs `part_of`): tabled at ANOTHER row (run.rs `language_owner`) and
    /// built with no hidden location (blaze-build walk/track_caller.rs: a closure's body, a
    /// shim and a coroutine's entries are `Track::No`).
    Callable,
    /// Redirected to a `bstd`-owned `#[blaze::auto_pub_struct(..)]` comptime `inline for` hook
    /// (`blaze_auto_partial_eq`, `blaze_auto_hash`, `blaze_auto_debug_fmt`) or a trait's own
    /// provided default method (`Clone::clone_from`, `PartialEq::ne`,
    /// `Eq::assert_receiver_is_total_eq`, `Hash::hash_slice`).
    Redirect(ItemKey, blaze_typeck::List),
}

/// The body the language gives a call of `called` (its arguments in `ground`), asked BEFORE
/// impl selection; `Ok(None)`: no rule of the language covers it, so impl selection answers
/// (then, at its `NoImpl`, [`language_body_past_no_impl`]). `Err`: an instance whose arguments
/// are past the ground table (fn_shim.rs `past_ground`), never "not the language's".
pub(crate) fn language_body<P: FrontEnd>(program: &P, adts: &dyn Adts, called: Instance, ground: &PortableTys<'_>) -> Result<Option<LanguageBody>, BuildError> {
    if program.ctor_of(called.item).is_some() || crate::clone_shim::language_clone_from_unconditional(program, called, ground)?.is_some() {
        return Ok(Some(LanguageBody::OwnKey));
    }
    if crate::clone_shim::language_clone_unconditional(program, called, ground)?.is_some()
        || crate::clone_shim::language_from(program, called, ground)?.is_some()
        || crate::clone_shim::language_fn_ptr(program, called, ground)?.is_some()
    {
        return Ok(Some(LanguageBody::Built));
    }
    if crate::fn_shim::language_callable(adts, called, ground)? || crate::front2::coroutines::part_of(adts, called, ground).is_some() {
        return Ok(Some(LanguageBody::Callable));
    }
    Ok(None)
}

/// The body the language gives a call of `called` that impl selection answered `NoImpl` (of
/// `trait_`) for: a Blaze-edition all-`pub` struct's automatic `Clone`/`PartialEq`/`Eq`/`Hash`/
/// `Debug` method (an explicit impl wins, so it is asked only after selection, in fn `caller`'s
/// world: clone_shim.rs `language_clone_adt`, `language_auto_struct_method_adt`).
/// `Ok(None)`: the `NoImpl` stands.
pub(crate) fn language_body_past_no_impl<P: FrontEnd>(
    program: &P,
    caller: usize,
    called: Instance,
    trait_: ItemKey,
    ground: &mut PortableTys<'_>,
) -> Result<Option<LanguageBody>, ResolveError> {
    if crate::clone_shim::language_clone_adt(program, caller, called, trait_, ground)?.is_some() {
        return Ok(Some(LanguageBody::Built));
    }
    if let Some((item, args)) = crate::clone_shim::language_auto_struct_method_adt(program, caller, called, trait_, ground)? {
        return Ok(Some(LanguageBody::Redirect(item, args)));
    }
    Ok(None)
}

/// Resolves a fn item `target` that stands as a shim's target (a `reify_shim` or `fn_shim`
/// `Self`): a body the language gives at the fn's own key ([`LanguageBody::OwnKey`],
/// [`LanguageBody::Built`]: a ctor, a language-given `Clone::clone`/`clone_from`, `From::from`
/// or `FnPtr` method) has no written impl item to select and runs at its own key; any other
/// trait method resolves to the selected impl's fn via `resolve`. A callable's `Fn*` method or
/// a coroutine's part as a fn item ([`LanguageBody::Callable`]) is tabled at another row, which
/// this rewrite does not name, so it is asked of selection as before.
fn resolve_fn_item<'g, P: FrontEnd>(
    program: &P,
    adts: &dyn Adts,
    caller: usize,
    target: Instance,
    ground: &mut PortableTys<'g>,
    resolve: impl FnOnce(ItemKey, blaze_typeck::List, &mut PortableTys<'g>) -> Result<(ItemKey, blaze_typeck::List), ResolveError>,
) -> Result<(ItemKey, blaze_typeck::List), NoteError> {
    match language_body(program, adts, target, ground)? {
        Some(LanguageBody::OwnKey | LanguageBody::Built) => return Ok((target.item, target.args)),
        Some(LanguageBody::Redirect(item, args)) => return Ok((item, args)),
        Some(LanguageBody::Callable) | None => {}
    }
    match resolve(target.item, target.args, ground) {
        Ok(resolved) => Ok(resolved),
        Err(ResolveError::NoImpl { trait_, .. }) => match language_body_past_no_impl(program, caller, target, trait_, ground)? {
            Some(LanguageBody::Redirect(item, args)) => Ok((item, args)),
            Some(LanguageBody::OwnKey | LanguageBody::Built | LanguageBody::Callable) => Ok((target.item, target.args)),
            None => Err(NoteError::Resolve(ResolveError::NoImpl { trait_, item: target.item })),
        },
        Err(error) => Err(NoteError::Resolve(error)),
    }
}

/// [`resolved_shim_self`] with the call's resolution asked of `resolve`: the one home of the
/// rewrite, for a caller that answers the resolution itself (run/make_one.rs `Asking`, which
/// logs it in the instance's read list).
pub(crate) fn shim_self_resolved_by<'g, P: FrontEnd>(
    program: &P,
    adts: &dyn Adts,
    caller: usize,
    called: Instance,
    ground: &mut PortableTys<'g>,
    resolve: impl FnOnce(blaze_typeck::ItemKey, blaze_typeck::List, &mut PortableTys<'g>) -> Result<(blaze_typeck::ItemKey, blaze_typeck::List), ResolveError>,
) -> Result<Instance, NoteError> {
    if blaze_build::vtable_shim_of(called, ground.view()).is_some()
        || blaze_build::mono_outline_of(called, ground.view()).is_some()
        || blaze_build::witness_body_of(called, ground.view()).is_some()
    {
        return Ok(called);
    }
    if let Some(target) = blaze_build::reify_shim_of(called, ground.view()) {
        let (runs, runs_args) = resolve_fn_item(program, adts, caller, target, ground, resolve)?;
        if runs == target.item && runs_args == target.args {
            return Ok(called);
        }
        let callee = ground.intern(PNode::FnDef(runs, runs_args)).map_err(ResolveError::Check)?;
        let list = ground.intern_list(&[callee]).map_err(ResolveError::Check)?;
        return Ok(Instance { item: blaze_build::REIFY_SHIM_ITEM, args: list });
    }
    let Some(shim) = crate::fn_shim::fn_shim_of(adts, called, ground)? else { return Ok(called) };
    let Some((item, args)) = shim.item else { return Ok(called) };
    let (runs, runs_args) = resolve_fn_item(program, adts, caller, Instance { item, args }, ground, resolve)?;
    if runs == item && runs_args == args {
        return Ok(called);
    }
    let callee = ground.intern(PNode::FnDef(runs, runs_args)).map_err(ResolveError::Check)?;
    let list = ground.intern_list(&[callee, shim.tuple]).map_err(ResolveError::Check)?;
    Ok(Instance { item: called.item, args: list })
}
