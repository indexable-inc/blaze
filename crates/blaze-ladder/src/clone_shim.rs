//! `Clone::clone` at a `Self` whose `Clone` the LANGUAGE gives: a tuple, a closure, a fn item
//! or a fn pointer (the Reference, "Special types and traits", `Clone`). No impl's text holds
//! it, so instance resolution (`FrontEnd::resolve`, written impls only) has no answer; the
//! builder makes it ([`blaze_build::build_builtin_clone`], clone_fn.rs).
//!
//! Tabled (run.rs's instance loop indexes every instance by a tabled fn): at the trait's own
//! `clone` row, which has no body, so one instance per `Self` serves every caller.
//!
//! `Self: Copy` decides what the function does, so it is asked of the checker
//! (`FrontEnd::holds`, the solver's builtin rule), never re-derived here, and it is part of the
//! instance's KEY (rule 21: `#[derive(Copy)]` added to a field's type changes the code). It is
//! asked where the call is met, in the CALLER's world (a bodiless row has none: the old front
//! panics, the lazy one refuses), and kept per `Self` for the build ([`Clones::note`]): the
//! answer is the same in every world, since impls are global (coherence). The calls the built
//! function makes (each field's `clone`) are resolved in that same caller's world
//! ([`Clones::caller_of`]), for the same reason. A self of any other type is no builtin clone:
//! it stays the typed refusal it is.
//!
//! A closure's `Copy` is asked capture by capture (the Reference: a closure is `Copy` "if it
//! captures values only by immutable reference or by values that are `Copy`"), each capture's
//! type its environment's field: the solver's closure type has no upvars yet (blaze-typeck
//! infer/facts.rs, "The upvars: `()`", the wiring's known limit), so its answer for the closure
//! as a whole would call every closure `Copy`.

use core::cell::RefCell;

use blaze_build::layout::LayoutFacts;
use blaze_build::{BuildError, Instance};
use blaze_own::Alloc;
use blaze_own::cap::Vec;
use crate::guarded::{Covariant, guard};
use blaze_typeck::{ItemKey, LangItem, List, PNode, PTy, PortableTys, ResolveError};

use crate::fn_shim::past_ground;
use crate::seam::{FrontEnd, LangRefusal};

/// The record walk's builtin clone of one `Self` ([`language_clone`]): the trait's `clone` (the
/// row it is tabled at) and what its function does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct LanguageClone {
    /// The lang trait's `clone`.
    pub clone: ItemKey,
    /// `true`: `Self`'s bytes copied (a fn item or fn pointer, `Copy` by its type alone).
    /// `false`: each field through its own `Clone::clone`, in order (a tuple's, a closure's
    /// captures), clone_fn.rs `clone_fields`.
    pub bytes: bool,
}

/// THE RECORD WALK'S BUILTIN CLONE (run/make_one.rs): `called` as `Clone::clone` at a `Self`
/// whose `Clone` the LANGUAGE gives (the Reference, "Special types and traits", `Clone`:
/// "function item types, function pointer types, closures that capture no values or only
/// values that implement `Clone`, tuples of types that implement `Clone`"; core's clone.rs `mod
/// impls`: no impl item). Tabled at the trait's `clone` row (made from its head: it has no
/// body), keyed by its name `clone::<Self>` alone, so what the function does is a function of
/// `Self`'s TYPE alone (rule 21):
/// - a fn item or fn pointer: `Copy` by its type, its clone is its bytes (rustc_mir_transform
///   shim.rs: `ty::FnDef(..) | ty::FnPtr(..) => builder.copy_shim()`);
/// - a tuple or a closure: FIELD-WISE, each field's own `Clone::clone` instance called in order
///   (shim.rs `tuple_like_shim`), whatever its fields' `Copy`; each field's call is an instance
///   of its own, selected by its own name. rustc copies the bytes instead when `Self: Copy`
///   (shim.rs `build_clone_shim`: `_ if is_copy => builder.copy_shim()`): the two differ only
///   for a field of a `Copy` type whose hand-written `clone` is not `*self` (core's clone.rs: a
///   `Copy` type's `Clone` "is equivalent to `*self`", a contract clippy's
///   `expl_impl_clone_on_copy` checks), and keying the copy by `Self: Copy` would need that
///   answer in the instance's name (run.rs `build_from` does: [`Clones::key_args`]).
///
/// `Ok(None)` for any other call; `Err` when its arguments are not in the ground table (an
/// unreadable instance is malformed, never "not this shim").
pub(crate) fn language_clone<P: FrontEnd>(program: &P, called: Instance, ground: &PortableTys<'_>) -> Result<Option<LanguageClone>, BuildError> {
    let Some(clone) = program.lang_trait_fn(LangItem::Clone, "clone") else { return Ok(None) };
    if called.item != clone {
        return Ok(None);
    }
    let Some(me) = only_arg(called, ground)? else { return Ok(None) };
    Ok(match ground.view().node(me).map_err(past_ground)? {
        PNode::FnDef(..) | PNode::FnPtr(..) => Some(LanguageClone { clone, bytes: true }),
        PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Closure { .. } | PNode::Adt(..) => {
            Some(LanguageClone { clone, bytes: false })
        }
        _ => None,
    })
}

/// The single argument of `called` (a `Clone` method's `Self`), `Ok(None)` when it has another
/// count; `Err` when its list is not in the ground table.
fn only_arg(called: Instance, ground: &PortableTys<'_>) -> Result<Option<PTy>, BuildError> {
    Ok(match ground.view().list(called.args).map_err(past_ground)? {
        &[me] => Some(me),
        _ => None,
    })
}

/// Builtin `Clone::clone` for types that can never have a user-written `impl Clone` (checked
/// before `FrontEnd::resolve`). `PNode::Adt` is intentionally excluded here so an explicit
/// `impl Clone for S` always wins via `resolve`; see [`language_clone_adt`].
pub(crate) fn language_clone_unconditional<P: FrontEnd>(program: &P, called: Instance, ground: &PortableTys<'_>) -> Result<Option<LanguageClone>, BuildError> {
    let Some(clone) = program.lang_trait_fn(LangItem::Clone, "clone") else { return Ok(None) };
    if called.item != clone {
        return Ok(None);
    }
    let Some(me) = only_arg(called, ground)? else { return Ok(None) };
    Ok(match ground.view().node(me).map_err(past_ground)? {
        PNode::FnDef(..) | PNode::FnPtr(..) => Some(LanguageClone { clone, bytes: true }),
        PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Closure { .. } => Some(LanguageClone { clone, bytes: false }),
        _ => None,
    })
}

/// Builtin `Clone::clone` fallback for a Blaze-edition `AUTO_COPY_PUB` struct after
/// `FrontEnd::resolve` returned `ResolveError::NoImpl`: confirms `Self: Clone` holds via the
/// solver before synthesizing the shim.
pub(crate) fn language_clone_adt<P: FrontEnd>(
    program: &P,
    caller: usize,
    called: Instance,
    trait_: ItemKey,
    ground: &mut PortableTys<'_>,
) -> Result<Option<LanguageClone>, ResolveError> {
    let Some(clone) = program.lang_trait_fn(LangItem::Clone, "clone") else {
        return Ok(None);
    };
    if called.item != clone {
        return Ok(None);
    }
    let Some(me) = adt_self(called, ground)? else { return Ok(None) };
    if program.holds(caller, trait_, me, ground)? {
        Ok(Some(LanguageClone { clone, bytes: false }))
    } else {
        Ok(None)
    }
}

/// Builtin `Clone::clone_from` for types that can never have a user-written `impl Clone`
/// (checked before `FrontEnd::resolve`). Unlike `Clone::clone`, `Clone::clone_from` has a real
/// default body in `core` (`*self = source.clone()`), so resolving to the trait's own
/// `clone_from` item lets normal checking and lowering compile that default body at `[Self]`,
/// whose inner `source.clone()` hits [`language_clone_unconditional`]. `PNode::Adt` is
/// intentionally excluded here so an explicit `impl Clone for S` (which may override
/// `clone_from`) always wins via `resolve`; see [`language_clone_from_adt`].
pub(crate) fn language_clone_from_unconditional<P: FrontEnd>(program: &P, called: Instance, ground: &PortableTys<'_>) -> Result<Option<ItemKey>, BuildError> {
    let Some(clone_from) = program.lang_trait_fn(LangItem::Clone, "clone_from") else { return Ok(None) };
    if called.item != clone_from {
        return Ok(None);
    }
    let Some(me) = only_arg(called, ground)? else { return Ok(None) };
    Ok(match ground.view().node(me).map_err(past_ground)? {
        PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Closure { .. } => {
            Some(clone_from)
        }
        _ => None,
    })
}

/// `called`'s single argument when it is an ADT (the `AUTO_COPY_PUB` path), `Ok(None)` for
/// any other `Self`; an unreadable list or node is `ResolveError::Check`, the record's own
/// error, as [`Clones::note`] reports it.
fn adt_self(called: Instance, ground: &PortableTys<'_>) -> Result<Option<PTy>, ResolveError> {
    let view = ground.view();
    let &[me] = view.list(called.args).map_err(ResolveError::Check)? else { return Ok(None) };
    Ok(matches!(view.node(me).map_err(ResolveError::Check)?, PNode::Adt(..)).then_some(me))
}

/// Redirects a Blaze-edition all-`pub` struct's automatic trait method after `FrontEnd::resolve`
/// returned `ResolveError::NoImpl`:
/// - Provided default trait methods (`Clone::clone_from`, `PartialEq::ne`,
///   `Eq::assert_receiver_is_total_eq`, `Hash::hash_slice`) resolve to the trait's own default
///   body at `called.args`.
/// - Structural methods (`PartialEq::eq`, `Hash::hash`, `Debug::fmt`) redirect to `bstd`'s
///   comptime `inline for` implementations (`#[blaze::auto_pub_struct(..)]`,
///   `#[lang = "blaze_auto_partial_eq" | "blaze_auto_hash" | "blaze_auto_debug_fmt"]`) so `bstd`
///   owns the field traversal and formatting rather than hardcoding derive generators in the
///   compiler.
///
/// Confirms the solver proves the trait goal (`program.holds_args`) before redirecting.
pub(crate) fn language_auto_struct_method_adt<P: FrontEnd>(
    program: &P,
    caller: usize,
    called: Instance,
    trait_: ItemKey,
    ground: &mut PortableTys<'_>,
) -> Result<Option<(ItemKey, List)>, ResolveError> {
    if program.lang_trait_fn(LangItem::Clone, "clone_from") == Some(called.item) {
        let Some(me) = adt_self(called, ground)? else { return Ok(None) };
        return Ok(program.holds_args(caller, trait_, &[me], ground)?.then_some((called.item, called.args)));
    }
    if program.lang_trait_fn(LangItem::Eq, "assert_receiver_is_total_eq") == Some(called.item) {
        let Some(me) = adt_self(called, ground)? else { return Ok(None) };
        return Ok(program.holds_args(caller, trait_, &[me], ground)?.then_some((called.item, called.args)));
    }
    if program.lang_trait_fn(LangItem::PartialEq, "ne") == Some(called.item) {
        let &[me, rhs] = ground.view().list(called.args).map_err(ResolveError::Check)? else {
            return Ok(None);
        };
        if me != rhs || !matches!(ground.view().node(me).map_err(ResolveError::Check)?, PNode::Adt(..)) {
            return Ok(None);
        }
        return Ok(program.holds_args(caller, trait_, &[me, me], ground)?.then_some((called.item, called.args)));
    }
    if program.lang_trait_fn(LangItem::Hash, "hash_slice") == Some(called.item) {
        let &[me, _hasher] = ground.view().list(called.args).map_err(ResolveError::Check)? else {
            return Ok(None);
        };
        if !matches!(ground.view().node(me).map_err(ResolveError::Check)?, PNode::Adt(..)) {
            return Ok(None);
        }
        return Ok(program.holds_args(caller, trait_, &[me], ground)?.then_some((called.item, called.args)));
    }
    if program.lang_trait_fn(LangItem::PartialEq, "eq") == Some(called.item) {
        let &[me, rhs] = ground.view().list(called.args).map_err(ResolveError::Check)? else {
            return Ok(None);
        };
        if me != rhs || !matches!(ground.view().node(me).map_err(ResolveError::Check)?, PNode::Adt(..)) {
            return Ok(None);
        }
        let Some(hook) = program.lang_named("blaze_auto_partial_eq") else { return Ok(None) };
        if !program.holds_args(caller, trait_, &[me, me], ground)? {
            return Ok(None);
        }
        let args = ground.intern_list(&[me]).map_err(ResolveError::Check)?;
        return Ok(Some((hook, args)));
    }
    if program.lang_trait_fn(LangItem::Hash, "hash") == Some(called.item) {
        let &[me, hasher] = ground.view().list(called.args).map_err(ResolveError::Check)? else {
            return Ok(None);
        };
        if !matches!(ground.view().node(me).map_err(ResolveError::Check)?, PNode::Adt(..)) {
            return Ok(None);
        }
        let Some(hook) = program.lang_named("blaze_auto_hash") else { return Ok(None) };
        if !program.holds_args(caller, trait_, &[me], ground)? {
            return Ok(None);
        }
        let args = ground.intern_list(&[me, hasher]).map_err(ResolveError::Check)?;
        return Ok(Some((hook, args)));
    }
    if program.lang_trait_fn(LangItem::FmtDebug, "fmt") == Some(called.item) {
        let Some(me) = adt_self(called, ground)? else { return Ok(None) };
        let Some(hook) = program.lang_named("blaze_auto_debug_fmt") else { return Ok(None) };
        if !program.holds_args(caller, trait_, &[me], ground)? {
            return Ok(None);
        }
        let args = ground.intern_list(&[me]).map_err(ResolveError::Check)?;
        return Ok(Some((hook, args)));
    }
    Ok(None)
}

/// Builtin `From::from` for structural error unions (`Self = A | B`, `T = A` or strict sub-union).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct LanguageFrom {
    /// The lang trait's `from`.
    pub from: ItemKey,
}

/// Recognizes a call to `From::from` where `Self` is a structural union `Dst` and `T` is a strict
/// member or strict sub-union of `Dst` (`Src != Dst`).
pub(crate) fn language_from<P: FrontEnd>(program: &P, called: Instance, ground: &PortableTys<'_>) -> Result<Option<LanguageFrom>, BuildError> {
    let Some(from) = program.lang_trait_fn(LangItem::From, "from") else { return Ok(None) };
    if called.item != from {
        return Ok(None);
    }
    let view = ground.view();
    let &[dst, src] = view.list(called.args).map_err(past_ground)? else { return Ok(None) };
    if dst == src {
        return Ok(None);
    }
    let PNode::Union(dst_l) = view.node(dst).map_err(past_ground)? else { return Ok(None) };
    let dst_members = view.list(dst_l).map_err(past_ground)?;
    let ok = match view.node(src).map_err(past_ground)? {
        PNode::Union(src_l) => {
            let src_members = view.list(src_l).map_err(past_ground)?;
            !src_members.is_empty()
                && src_members.len() < dst_members.len()
                && src_members.iter().all(|sm| dst_members.iter().any(|dm| dm == sm))
        }
        _ => dst_members.iter().any(|&dm| dm == src),
    };
    Ok(ok.then_some(LanguageFrom { from }))
}

/// Builtin `FnPtr` trait method (`addr`, `as_ptr`, `from_ptr`) for a function pointer `Self`
/// (`PNode::FnPtr`): the language provides the impl (no impl item in `core`), lowering the
/// function pointer directly to its address or raw pointer (or back from a pointer).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct LanguageFnPtr {
    /// The `FnPtr` trait method (`addr`, `as_ptr`, or `from_ptr`).
    pub item: ItemKey,
}

/// Whether `item` is one of the builtin `FnPtr` trait methods (`addr`, `as_ptr`, `from_ptr`).
pub(crate) fn is_language_fn_ptr_item<P: FrontEnd>(program: &P, item: ItemKey) -> bool {
    ["addr", "as_ptr", "from_ptr"]
        .into_iter()
        .any(|name| program.lang_trait_fn(LangItem::FnPtrTrait, name) == Some(item))
}

/// Recognizes a call to a builtin `FnPtr` trait method where `Self` is a function pointer.
pub(crate) fn language_fn_ptr<P: FrontEnd>(program: &P, called: Instance, ground: &PortableTys<'_>) -> Result<Option<LanguageFnPtr>, BuildError> {
    if !is_language_fn_ptr_item(program, called.item) {
        return Ok(None);
    }
    let Some(me) = only_arg(called, ground)? else { return Ok(None) };
    Ok(matches!(ground.view().node(me).map_err(past_ground)?, PNode::FnPtr(..)).then_some(LanguageFnPtr { item: called.item }))
}

/// Why a builtin clone's `Self: Copy` has no answer, or a shim's fn item self was not resolved
/// (fn_item_resolve.rs): the solver's (a record it could not make, a selection refused), or a
/// build fact (a closure's environment that could not be grounded at its arguments, a shim
/// instance's arguments past the ground table).
#[derive(Debug)]
pub(crate) enum NoteError {
    Resolve(ResolveError),
    Build(BuildError),
}

impl From<ResolveError> for NoteError {
    fn from(e: ResolveError) -> Self {
        NoteError::Resolve(e)
    }
}

impl From<BuildError> for NoteError {
    fn from(e: BuildError) -> Self {
        NoteError::Build(e)
    }
}

/// A `Clone::clone` instance whose `Self` is a type the language gives `Clone`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct CloneShim {
    /// The trait's `clone`.
    pub clone: ItemKey,
    /// `Self`.
    pub me: PTy,
}

/// The build's builtin clones: `Clone::clone` and `Copy` as the program declares them (`None`:
/// a `no_core` program without them, which calls no builtin clone or has nothing `Copy`), and
/// each `Self` met with its `Copy` answer.
pub(crate) struct Clones {
    clone: Option<ItemKey>,
    copy: Option<ItemKey>,
    /// Ground `Self`, whether it is `Copy`, and the tabled fn whose world asked it (the one
    /// the built function's own calls resolve in), in the order met; a handful a build.
    copies: RefCell<Covariant<'static, Vec<(PTy, bool, usize)>>>,
}

impl Clones {
    /// Asks the lang items once per build; a lookup the front end refuses stops it by name.
    /// `alloc` is the build's: it holds the `Self` met for the build.
    pub(crate) fn of<P: FrontEnd>(program: &P, alloc: Alloc<'static>) -> Result<Clones, LangRefusal> {
        Ok(Clones {
            clone: program.lang_trait_fn(LangItem::Clone, "clone"),
            copy: program.lang_item(LangItem::Copy)?,
            copies: RefCell::new(Covariant::new(Vec::new(), alloc)),
        })
    }

    /// `called` as a builtin `clone` (module doc), including `AUTO_COPY_PUB` ADTs (used once
    /// an instance has already been declared as the trait's `clone`); `Ok(None)` for any other
    /// call; `Err` when its arguments are not in the ground table.
    pub(crate) fn shim_of(&self, called: Instance, ground: &PortableTys<'_>) -> Result<Option<CloneShim>, BuildError> {
        let Some(clone) = self.clone else { return Ok(None) };
        if called.item != clone {
            return Ok(None);
        }
        let Some(me) = only_arg(called, ground)? else { return Ok(None) };
        Ok(match ground.view().node(me).map_err(past_ground)? {
            PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Closure { .. } | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Adt(..) => {
                Some(CloneShim { clone, me })
            }
            _ => None,
        })
    }

    /// Like [`Clones::shim_of`] excluding `PNode::Adt`, checked before `FrontEnd::resolve` so an
    /// explicit `impl Clone for S` always takes precedence.
    pub(crate) fn shim_of_non_adt(&self, called: Instance, ground: &PortableTys<'_>) -> Result<Option<CloneShim>, BuildError> {
        let Some(clone) = self.clone else { return Ok(None) };
        if called.item != clone {
            return Ok(None);
        }
        let Some(me) = only_arg(called, ground)? else { return Ok(None) };
        Ok(match ground.view().node(me).map_err(past_ground)? {
            PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Closure { .. } | PNode::FnDef(..) | PNode::FnPtr(..) => Some(CloneShim { clone, me }),
            _ => None,
        })
    }

    /// The tabled index of `called` as a builtin clone: the trait's `clone` row (`None` when the
    /// program tables no such fn: the call stays refused by name). `Self: Copy` is asked first,
    /// in fn `caller`'s world, and kept ([`Clones::copy_of`]).
    pub(crate) fn owner<P: FrontEnd>(
        &self,
        program: &P,
        facts: &dyn LayoutFacts,
        caller: usize,
        called: Instance,
        ground: &mut PortableTys<'_>,
        alloc: Alloc<'_>,
    ) -> Option<Result<usize, NoteError>> {
        let shim = match self.shim_of(called, ground) {
            Ok(shim) => shim?,
            Err(e) => return Some(Err(NoteError::Build(e))),
        };
        let c = program.fn_index(shim.clone)?;
        Some(self.note(program, facts, caller, shim, ground, alloc).map(|()| c))
    }

    /// [`Clones::owner`] for non-ADT types that never have user-written `impl Clone`.
    pub(crate) fn owner_non_adt<P: FrontEnd>(
        &self,
        program: &P,
        facts: &dyn LayoutFacts,
        caller: usize,
        called: Instance,
        ground: &mut PortableTys<'_>,
        alloc: Alloc<'_>,
    ) -> Option<Result<usize, NoteError>> {
        let shim = match self.shim_of_non_adt(called, ground) {
            Ok(shim) => shim?,
            Err(e) => return Some(Err(NoteError::Build(e))),
        };
        let c = program.fn_index(shim.clone)?;
        Some(self.note(program, facts, caller, shim, ground, alloc).map(|()| c))
    }

    /// Fallback after `FrontEnd::resolve` returned `ResolveError::NoImpl`: if `called` is
    /// `Clone::clone` for an `AUTO_COPY_PUB` `PNode::Adt` where `Self: Clone` holds, notes
    /// `Self: Copy` and returns the trait's `clone` row.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn owner_adt<P: FrontEnd>(
        &self,
        program: &P,
        facts: &dyn LayoutFacts,
        caller: usize,
        called: Instance,
        trait_: ItemKey,
        ground: &mut PortableTys<'_>,
        alloc: Alloc<'_>,
    ) -> Option<Result<usize, NoteError>> {
        let clone = self.clone?;
        if called.item != clone {
            return None;
        }
        let me = match adt_self(called, ground) {
            Ok(me) => me?,
            Err(e) => return Some(Err(NoteError::Resolve(e))),
        };
        match program.holds(caller, trait_, me, ground) {
            Ok(true) => {}
            Ok(false) => return None,
            Err(e) => return Some(Err(NoteError::Resolve(e))),
        }
        let c = program.fn_index(clone)?;
        let shim = CloneShim { clone, me };
        Some(self.note(program, facts, caller, shim, ground, alloc).map(|()| c))
    }

    /// Asks `shim`'s `Self: Copy` in fn `caller`'s world, once per `Self`. A fn item and a fn
    /// pointer are `Copy` (the Reference, "Special types and traits"); the solver says so where
    /// the program declares `Copy`, and with no `Copy` declared they have no field to clone, so
    /// their clone is their bytes either way. A closure: each capture (module doc).
    fn note<P: FrontEnd>(
        &self,
        program: &P,
        facts: &dyn LayoutFacts,
        caller: usize,
        shim: CloneShim,
        ground: &mut PortableTys<'_>,
        alloc: Alloc<'_>,
    ) -> Result<(), NoteError> {
        if self.copies.borrow().iter().any(|&(t, _, _)| t == shim.me) {
            return Ok(());
        }
        let node = ground.view().node(shim.me).map_err(|e| NoteError::Resolve(ResolveError::Check(e)))?;
        let copy = match (node, self.copy) {
            (PNode::FnDef(..) | PNode::FnPtr(..), _) => true,
            (_, None) => false,
            (PNode::Closure { owner, ordinal, args }, Some(copy)) => {
                let c = facts.closure(owner, ordinal).ok_or(NoteError::Build(BuildError::ClosureOwnerUnchecked { owner, ordinal }))?;
                let past = |_| NoteError::Build(BuildError::Malformed { what: "a list past the ground table" });
                let a = with alloc = alloc {
                    guard(Vec::from_slice(ground.view().list(args).map_err(past)?), alloc)
                };
                let env = blaze_build::ground(c.types, c.env, a.0.as_slice(), ground, alloc, facts).map_err(NoteError::Build)?;
                let PNode::Tuple(l) = ground.view().node(env).map_err(past)? else {
                    return Err(NoteError::Build(BuildError::Malformed { what: "a closure's environment that is not a tuple" }));
                };
                let fields = with alloc = alloc {
                    guard(Vec::from_slice(ground.view().list(l).map_err(past)?), alloc)
                };
                let mut all = true;
                for &f in fields.0.as_slice() {
                    if !program.holds(caller, copy, f, ground).map_err(NoteError::Resolve)? {
                        all = false;
                        break;
                    }
                }
                all
            }
            (_, Some(copy)) => program.holds(caller, copy, shim.me, ground).map_err(NoteError::Resolve)?,
        };
        let mut copies = self.copies.borrow_mut();
        with alloc = copies.get().1 {
            copies.push((shim.me, copy, caller));
        }
        Ok(())
    }

    /// `shim`'s `Self: Copy` as [`Clones::note`] asked it; `None` when it was not asked.
    pub(crate) fn copy_of(&self, shim: CloneShim) -> Option<bool> {
        self.copies.borrow().iter().find(|&&(t, _, _)| t == shim.me).map(|&(_, c, _)| c)
    }

    /// The tabled fn whose world asked `shim`'s `Self: Copy`: the world the built function's
    /// own calls resolve in (module doc); `None` when it was not asked.
    pub(crate) fn caller_of(&self, shim: CloneShim) -> Option<usize> {
        self.copies.borrow().iter().find(|&&(t, _, _)| t == shim.me).map(|&(_, _, c)| c)
    }

    /// The list a builtin clone's instance is keyed by: `[Self]`, then for a `Copy` self the
    /// `Copy` trait's item as a `FnDef` (a key part no type list of `clone` has), so the two
    /// functions a `Self` can have never share a key.
    pub(crate) fn key_args(&self, shim: CloneShim, ground: &mut PortableTys<'_>) -> Result<List, BuildError> {
        let full = |_| BuildError::Malformed { what: "the ground table is full" };
        let copy = self.copy_of(shim).ok_or(BuildError::Malformed { what: "a builtin `clone` keyed before its `Self: Copy` was asked" })?;
        match (copy, self.copy) {
            (true, Some(trait_)) => {
                let mark = ground.intern(PNode::FnDef(trait_, List::EMPTY)).map_err(full)?;
                ground.intern_list(&[shim.me, mark]).map_err(full)
            }
            _ => ground.intern_list(&[shim.me]).map_err(full),
        }
    }
}

#[cfg(test)]
mod auto_copy_pub_tests {
    use crate::refusal::SourceFile;
    use crate::run::{NewFront, run};

    const BLAZE: NewFront<'static> = NewFront {
        package: "ladder",
        edition: "blaze-2026.11",
        shelf: None,
        overflow: blaze_build::OverflowChecks::Off,
    };

    const RUST2024: NewFront<'static> = NewFront {
        package: "ladder",
        edition: "2024",
        shelf: None,
        overflow: blaze_build::OverflowChecks::Off,
    };

    const PRELUDE: &str = "#![feature(no_core, lang_items, negative_impls)]
#![no_core]
#![no_main]

#[lang = \"sized\"]
trait Sized {}

#[lang = \"copy\"]
trait Copy: Clone {}

#[lang = \"clone\"]
trait Clone {
    fn clone(&self) -> Self;
    fn clone_from(&mut self, source: &Self) {
        *self = source.clone();
    }
}

#[lang = \"drop\"]
trait Drop {
    fn drop(&mut self);
}

impl Copy for i32 {}
impl Clone for i32 {
    fn clone(&self) -> Self { *self }
}

impl Copy for u32 {}
impl Clone for u32 {
    fn clone(&self) -> Self { *self }
}
";

    fn run_edition(front: NewFront<'static>, body: &str) -> Result<u8, crate::run::RunError> {
        let alloc = blaze_own::testing::heap().alloc();
        let text = with alloc = alloc {
            let mut text = crate::guarded::guard(blaze_own::cap::String::with_capacity(PRELUDE.len() + body.len()), alloc);
            text.0.push_str(PRELUDE);
            text.0.push_str(body);
            text
        };
        let files = [SourceFile { path: "src/main.rs", text: text.0.as_str() }];
        run(&files, "src/main.rs", None, front, blaze_own::testing::heap().shared())
    }

    #[test]
    fn blaze_all_pub_structs_auto_copy_and_clone_run() {
        let got = run_edition(
            BLAZE,
            "
pub struct Pos { pub x: i32, pub y: i32 }
pub struct Health(pub u32);
pub struct Alive;
pub struct Pair<T> { pub a: T, pub b: T }

fn sum_pos(p: Pos) -> i32 { p.x + p.y }
fn take_alive(_a: Alive) -> i32 { 1 }
fn dup<T: Clone>(x: &T) -> T { x.clone() }
fn use_copy<T: Copy>(x: T) -> (T, T) { (x, x) }

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let p = Pos { x: 10, y: 20 };
    let (p1, p2) = use_copy(p);
    let p3 = dup(&p);
    let h = Health(7);
    let h2 = h.clone();
    let a = Alive;
    let a_sum = take_alive(a) + take_alive(a) + take_alive(a.clone());
    let pair = Pair { a: 2, b: 3 };
    let pair2 = pair;
    let pair3 = pair.clone();
    sum_pos(p1) + sum_pos(p2) + sum_pos(p3) + (h.0 + h2.0) as i32 + a_sum + pair2.a + pair2.b + pair3.a + pair3.b
}
",
        );
        // 30 + 30 + 30 + 14 + 3 + 5 + 5 = 117
        assert_eq!(got.unwrap(), 117);
    }

    #[test]
    fn blaze_non_copy_clone_struct_synthesizes_field_clone() {
        let got = run_edition(
            BLAZE,
            "
struct Custom { v: i32 }
impl Clone for Custom {
    fn clone(&self) -> Self { Custom { v: self.v + 5 } }
}

pub struct Wrapper {
    pub tag: i32,
    pub inner: Custom,
}

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let w = Wrapper { tag: 10, inner: Custom { v: 7 } };
    let w2 = w.clone();
    w.tag + w.inner.v + w2.tag + w2.inner.v
}
",
        );
        // 10 + 7 + 10 + 12 = 39
        assert_eq!(got.unwrap(), 39);
    }

    #[test]
    fn blaze_explicit_impl_clone_wins_without_ambiguity() {
        let got = run_edition(
            BLAZE,
            "
pub struct Pos { pub x: i32, pub y: i32 }
impl Clone for Pos {
    fn clone(&self) -> Self { Pos { x: self.x + 100, y: self.y } }
}

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let p = Pos { x: 3, y: 4 };
    let q = p.clone();
    q.x + q.y
}
",
        );
        assert_eq!(got.unwrap(), 107);
    }

    #[test]
    fn blaze_negative_impl_copy_rejects_copy_while_keeping_clone() {
        let copy_res = run_edition(
            BLAZE,
            "
pub struct BigBuf { pub x: i32 }
impl !Copy for BigBuf {}
fn need_copy<T: Copy>(x: T) -> T { x }

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let b = BigBuf { x: 1 };
    need_copy(b).x
}
",
        );
        assert!(copy_res.is_err(), "BigBuf with impl !Copy must not satisfy Copy");

        let clone_res = run_edition(
            BLAZE,
            "
pub struct BigBuf { pub x: i32 }
impl !Copy for BigBuf {}

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let b = BigBuf { x: 42 };
    let c = b.clone();
    b.x + c.x
}
",
        );
        assert_eq!(clone_res.unwrap(), 84);
    }

    #[test]
    fn blaze_private_field_private_unit_and_drop_stay_move_only() {
        let priv_field = run_edition(
            BLAZE,
            "
pub struct Mixed { pub x: i32, secret: i32 }
fn need_copy<T: Copy>(x: T) -> T { x }
#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    need_copy(Mixed { x: 1, secret: 2 }).x
}
",
        );
        assert!(priv_field.is_err(), "struct with private field must not be auto-Copy");

        let priv_tuple = run_edition(
            BLAZE,
            "
pub struct Handle(u32);
fn need_copy<T: Copy>(x: T) -> T { x }
#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    need_copy(Handle(1)).0 as i32
}
",
        );
        assert!(priv_tuple.is_err(), "tuple struct with private field must not be auto-Copy");

        let priv_unit = run_edition(
            BLAZE,
            "
struct SecretToken;
fn need_copy<T: Copy>(x: T) -> T { x }
#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let _ = need_copy(SecretToken);
    0
}
",
        );
        assert!(priv_unit.is_err(), "private unit struct must not be auto-Copy");

        let has_drop = run_edition(
            BLAZE,
            "
pub struct Guard { pub x: i32 }
impl Drop for Guard { fn drop(&mut self) {} }
fn need_copy<T: Copy>(x: T) -> T { x }
#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    need_copy(Guard { x: 1 }).x
}
",
        );
        assert!(has_drop.is_err(), "struct with Drop must not be auto-Copy");
    }

    #[test]
    fn rust_2024_edition_is_unaffected() {
        let res = run_edition(
            RUST2024,
            "
pub struct Pos { pub x: i32, pub y: i32 }
fn need_copy<T: Copy>(x: T) -> T { x }
#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    need_copy(Pos { x: 1, y: 2 }).x
}
",
        );
        assert!(res.is_err(), "Rust 2024 structs must NOT get auto-Copy");
    }

    #[test]
    fn blaze_auto_copy_pub_clone_from_and_explicit_override() {
        let got = run_edition(
            BLAZE,
            "
pub struct Pos { pub x: i32, pub y: i32 }

pub struct CustomCf { pub x: i32 }
impl Clone for CustomCf {
    fn clone(&self) -> Self { CustomCf { x: self.x + 1 } }
    fn clone_from(&mut self, source: &Self) { self.x = source.x + 50; }
}

fn overwrite<T: Clone>(dst: &mut T, src: &T) {
    dst.clone_from(src);
}

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let src = Pos { x: 10, y: 20 };
    let mut a = Pos { x: 0, y: 0 };
    a.clone_from(&src);                                 // 30
    let mut b = Pos { x: 0, y: 0 };
    overwrite(&mut b, &src);                            // 30
    let mut c = Pos { x: 0, y: 0 };
    let f: fn(&mut Pos, &Pos) = Clone::clone_from;
    f(&mut c, &src);                                    // 30

    let mut ov = CustomCf { x: 0 };
    ov.clone_from(&CustomCf { x: 7 });                  // 57 (default would be 8)

    // 30 + 30 + 30 + 57 = 147
    a.x + a.y + b.x + b.y + c.x + c.y + ov.x
}
",
        );
        assert_eq!(got.unwrap(), 147);
    }

    const STRUCTURAL_PRELUDE: &str = "
#[lang = \"eq\"]
trait PartialEq<Rhs = Self> {
    fn eq(&self, other: &Rhs) -> bool;
    fn ne(&self, other: &Rhs) -> bool { !self.eq(other) }
}

#[lang = \"blaze_eq\"]
trait Eq: PartialEq {
    fn assert_receiver_is_total_eq(&self) {}
}

trait Hasher {
    fn write_i32(&mut self, v: i32);
}

#[lang = \"blaze_hash\"]
trait Hash {
    fn hash<H: Hasher>(&self, state: &mut H);
}

struct FmtBuf { acc: i32 }
impl FmtBuf {
    fn push(&mut self, v: i32) { self.acc = self.acc * 10 + v; }
}

#[lang = \"blaze_debug\"]
trait Debug {
    fn fmt(&self, f: &mut FmtBuf) -> i32;
}

impl PartialEq for i32 {
    fn eq(&self, other: &i32) -> bool { *self == *other }
}
impl Eq for i32 {}
impl Hash for i32 {
    fn hash<H: Hasher>(&self, state: &mut H) { state.write_i32(*self); }
}
impl Debug for i32 {
    fn fmt(&self, f: &mut FmtBuf) -> i32 { f.push(*self); f.acc }
}

impl Copy for f64 {}
impl Clone for f64 { fn clone(&self) -> Self { *self } }
impl PartialEq for f64 { fn eq(&self, other: &f64) -> bool { *self == *other } }
impl Debug for f64 { fn fmt(&self, f: &mut FmtBuf) -> i32 { f.push(9); f.acc } }

struct AccHasher { acc: i32 }
impl Hasher for AccHasher {
    fn write_i32(&mut self, v: i32) { self.acc = self.acc * 31 + v; }
}

#[blaze::auto_pub_struct(PartialEq)]
#[lang = \"blaze_auto_partial_eq\"]
fn auto_partial_eq<T>(lhs: &T, rhs: &T) -> bool {
    inline for (a, b) in zip_fields(lhs, rhs) {
        if !PartialEq::eq(a, b) {
            return false;
        }
    }
    true
}

#[blaze::auto_pub_struct(Hash)]
#[lang = \"blaze_auto_hash\"]
fn auto_hash<T, H: Hasher>(this: &T, state: &mut H) {
    inline for (_name, val) in this {
        Hash::hash(val, state);
    }
}

#[blaze::auto_pub_struct(Debug)]
#[lang = \"blaze_auto_debug_fmt\"]
fn auto_debug_fmt<T>(this: &T, f: &mut FmtBuf) -> i32 {
    let mut last = 0;
    inline for (_name, val) in this {
        last = Debug::fmt(val, f);
    }
    last
}
";

    fn run_structural(front: NewFront<'static>, body: &str) -> Result<u8, crate::run::RunError> {
        let alloc = blaze_own::testing::heap().alloc();
        let text = with alloc = alloc {
            let mut text = crate::guarded::guard(
                blaze_own::cap::String::with_capacity(PRELUDE.len() + STRUCTURAL_PRELUDE.len() + body.len()),
                alloc,
            );
            text.0.push_str(PRELUDE);
            text.0.push_str(STRUCTURAL_PRELUDE);
            text.0.push_str(body);
            text
        };
        let files = [SourceFile { path: "src/main.rs", text: text.0.as_str() }];
        run(&files, "src/main.rs", None, front, blaze_own::testing::heap().shared())
    }

    #[test]
    fn blaze_all_pub_struct_gets_all_six_structural_traits_via_bstd_hooks() {
        let got = run_structural(
            BLAZE,
            "
pub struct Pos { pub x: i32, pub y: i32 }

fn need_all<T: Debug + PartialEq + Eq + Hash + Clone + Copy>(v: &T) -> i32 {
    let mut h = AccHasher { acc: 0 };
    v.hash(&mut h);
    let mut f = FmtBuf { acc: 0 };
    let _ = v.fmt(&mut f);
    let c = v.clone();
    if *v == c && !(*v != c) {
        h.acc + f.acc
    } else {
        0
    }
}

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let a = Pos { x: 1, y: 2 };
    let b = Pos { x: 1, y: 3 };
    if a == b {
        return 0;
    }
    // h.acc = 1 * 31 + 2 = 33; f.acc = 1 * 10 + 2 = 12; total = 45
    need_all(&a)
}
",
        );
        assert_eq!(got.unwrap(), 45);
    }

    #[test]
    fn blaze_linear_all_pub_struct_gets_borrow_traits_but_not_copy_or_clone() {
        let ok = run_structural(
            BLAZE,
            "
#[blaze::linear]
pub struct Token { pub id: i32 }

impl Token {
    #[blaze::consumes]
    fn finish(self) -> i32 {
        let Token { id } = self;
        id
    }
}

fn check_borrow_traits<T: Debug + PartialEq + Eq + Hash>(a: &T, b: &T) -> i32 {
    let mut h = AccHasher { acc: 0 };
    a.hash(&mut h);
    let mut f = FmtBuf { acc: 0 };
    let _ = a.fmt(&mut f);
    if *a == *b { h.acc + f.acc } else { 0 }
}

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let t1 = Token { id: 7 };
    let t2 = Token { id: 7 };
    let score = check_borrow_traits(&t1, &t2);
    score + t1.finish() + t2.finish()
}
",
        );
        // score = 7 + 7 = 14; finish = 7 + 7 = 14; total = 28
        assert_eq!(ok.unwrap(), 28);

        let no_clone = run_structural(
            BLAZE,
            "
#[blaze::linear]
pub struct Token { pub id: i32 }
fn need_clone<T: Clone>(x: &T) -> T { x.clone() }
#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let t = Token { id: 1 };
    let _ = need_clone(&t);
    0
}
",
        );
        assert!(no_clone.is_err(), "#[blaze::linear] struct must not get auto-Clone");
    }

    #[test]
    fn blaze_non_copy_and_non_eq_fields_do_not_break_other_auto_traits() {
        let ok = run_structural(
            BLAZE,
            "
struct Owned { v: i32 }
impl Clone for Owned { fn clone(&self) -> Self { Owned { v: self.v } } }
impl PartialEq for Owned { fn eq(&self, o: &Self) -> bool { self.v == o.v } }
impl Eq for Owned {}
impl Hash for Owned { fn hash<H: Hasher>(&self, s: &mut H) { s.write_i32(self.v); } }
impl Debug for Owned { fn fmt(&self, f: &mut FmtBuf) -> i32 { f.push(self.v); f.acc } }

pub struct User { pub id: i32, pub name: Owned }
pub struct Metric { pub id: i32, pub score: f64 }

fn check_user<T: Debug + PartialEq + Eq + Hash + Clone>(u: &T) -> bool {
    let c = u.clone();
    *u == c
}
fn check_metric<T: Debug + PartialEq + Clone + Copy>(m: &T) -> bool {
    let c = *m;
    *m == c
}

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let u = User { id: 3, name: Owned { v: 4 } };
    let m = Metric { id: 5, score: 1.5 };
    if check_user(&u) && check_metric(&m) { 42 } else { 0 }
}
",
        );
        assert_eq!(ok.unwrap(), 42);
    }

    #[test]
    fn blaze_explicit_impl_and_no_auto_override_cleanly_and_rust_edition_unaffected() {
        let ok = run_structural(
            BLAZE,
            "
#[blaze::no_auto(Copy)]
pub struct CustomDbg { pub x: i32 }
impl Debug for CustomDbg {
    fn fmt(&self, f: &mut FmtBuf) -> i32 { f.push(self.x + 10); f.acc }
}

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let a = CustomDbg { x: 5 };
    let b = a.clone();
    let mut f = FmtBuf { acc: 0 };
    if a == b { a.fmt(&mut f) } else { 0 }
}
",
        );
        assert_eq!(ok.unwrap(), 15);

        let no_copy = run_structural(
            BLAZE,
            "
#[blaze::no_auto(Copy)]
pub struct CustomDbg { pub x: i32 }
fn need_copy<T: Copy>(x: T) -> T { x }
#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    need_copy(CustomDbg { x: 1 }).x
}
",
        );
        assert!(no_copy.is_err(), "#[blaze::no_auto(Copy)] must suppress auto Copy");

        let rust_unaffected = run_structural(
            RUST2024,
            "
pub struct Pos { pub x: i32, pub y: i32 }
fn need_debug<T: Debug>(x: &T) -> i32 {
    let mut f = FmtBuf { acc: 0 };
    x.fmt(&mut f)
}
#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    need_debug(&Pos { x: 1, y: 2 })
}
",
        );
        assert!(rust_unaffected.is_err(), "Rust 2024 structs must not get auto Debug");
    }
}
