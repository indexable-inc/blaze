//! Builtin Clone for tuples, records, unions, closures, function items and pointers,
//! plus automatic public structs after written impl selection fails.
//!
//! Both walks table the shim at the trait method and use [`CloneShim::plan`] for
//! lowering and cache identity. The whole-program walk saves the asking caller
//! alongside its plan for resolving field clones. The lazy record walk can ask
//! directly in the trait method's world (world_items.rs `ctor_world`) and replays
//! the selection on cache hits. Coherence makes these ground answers global.
//!
//! A closure's `Copy` is asked capture by capture (the Reference: a closure is `Copy` "if it
//! captures values only by immutable reference or by values that are `Copy`"), each capture's
//! type its environment's field: the solver's closure type has no upvars yet (blaze-typeck
//! infer/facts.rs, "The upvars: `()`", the wiring's known limit), so its answer for the closure
//! as a whole would call every closure `Copy`.

use core::cell::RefCell;

use blaze_build::layout::LayoutFacts;
use blaze_build::{BuildError, Instance};
use blaze_hash::cap::Map;
use blaze_own::Alloc;
use blaze_own::cap::Vec;
use crate::guarded::{Covariant, guard};
use blaze_typeck::{ItemKey, LangItem, List, PNode, PTy, PortableTys, ResolveError};

use crate::fn_shim::past_ground;
use crate::seam::{FrontEnd, LangRefusal};

/// Only language-provided shims use this policy. Written impls keep their own bodies.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CopyRule {
    Always,
    Solver,
    Captures { owner: ItemKey, ordinal: u32, args: List },
}

impl CopyRule {
    fn of(node: PNode) -> Option<Self> {
        match node {
            PNode::FnDef(..) | PNode::FnPtr(..) => Some(Self::Always),
            PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Adt(..) => Some(Self::Solver),
            PNode::Closure { owner, ordinal, args } => Some(Self::Captures { owner, ordinal, args }),
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
            | PNode::Str | PNode::Never | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..)
            | PNode::Array(..) | PNode::Slice(_) | PNode::Pat(..) | PNode::Future(..)
            | PNode::Coroutine { .. } | PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(..)
            | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(_)
            | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_)
            | PNode::Foreign(_) => None,
        }
    }
}

/// Recognize a tabled shim without asking the solver. Before impl selection, leave ADTs
/// to the resolver so explicit implementations (including clone_from) always win.
fn recognize(method: Option<ItemKey>, called: Instance, ground: &PortableTys<'_>, include_adt: bool) -> Result<Option<CloneShim>, BuildError> {
    if method != Some(called.item) {
        return Ok(None);
    }
    let Some(me) = only_arg(called, ground)? else { return Ok(None) };
    let node = ground.view().node(me).map_err(past_ground)?;
    if !include_adt && matches!(node, PNode::Adt(..)) {
        return Ok(None);
    }
    Ok(CloneShim::of(called.item, me, node))
}

pub(crate) fn language_clone<P: FrontEnd>(program: &P, called: Instance, ground: &PortableTys<'_>) -> Result<Option<CloneShim>, BuildError> {
    recognize(program.lang_trait_fn(LangItem::Clone, "clone"), called, ground, true)
}

/// The single argument of `called` (a `Clone` method's `Self`), `Ok(None)` when it has another
/// count; `Err` when its list is not in the ground table.
fn only_arg(called: Instance, ground: &PortableTys<'_>) -> Result<Option<PTy>, BuildError> {
    let &[me] = ground.view().list(called.args).map_err(past_ground)? else { return Ok(None) };
    Ok(Some(me))
}

/// Builtin `Clone::clone` for types that can never have a user-written `impl Clone` (checked
/// before `FrontEnd::resolve`). `PNode::Adt` is intentionally excluded here so an explicit
/// `impl Clone for S` always wins via `resolve`; see [`language_clone_adt`].
pub(crate) fn language_clone_unconditional<P: FrontEnd>(program: &P, called: Instance, ground: &PortableTys<'_>) -> Result<Option<CloneShim>, BuildError> {
    recognize(program.lang_trait_fn(LangItem::Clone, "clone"), called, ground, false)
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
) -> Result<Option<CloneShim>, ResolveError> {
    let Some(clone) = program.lang_trait_fn(LangItem::Clone, "clone") else {
        return Ok(None);
    };
    if called.item != clone {
        return Ok(None);
    }
    let Some(me) = adt_self(called, ground)? else { return Ok(None) };
    if program.holds(caller, trait_, me, ground)? {
        Ok(CloneShim::of(clone, me, ground.view().node(me).map_err(ResolveError::Check)?))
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
    Ok(recognize(program.lang_trait_fn(LangItem::Clone, "clone_from"), called, ground, false)?.map(|shim| shim.clone))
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
    let ok = if let PNode::Union(src_l) = view.node(src).map_err(past_ground)? {
        let src_members = view.list(src_l).map_err(past_ground)?;
        !src_members.is_empty()
            && src_members.len() < dst_members.len()
            && src_members.iter().all(|sm| dst_members.iter().any(|dm| dm == sm))
    } else {
        dst_members.contains(&src)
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
    me: PTy,
    rule: CopyRule,
}

/// Compute the code key together with the decision. A closure's ground environment
/// can change its ABI without changing its name, even if both versions are Copy.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ClonePlan {
    pub bytes: bool,
    pub key_args: List,
}

/// Follow the same by-value edges as layout's parts. Append each identity and
/// grounded environment once, in field order. Return Self's own capture list
/// for the solver, which does not yet see closure upvars.
fn capture_keys(
    me: PTy,
    facts: &dyn LayoutFacts,
    ground: &mut PortableTys<'_>,
    key: &mut Vec<PTy>,
) -> Result<Option<List>, BuildError> using alloc: Alloc<'_> {
    let mut captures = None;
    let mut todo = guard(Vec::new(), alloc);
    let mut done = guard(Map::<PTy, bool>::new(), alloc);
    todo.0.push((me, Some(0usize)));
    while let Some((ty, depth)) = todo.0.pop() {
        let Some(depth) = depth else {
            done.0.insert(ty, true);
            continue;
        };
        match done.0.get(&ty).copied() {
            Some(true) => continue,
            Some(false) => return Err(BuildError::Malformed { what: "recursive by-value clone field" }),
            None => {}
        }
        if depth >= 256 {
            return Err(BuildError::Malformed { what: "clone field nesting exceeds 256 levels" });
        }
        done.0.insert(ty, false);
        todo.0.push((ty, None));
        let child = Some(depth + 1);
        let view = ground.view();
        let node = view.node(ty).map_err(past_ground)?;
        match node {
            PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) => {
                for &field in view.list(l).map_err(past_ground)?.iter().rev() {
                    todo.0.push((field, child));
                }
            }
            PNode::Array(t, _) | PNode::Slice(t) | PNode::Pat(t, _) => todo.0.push((t, child)),
            PNode::Adt(item, l) => {
                let adt = facts.adt(item).ok_or(BuildError::NoAdt { adt: item })?;
                let args = guard(Vec::from_slice(view.list(l).map_err(past_ground)?), alloc);
                if usize::try_from(adt.generics) != Ok(args.0.len()) {
                    return Err(BuildError::Malformed { what: "wrong generic argument count for clone field" });
                }
                for field in adt.fields.iter().rev() {
                    let t = blaze_build::ground(adt.types, field.ty, args.0.as_slice(), ground, alloc, facts)?;
                    todo.0.push((t, child));
                }
            }
            PNode::Closure { owner, ordinal, args } | PNode::Coroutine { owner, ordinal, args } => {
                let (types, env) = if matches!(node, PNode::Closure { .. }) {
                    let c = facts.closure(owner, ordinal).ok_or(BuildError::ClosureOwnerUnchecked { owner, ordinal })?;
                    (c.types, c.env)
                } else {
                    let c = facts.coroutine(owner, ordinal).ok_or(BuildError::CoroutineOwnerUnchecked { owner, ordinal })?;
                    (c.types, c.env)
                };
                let args = guard(Vec::from_slice(view.list(args).map_err(past_ground)?), alloc);
                let env = blaze_build::ground(types, env, args.0.as_slice(), ground, alloc, facts)?;
                let PNode::Tuple(fields) = ground.view().node(env).map_err(past_ground)? else {
                    return Err(BuildError::Malformed { what: "a capture environment that is not a tuple" });
                };
                if ty == me {
                    captures = Some(fields);
                } else {
                    key.push(ty);
                }
                key.push(env);
                todo.0.push((env, child));
            }
            PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Bool | PNode::Char | PNode::Int(_)
            | PNode::Uint(_) | PNode::Float(_) | PNode::Str | PNode::Never | PNode::Ref(..)
            | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Future(..) | PNode::Param(_)
            | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
            | PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::Dynamic(_)
            | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_) => {}
        }
    }
    Ok(captures)
}

impl CloneShim {
    fn of(clone: ItemKey, me: PTy, node: PNode) -> Option<Self> {
        CopyRule::of(node).map(|rule| Self { clone, me, rule })
    }

    /// Ground closure captures before querying Copy. The solver currently sees empty
    /// upvars for the closure itself. Both builders use this exact decision.
    pub(crate) fn plan(
        self,
        copy: Option<ItemKey>,
        facts: &dyn LayoutFacts,
        ground: &mut PortableTys<'_>,
        alloc: Alloc<'_>,
        mut holds: impl FnMut(ItemKey, PTy, &mut PortableTys<'_>) -> Result<bool, ResolveError>,
    ) -> Result<ClonePlan, NoteError> {
        let mut key = guard(Vec::new(), alloc);
        with alloc = alloc { key.0.push(self.me) };
        let captures = with alloc = alloc { capture_keys(self.me, facts, ground, &mut key.0)? };
        let bytes = match (self.rule, copy) {
            (CopyRule::Always, _) => true,
            (CopyRule::Solver, None) => false,
            (CopyRule::Solver, Some(copy)) => holds(copy, self.me, ground)?,
            (CopyRule::Captures { .. }, copy) => {
                let l = captures.ok_or(BuildError::Malformed { what: "missing clone capture list" })?;
                let mut all = copy.is_some();
                if let Some(copy) = copy {
                    let fields = with alloc = alloc {
                        guard(Vec::from_slice(ground.view().list(l).map_err(past_ground)?), alloc)
                    };
                    for &field in fields.0.as_slice() {
                        if !holds(copy, field, ground)? {
                            all = false;
                            break;
                        }
                    }
                }
                all
            }
        };
        let full = |_| BuildError::Malformed { what: "the ground table is full" };
        if let (true, Some(item)) = (bytes, copy) {
            let mark = ground.intern(PNode::FnDef(item, List::EMPTY)).map_err(full)?;
            with alloc = alloc { key.0.push(mark) };
        }
        let key_args = ground.intern_list(key.0.as_slice()).map_err(full)?;
        Ok(ClonePlan { bytes, key_args })
    }
}

/// The build's builtin clones: `Clone::clone` and `Copy` as the program declares them (`None`:
/// a `no_core` program without them, which calls no builtin clone or has nothing `Copy`), and
/// each `Self` met with its `Copy` answer.
pub(crate) struct Clones {
    clone: Option<ItemKey>,
    copy: Option<ItemKey>,
    /// Each ground Self's decision and the first caller whose world resolved it.
    copies: RefCell<Covariant<'static, Map<PTy, (ClonePlan, usize)>>>,
}

impl Clones {
    /// Asks the lang items once per build; a lookup the front end refuses stops it by name.
    /// `alloc` is the build's: it holds the `Self` met for the build.
    pub(crate) fn of<P: FrontEnd>(program: &P, alloc: Alloc<'static>) -> Result<Clones, LangRefusal> {
        Ok(Clones {
            clone: program.lang_trait_fn(LangItem::Clone, "clone"),
            copy: program.lang_item(LangItem::Copy)?,
            copies: RefCell::new(Covariant::new(Map::new(), alloc)),
        })
    }

    /// `called` as a builtin `clone` (module doc), including `AUTO_COPY_PUB` ADTs (used once
    /// an instance has already been declared as the trait's `clone`); `Ok(None)` for any other
    /// call; `Err` when its arguments are not in the ground table.
    pub(crate) fn shim_of(&self, called: Instance, ground: &PortableTys<'_>) -> Result<Option<CloneShim>, BuildError> {
        recognize(self.clone, called, ground, true)
    }

    /// The tabled index of `called` as a builtin clone: the trait's `clone` row (`None` when the
    /// program tables no such fn: the call stays refused by name). `Self: Copy` is asked first,
    /// in fn `caller`'s world, and kept ([`Clones::plan_of`]).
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
        let shim = match recognize(self.clone, called, ground, false) {
            Ok(shim) => shim?,
            Err(e) => return Some(Err(NoteError::Build(e))),
        };
        let c = program.fn_index(shim.clone)?;
        Some(self.note(program, facts, caller, shim, ground, alloc).map(|()| c))
    }

    /// Fallback after `FrontEnd::resolve` returned `ResolveError::NoImpl`: if `called` is
    /// `Clone::clone` for an `AUTO_COPY_PUB` `PNode::Adt` where `Self: Clone` holds, notes
    /// `Self: Copy` and returns the trait's `clone` row.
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
        let shim = match language_clone_adt(program, caller, called, trait_, ground) {
            Ok(shim) => shim?,
            Err(e) => return Some(Err(NoteError::Resolve(e))),
        };
        let c = program.fn_index(shim.clone)?;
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
        if self.copies.borrow().contains_key(&shim.me) {
            return Ok(());
        }
        let plan = shim.plan(self.copy, facts, ground, alloc, |trait_, ty, ground| {
            program.holds(caller, trait_, ty, ground)
        })?;
        let mut copies = self.copies.borrow_mut();
        with alloc = copies.get().1 {
            copies.insert(shim.me, (plan, caller));
        }
        Ok(())
    }

    /// A shim cannot be keyed or built without its recorded decision and caller.
    pub(crate) fn plan_of(&self, shim: CloneShim) -> Result<(ClonePlan, usize), BuildError> {
        self.copies.borrow().get().0.get(&shim.me).copied()
            .ok_or(BuildError::Malformed { what: "a builtin `clone` used before its `Self: Copy` was asked" })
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
        assert_eq!(crate::must_ok(got, "run clone fixture"), 117);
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
        assert_eq!(crate::must_ok(got, "run clone fixture"), 39);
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
        assert_eq!(crate::must_ok(got, "run clone fixture"), 107);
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
        assert_eq!(crate::must_ok(clone_res, "run clone fixture"), 84);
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
        assert_eq!(crate::must_ok(got, "run clone fixture"), 147);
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
        assert_eq!(crate::must_ok(got, "run clone fixture"), 45);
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
    let score = check_borrow_traits(a: &t1, b: &t2);
    score + t1.finish() + t2.finish()
}
",
        );
        // score = 7 + 7 = 14; finish = 7 + 7 = 14; total = 28
        assert_eq!(crate::must_ok(ok, "run clone fixture"), 28);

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
        assert_eq!(crate::must_ok(ok, "run clone fixture"), 42);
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
        assert_eq!(crate::must_ok(ok, "run clone fixture"), 15);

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

#[cfg(test)]
#[test]
fn clone_plan_keys_the_solver_answer_and_grounded_captures() {
    use blaze_build::layout::{ClosureFacts, Missing, ReprAttrs, ValidRange};
    use blaze_typeck::{Adt, AdtKind, FnPtrHeader, RecordSchema, UintTy};

    struct Facts<'a>(ClosureFacts<'a>);
    impl LayoutFacts for Facts<'_> {
        fn adt(&self, _: ItemKey) -> Option<Adt<'_>> {
            Some(Adt { kind: AdtKind::Struct, generics: 1, variants: &[], fields: &[], types: self.0.types })
        }
        fn repr(&self, item: ItemKey) -> Result<ReprAttrs, Missing> { Err(Missing { item }) }
        fn discriminant(&self, item: ItemKey, _: u32) -> Result<Option<i128>, Missing> { Err(Missing { item }) }
        fn valid_range(&self, item: ItemKey) -> Result<ValidRange, Missing> { Err(Missing { item }) }
        fn closure(&self, owner: ItemKey, ordinal: u32) -> Option<ClosureFacts<'_>> {
            (owner == ItemKey(3) && ordinal == 0).then_some(self.0)
        }
    }

    let alloc = blaze_own::testing::heap().alloc();
    let mut types = PortableTys::new_in(alloc);
    let param = crate::must_ok(types.intern(PNode::Param(0)), "intern param");
    let flag = crate::must_ok(types.intern(PNode::Bool), "intern flag");
    let fields = crate::must_ok(types.intern_list(&[flag, param]), "intern fields");
    let env = crate::must_ok(types.intern(PNode::Tuple(fields)), "intern env");
    let io = crate::must_ok(types.intern_list(&[flag]), "intern io");
    let sig = crate::must_ok(types.intern(PNode::FnPtr(io, FnPtrHeader::RUST)), "intern sig");
    let empty = crate::must_ok(types.intern(PNode::Tuple(List::EMPTY)), "intern empty");
    let byte = crate::must_ok(types.intern(PNode::Uint(UintTy::U8)), "intern byte");
    let wide = crate::must_ok(types.intern(PNode::Uint(UintTy::U64)), "intern wide");
    let byte_fields = crate::must_ok(types.intern_list(&[byte]), "intern byte fields");
    let wide_fields = crate::must_ok(types.intern_list(&[wide]), "intern wide fields");
    let byte_env = crate::must_ok(types.intern(PNode::Tuple(byte_fields)), "intern byte env");
    let wide_env = crate::must_ok(types.intern(PNode::Tuple(wide_fields)), "intern wide env");
    let facts = Facts(ClosureFacts { types: types.view(), kind: blaze_build::FnTrait::Fn, sig, env });
    let mut ground = PortableTys::new_in(alloc);
    let ch = crate::must_ok(ground.intern(PNode::Char), "intern ch");
    let args = crate::must_ok(ground.intern_list(&[ch]), "intern args");
    let clone = ItemKey(1);
    let copy = ItemKey(2);
    let owner = ItemKey(3);

    // Same tuple, closure identity and Copy answer, different capture ABI.
    let closure = crate::must_ok(ground.intern(PNode::Closure { owner, ordinal: 0, args }), "intern closure");
    let tuple = PNode::Tuple(crate::must_ok(ground.intern_list(&[closure]), "intern closure fields"));
    let tuple_ty = crate::must_ok(ground.intern(tuple), "intern tuple");
    let shim = crate::must_some(CloneShim::of(clone, tuple_ty, tuple), "tuple clone shim");
    let [small, large] = [byte_env, wide_env].map(|env| {
        let changed = Facts(ClosureFacts { env, ..facts.0 });
        crate::must_ok(shim.plan(Some(copy), &changed, &mut ground, alloc, |_, _, _| Ok(true)), "plan changed captures")
    });
    assert!(small.bytes && large.bytes);
    assert_ne!(small.key_args, large.key_args);

    for node in [
        PNode::Tuple(args), PNode::Record(RecordSchema(1), args), PNode::Union(args),
        PNode::Adt(owner, args), PNode::Closure { owner, ordinal: 0, args },
        PNode::FnDef(owner, args), PNode::FnPtr(args, FnPtrHeader::RUST),
    ] {
        let me = crate::must_ok(ground.intern(node), "intern receiver");
        let called = Instance { item: clone, args: crate::must_ok(ground.intern_list(&[me]), "receiver arguments") };
        let recognized = crate::must_ok(recognize(Some(clone), called, &ground, true), "recognize with ADTs");
        let shim = crate::must_some(recognized, "clone shim");
        let without_adts = crate::must_ok(recognize(Some(clone), called, &ground, false), "recognize without ADTs");
        assert_eq!(without_adts.is_none(), matches!(node, PNode::Adt(..)));
        let always = matches!(node, PNode::FnDef(..) | PNode::FnPtr(..));
        let no_copy = crate::must_ok(shim.plan(None, &facts, &mut ground, alloc, |_, _, _| unreachable!()), "plan without Copy");
        assert_eq!(no_copy.bytes, always);
        let yes = crate::must_ok(shim.plan(Some(copy), &facts, &mut ground, alloc, |_, _, _| Ok(true)), "plan with Copy");
        let mut count = 0;
        let no = crate::must_ok(shim.plan(Some(copy), &facts, &mut ground, alloc, |trait_, ty, table| {
            assert_eq!(trait_, copy);
            count += 1;
            if matches!(node, PNode::Closure { .. }) {
                assert_eq!(crate::must_ok(table.view().node(ty), "capture type"), if count == 1 { PNode::Bool } else { PNode::Char });
                return Ok(ty != ch);
            }
            assert_eq!(ty, me);
            Ok(false)
        }), "plan non-Copy receiver");
        assert_eq!(count, if always { 0 } else if matches!(node, PNode::Closure { .. }) { 2 } else { 1 });
        assert!(yes.bytes);
        assert_eq!(no.bytes, always);
        assert_eq!(yes.key_args == no.key_args, always);
        if matches!(node, PNode::Closure { .. }) {
            let uncaptured = Facts(ClosureFacts { env: empty, ..facts.0 });
            let other = crate::must_ok(shim.plan(Some(copy), &uncaptured, &mut ground, alloc, |_, _, _| unreachable!()), "plan empty closure");
            assert!(other.bytes);
            assert_ne!(other.key_args, yes.key_args);
        }
        if !always {
            let error = shim.plan(Some(copy), &facts, &mut ground, alloc, |_, _, _| Err(ResolveError::NotGround { item: clone }));
            assert!(matches!(error, Err(NoteError::Resolve(ResolveError::NotGround { item })) if item == clone));
        }
    }
}

#[cfg(test)]
#[test]
fn builtin_clone_copy_rule_for_every_portable_node() {
    use blaze_typeck::{ExprId, FloatTy, FnPtrHeader, IntTy, Mutbl, Name, RecordSchema, UintTy};

    let owner = ItemKey(5);
    let args = List { start: 3, len: 2 };
    let ty = PTy(1);
    for node in [PNode::FnDef(owner, args), PNode::FnPtr(args, FnPtrHeader::RUST)] {
        assert_eq!(CopyRule::of(node), Some(CopyRule::Always), "{node:?}");
    }
    for node in [
        PNode::Tuple(args),
        PNode::Record(RecordSchema(7), args),
        PNode::Union(args),
        PNode::Adt(owner, args),
    ] {
        assert_eq!(CopyRule::of(node), Some(CopyRule::Solver), "{node:?}");
    }
    assert_eq!(
        CopyRule::of(PNode::Closure { owner, ordinal: 9, args }),
        Some(CopyRule::Captures { owner, ordinal: 9, args }),
    );

    // Even a Copy scalar uses normal impl selection, outside the language shim.
    for node in [
        PNode::Bool,
        PNode::Char,
        PNode::Int(IntTy::I8),
        PNode::Uint(UintTy::U8),
        PNode::Float(FloatTy::F32),
        PNode::Str,
        PNode::Never,
        PNode::Ref(Mutbl::Not, ty),
        PNode::OutRef(ty),
        PNode::Ptr(Mutbl::Not, ty),
        PNode::Array(ty, PTy(2)),
        PNode::Slice(ty),
        PNode::Pat(ty, args),
        PNode::Future(ExprId(0), ty, ty),
        PNode::Coroutine { owner, ordinal: 9, args },
        PNode::Param(0),
        PNode::Alias { trait_: owner, name: Name(0), args },
        PNode::Opaque(owner, args),
        PNode::Infer,
        PNode::Error,
        PNode::ConstValue { ty, bits: 1 },
        PNode::ConstParam(0),
        PNode::Dynamic(args),
        PNode::ExTrait(owner, args),
        PNode::ExProj { trait_: owner, name: Name(0), args, term: ty },
        PNode::ExAuto(owner),
        PNode::Foreign(owner),
    ] {
        assert_eq!(CopyRule::of(node), None, "{node:?}");
    }
}
