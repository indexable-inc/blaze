//! `dyn` in type position: the facts of a trait's written members that dyn compatibility (the
//! Reference, "Dyn compatibility") is decided from, read when its head is made and handed to
//! the checker as `TraitDef.members`; the checker decides and reports E0038
//! (`blaze_typeck::dyn_compat`, the rule's one home). The type itself is built in
//! [`super::types::Builder`] through `PortableTys::dynamic`.

use std::format;
use std::vec::Vec;

use blaze_id::ItemKey as LibKey;
use blaze_zir::body::ZirBodyView;
use blaze_zir::body::form as lf;
use blaze_own::Alloc;
use blaze_surface::Range;
use blaze_typeck::dyn_compat::{FnFacts, MemberShape, Receiver, Unread};
use blaze_typeck::{ItemKey, List, Name, PClause, PNode, PTy, PathIdx, PortableTys};

use super::preds::{lifetimes_only, segment_args};
use super::types::{Bounded, Builder, Env, Heads, SHADOW_BASE, Why, children, children_of, intern, intern_list, path_texts, path_texts_of, subst, subst_clause};
use super::source::NamesSource;
use crate::resolve::{Ns, Paths};

/// One written member's dyn-compatibility facts (`v` its lowered text), `module` where its
/// names resolve, `owner` the member's library key, `sized` the `#[lang = "sized"]` trait, `pointers` the library's `Box`, `Rc`,
/// `Arc` and `Pin` a typed receiver (`self: Pin<&mut Self>`) is read against
/// ([`super::receiver::classify`]). The checker decides from them
/// (`blaze_typeck::dyn_compat`, the rule's one home), through `TraitDef.members`.
pub fn member<'n, S: NamesSource<'n>>(
    resolver: &Paths<S>,
    module: LibKey,
    owner: LibKey,
    sized: Option<LibKey>,
    pointers: &super::receiver::Pointers,
    marks: Option<blaze_scope::crate_roots::TextMarks<'_>>,
    alloc: Alloc<'_>,
    detail: Member,
    v: &ZirBodyView<'_>,
) -> Result<MemberShape, Why> {
    use blaze_zir::body::head;
    match detail {
        Member::Const => return Ok(MemberShape::Const),
        Member::Type => return Ok(MemberShape::Type { generic: !v.rows(v.list(head::GENERICS))?.is_empty() }),
        Member::Fn => {}
    }
    let mut receiver = Receiver::Absent;
    // A typed receiver whose type is not read (an alias, a projection, a path that does not
    // resolve): a named gap, unless `where Self: Sized` makes the method non-dispatchable.
    let mut unread = None;
    let mut written = Vec::new_in(alloc);
    for (k, &n) in v.rows(v.list(head::PARAMS))?.iter().enumerate() {
        let p = lf::Param::decode(n)?;
        match (k, p.self_kind) {
            (0, lf::SelfKind::Value) => receiver = Receiver::Value,
            (0, lf::SelfKind::Ref(blaze_typeck::Mutbl::Mut)) => receiver = Receiver::RefMut,
            (0, lf::SelfKind::Ref(_)) => receiver = Receiver::Ref,
            (0, lf::SelfKind::Typed) => match p.ty {
                Some(t) => match super::receiver::classify(resolver, module, pointers, v, t)? {
                    Ok(r) => receiver = r,
                    Err(u) => unread = Some(u),
                },
                None => unread = Some(Unread::TypedReceiver),
            },
            (0, lf::SelfKind::No) | (1.., lf::SelfKind::No | lf::SelfKind::Value | lf::SelfKind::Ref(_) | lf::SelfKind::Typed) => {
                written.extend(p.ty.map(|t| (t, false)));
            }
        }
    }
    let mut f = FnFacts {
        receiver,
        own_non_lifetime_params: 0,
        where_self_sized: false,
        is_async: *v.head.get(head::FLAGS).ok_or(lf::BadRow { column: "head flags", tag: 0 })?
            & blaze_zir::body::machine::sig::ASYNC != 0,
        opaque_return: false,
        self_outside_receiver: false,
    };
    for &n in v.rows(v.list(head::GENERICS))? {
        if !matches!(lf::GenericParam::decode(n)?, lf::GenericParam::Lifetime { .. }) {
            f.own_non_lifetime_params += 1;
        }
    }
    // "Explicitly non-dispatchable functions require: Have a `where Self: Sized` bound": then
    // nothing else of the signature is read.
    'clauses: for &n in v.rows(v.list(head::WHERE))? {
        let lf::WherePred::Type { ty, bounds, .. } = lf::WherePred::decode(n)? else { continue };
        if !is_self(v, ty)? {
            continue;
        }
        for &b in v.rows(bounds)? {
            let lf::Bound::Trait { ty: bt, mods, .. } = lf::Bound::decode(b)? else { continue };
            let lf::TypeRef::Path(p) = v.ty(bt)? else { continue };
            let (abs, texts, _, r) = path_texts(v, p)?;
            // Where the bound's first token's mark says (item_site.rs, drive.md "A token keeps
            // its mark"): a macro writes `where Self: $crate::__macro_helpers::Sized` in another
            // crate (objc2's `extern_protocol!`), spelled `crate` in the member's text, so read
            // at `module` alone it names the protocol's crate, not objc2.
            let found = super::item_site::resolve_written(resolver, marks, module, v, p, abs, &texts, Ns::Type, r)?;
            if !mods.maybe && Some(found.key) == sized && found.consumed as usize == texts.len() {
                f.where_self_sized = true;
                break 'clauses;
            }
        }
    }
    if f.where_self_sized {
        return Ok(MemberShape::Fn(f));
    }
    if let Some(u) = unread {
        return Ok(MemberShape::Unread(u));
    }
    if let Some(t) = v.head_opt(head::TY) {
        written.push((lf::TypeId(t), true));
    }
    // "Does not use `Self` except in the type of the receiver": `Self::X` is a projection, not
    // `Self` (rustc's `contains_illegal_self_type_reference` passes it). An `impl Trait` is an
    // opaque type in the return and a type parameter in an argument; its bounds are not walked
    // (either already breaks the rule).
    let mut kids = Vec::new_in(alloc);
    while let Some((t, in_return)) = written.pop() {
        if is_self(v, t)? {
            f.self_outside_receiver = true;
            continue;
        }
        if let lf::TypeRef::Impl(_) = v.ty(t)? {
            match in_return {
                true => f.opaque_return = true,
                false => f.own_non_lifetime_params += 1,
            }
            continue;
        }
        // A type macro in a trait method's signature (e.g. alloy's `-> impl_future!(<Output = T>)`
        // expanding to `impl Send + Future<Output = T>`): expand it once to inspect its real
        // `impl Trait` / `Self` occurrences for both dyn compatibility and RPITIT detection
        // (`rpitit::may_have_rows`). Without expanding, `children` sees zero children and leaves
        // `opaque_return = false`, hiding the trait fn's RPITIT from `rpitit::trait_rows`.
        if let lf::TypeRef::Macro(_) = v.ty(t)? {
            let r = v.site(v.type_range(t)?)?;
            let text = v.text_at(v.type_range(t)?)?;
            let Ok(x) = super::type_expand::expand_type_text(resolver.names, module, owner, text, marks, r, alloc) else {
                return Ok(MemberShape::Unread(Unread::SignatureType));
            };
            let xv = x.view();
            let mut inner = Vec::new_in(alloc);
            inner.push(x.root);
            while let Some(xt) = inner.pop() {
                if is_self(&xv, xt)? {
                    f.self_outside_receiver = true;
                    continue;
                }
                if let lf::TypeRef::Impl(_) = xv.ty(xt)? {
                    match in_return {
                        true => f.opaque_return = true,
                        false => f.own_non_lifetime_params += 1,
                    }
                    continue;
                }
                if matches!(xv.ty(xt)?, lf::TypeRef::Macro(_)) {
                    return Ok(MemberShape::Unread(Unread::SignatureType));
                }
                kids.clear();
                if children(&xv, xt, &mut kids).is_err() {
                    return Ok(MemberShape::Unread(Unread::SignatureType));
                }
                inner.extend(kids.iter().copied());
            }
            continue;
        }
        kids.clear();
        if children(v, t, &mut kids).is_err() {
            return Ok(MemberShape::Unread(Unread::SignatureType));
        }
        written.extend(kids.iter().map(|&k| (k, in_return)));
    }
    Ok(MemberShape::Fn(f))
}

/// The kinds of trait members the verdict reads.
#[derive(Clone, Copy, Debug)]
pub enum Member {
    Fn,
    Type,
    Const,
}

/// One `dyn` bound: its trait path and last segment (`None` for a lifetime, which the checker
/// erases: typeck.md "Trait objects" (f)).
pub(super) fn dyn_bound(v: &ZirBodyView<'_>, b: lf::Bound, r: Range) -> Result<Option<(PathIdx, lf::Segment)>, Why> {
    let (ty, binder, mods) = match b {
        lf::Bound::Trait { ty, binder, mods } => (ty, binder, mods),
        lf::Bound::Lifetime(_) => return Ok(None),
        lf::Bound::Use(_) => return Err(Why::Unsupported("`use<..>` in a trait object type", r)),
    };
    lifetimes_only(v, binder, r)?;
    if mods.maybe || mods.negative || mods.asyncness || mods.konst || mods.maybe_const {
        return Err(Why::Unsupported("a modified bound (`?Tr`, `!Tr`, `const Tr`, `async Tr`) in a trait object type", r));
    }
    let lf::TypeRef::Path(p) = v.ty(ty)? else { return Err(Why::Program("a trait object bound that is no path".into(), r)) };
    let segs = v.segments(v.path(p)?)?;
    let mut last = None;
    for (i, &n) in segs.iter().enumerate() {
        let s = lf::Segment::decode(n)?;
        if i + 1 < segs.len() && (s.has_args || s.parenthesized) {
            return Err(Why::Unsupported("generic arguments before a trait object's last segment", r));
        }
        last = Some(s);
    }
    Ok(last.map(|s| (p, s)))
}

/// The written types of a `dyn` bound's last segment, in the order [`Builder::dyn_ty`] reads
/// them: `Fn(A, B) -> C` its inputs then `C`; else each type argument and each `Name = T`'s `T`.
pub(super) fn dyn_arg_types_into(v: &ZirBodyView<'_>, s: &lf::Segment, r: Range, out: &mut impl FnMut(lf::TypeId)) -> Result<(), Why> {
    if s.return_notation {
        return Err(Why::Unsupported("return type notation (`Tr(..)`)", r));
    }
    for &n in v.rows(s.args)? {
        match lf::GenericArg::decode(n)? {
            lf::GenericArg::Type(t) => out(t),
            lf::GenericArg::Lifetime(_) if !s.parenthesized => {}
            lf::GenericArg::AssocType { args, ty, .. } if !s.parenthesized && args.len == 0 => out(ty),
            lf::GenericArg::Lifetime(_) | lf::GenericArg::Const(_) | lf::GenericArg::AssocType { .. }
            | lf::GenericArg::AssocConst { .. } | lf::GenericArg::AssocBound { .. } => {
                return Err(Why::Unsupported("this generic argument in a trait object type", r));
            }
        }
    }
    if s.parenthesized {
        if let Some(ret) = s.ty {
            out(ret);
        }
    }
    Ok(())
}

/// `needle` occurs in one of `l` (by a work list).
fn mentions(tys: &PortableTys<'_>, l: &[PTy], needle: PTy, r: Range) -> Result<bool, Why> {
    let mut todo = Vec::new_in(tys.alloc());
    todo.extend_from_slice(l);
    while let Some(t) = todo.pop() {
        if t == needle {
            return Ok(true);
        }
        children_of(tys.view(), t, &mut todo).ok_or_else(|| Why::Program("a type refers past the type table".into(), r))?;
    }
    Ok(false)
}

impl<'b, 'n, H: Heads, S: NamesSource<'n>> Builder<'b, H, S> {
    /// `dyn A<X, N = T> + Auto + 'a` (the type node of typeck.md "Trait objects" (a)): the
    /// principal's `ExTrait(A, args after Self)`, an `ExProj` per binding (its owner found
    /// through the supertraits), an `ExAuto` per auto trait (an auto trait by its own head), the
    /// lifetime dropped; `Fn(A, B) -> C` is `Fn<(A, B)>` with `Output = C` (`()` when no `->`).
    pub(super) fn dyn_ty(&self, tys: &mut PortableTys<'_>, env: &Env<'_>, v: &ZirBodyView<'_>, bounds: lf::List, kids: &[PTy], r: Range) -> Result<PTy, Why> {
        self.dyn_ty_inner(tys, env, v, bounds, kids, None, r)
    }

    /// Like [`Self::dyn_ty`], for `dyn_regions`'s shadow pass where `kids` holds
    /// `Param(SHADOW_BASE + k)` placeholders for `real_kids[k]`: supertrait projections whose
    /// un-shadowed `(owner, name, args, term)` already appear in an explicit binding are deduped
    /// identically to the real pass so `shadow` and `made` stay aligned.
    #[expect(clippy::too_many_arguments, reason = "trait object shadow pass with real_kids for exact supertrait projection dedup")]
    pub(super) fn dyn_ty_shadow(
        &self,
        tys: &mut PortableTys<'_>,
        env: &Env<'_>,
        v: &ZirBodyView<'_>,
        bounds: lf::List,
        kids: &[PTy],
        real_kids: &[PTy],
        r: Range,
    ) -> Result<PTy, Why> {
        self.dyn_ty_inner(tys, env, v, bounds, kids, Some(real_kids), r)
    }

    #[expect(clippy::too_many_arguments, reason = "trait object bounds, lowered kids, optional shadow-to-real map, and span")]
    fn dyn_ty_inner(
        &self,
        tys: &mut PortableTys<'_>,
        env: &Env<'_>,
        v: &ZirBodyView<'_>,
        bounds: lf::List,
        kids: &[PTy],
        real_kids: Option<&[PTy]>,
        r: Range,
    ) -> Result<PTy, Why> {
        // `Self` of the trait object while its arguments are made: no parameter has this index,
        // so a default naming `Self` is seen (E0393) instead of read as some type.
        let erased = intern(tys, PNode::Param(u32::MAX))?;
        let mut at = 0usize;
        let mut take = || {
            at += 1;
            kids.get(at - 1).copied().ok_or_else(|| Why::Program("a trait object's argument types are not all made".into(), r))
        };
        let mut preds: blaze_own::Vec<PTy, Alloc<'_>> = blaze_own::Vec::new_in(tys.alloc());
        let mut principal: Option<(LibKey, List)> = None;
        for &b in v.rows(bounds)? {
            let Some((p, seg)) = dyn_bound(v, lf::Bound::decode(b)?, r)? else { continue };
            // Its argument types are made already (`kids`, in `dyn_arg_types`'s order).
            let (given, binds, nested) = segment_args(tys, v, &seg, r, &mut |_, _| take())?;
            // `dyn Tr<Assoc: Bound>`: the existential's predicates have no form for a bound on
            // its projection yet.
            if !nested.is_empty() {
                return Err(Why::Unsupported("an associated type bound in a trait object (`dyn Tr<Assoc: Bound>`)", r));
            }
            let (abs, texts, _, pr) = path_texts_of(v, p, true)?;
            let target = self.bound_target(env, v, p, abs, &texts, pr)?;
            let shown = v.text_at(v.path_range(p)?)?;
            self.add_dyn_bound(tys, target, &given, &binds, erased, pr, shown, r, &mut principal, &mut preds)?;
        }
        if at != kids.len() {
            return Err(Why::Program("a trait object's argument types are not all read".into(), r));
        }
        self.finish_dyn(tys, principal, &mut preds, erased, real_kids, r)
    }

    /// A Rust 2015/2018 bare trait object written as a single path without `dyn` (`&Error`,
    /// `Box<Iterator<Item = u8>>`, `&Fn(u8) -> u8`): lowered through the same bound and
    /// supertrait-projection machinery as [`Self::dyn_ty`].
    #[expect(clippy::too_many_arguments, reason = "one bare trait object path, its segments, target, and lowered arguments")]
    pub(super) fn bare_dyn_ty(
        &self,
        tys: &mut PortableTys<'_>,
        v: &ZirBodyView<'_>,
        p: PathIdx,
        segs: &[lf::Segment],
        found_key: LibKey,
        is_alias: bool,
        args: &[PTy],
        r: Range,
    ) -> Result<PTy, Why> {
        self.bare_dyn_ty_with_extra(tys, v, p, segs, found_key, is_alias, args, &[], r)
    }

    /// Like [`Self::bare_dyn_ty`], appending `extra_given` (shadow params for omitted defaulted
    /// trait type arguments) after the written positional arguments so `bare_dyn_regions` can
    /// place defaulted arguments' region slots in one pass.
    #[expect(clippy::too_many_arguments, reason = "one bare trait object path, its segments, target, written args, and extra default args")]
    pub(super) fn bare_dyn_ty_with_extra(
        &self,
        tys: &mut PortableTys<'_>,
        v: &ZirBodyView<'_>,
        p: PathIdx,
        segs: &[lf::Segment],
        found_key: LibKey,
        is_alias: bool,
        args: &[PTy],
        extra_given: &[PTy],
        r: Range,
    ) -> Result<PTy, Why> {
        self.bare_dyn_ty_inner(tys, v, p, segs, found_key, is_alias, args, extra_given, None, r)
    }

    #[expect(clippy::too_many_arguments, reason = "bare trait object shadow pass with real_kids for exact supertrait projection dedup")]
    pub(super) fn bare_dyn_ty_with_extra_shadow(
        &self,
        tys: &mut PortableTys<'_>,
        v: &ZirBodyView<'_>,
        p: PathIdx,
        segs: &[lf::Segment],
        found_key: LibKey,
        is_alias: bool,
        args: &[PTy],
        extra_given: &[PTy],
        real_kids: &[PTy],
        r: Range,
    ) -> Result<PTy, Why> {
        self.bare_dyn_ty_inner(tys, v, p, segs, found_key, is_alias, args, extra_given, Some(real_kids), r)
    }

    #[expect(clippy::too_many_arguments, reason = "one bare trait object path, its segments, target, written args, extra default args, and optional shadow map")]
    fn bare_dyn_ty_inner(
        &self,
        tys: &mut PortableTys<'_>,
        v: &ZirBodyView<'_>,
        p: PathIdx,
        segs: &[lf::Segment],
        found_key: LibKey,
        is_alias: bool,
        args: &[PTy],
        extra_given: &[PTy],
        real_kids: Option<&[PTy]>,
        r: Range,
    ) -> Result<PTy, Why> {
        let Some((last, before)) = segs.split_last() else {
            return Err(Why::Program("a bare trait object path with no segments".into(), r));
        };
        if before.iter().any(|s| s.has_args || s.parenthesized) {
            return Err(Why::Unsupported("generic arguments before a trait object's last segment", r));
        }
        if last.return_notation {
            return Err(Why::Unsupported("return type notation (`Tr(..)`)", r));
        }
        let alloc = tys.alloc();
        let mut given: blaze_own::Vec<PTy, Alloc<'_>> = blaze_own::Vec::new_in(alloc);
        let mut binds: blaze_own::Vec<(Name, PTy), Alloc<'_>> = blaze_own::Vec::new_in(alloc);
        let mut at = 0usize;
        if last.parenthesized {
            let mut inputs: blaze_own::Vec<PTy, Alloc<'_>> = blaze_own::Vec::new_in(alloc);
            for &row in v.rows(last.args)? {
                match lf::GenericArg::decode(row)? {
                    lf::GenericArg::Type(_) => {
                        let ty = args.get(at).copied().ok_or_else(|| Why::Program("a trait object's argument types are not all made".into(), r))?;
                        inputs.push(ty);
                        at += 1;
                    }
                    lf::GenericArg::Lifetime(_) | lf::GenericArg::Const(_) | lf::GenericArg::AssocType { .. }
                    | lf::GenericArg::AssocConst { .. } | lf::GenericArg::AssocBound { .. } => {
                        return Err(Why::Program("a parenthesized argument that is no type".into(), r));
                    }
                }
            }
            let l = intern_list(tys, &inputs)?;
            given.push(intern(tys, PNode::Tuple(l))?);
            let output = match last.ty {
                Some(_) => {
                    let ty = args.get(at).copied().ok_or_else(|| Why::Program("a trait object's return type is not made".into(), r))?;
                    at += 1;
                    ty
                }
                None => intern(tys, PNode::Tuple(List::EMPTY))?,
            };
            binds.push((Name::of("Output"), output));
        } else if last.has_args {
            for &row in v.rows(last.args)? {
                match lf::GenericArg::decode(row)? {
                    lf::GenericArg::Type(_) | lf::GenericArg::Const(_) => {
                        let ty = args.get(at).copied().ok_or_else(|| Why::Program("a trait object's argument types are not all made".into(), r))?;
                        given.push(ty);
                        at += 1;
                    }
                    lf::GenericArg::AssocType { name, args: a_args, .. } if a_args.len == 0 => {
                        let ty = args.get(at).copied().ok_or_else(|| Why::Program("a trait object's associated type binding is not made".into(), r))?;
                        binds.push((Name(v.name(name)?), ty));
                        at += 1;
                    }
                    lf::GenericArg::Lifetime(_) => {}
                    lf::GenericArg::AssocBound { .. } => {
                        return Err(Why::Unsupported("an associated type bound in a trait object (`dyn Tr<Assoc: Bound>`)", r));
                    }
                    lf::GenericArg::AssocType { .. } | lf::GenericArg::AssocConst { .. } => {
                        return Err(Why::Unsupported("this generic argument in a trait object type", r));
                    }
                }
            }
        }
        if at != args.len() {
            return Err(Why::Program("a trait object's argument types are not all read".into(), r));
        }
        given.extend_from_slice(extra_given);
        let erased = intern(tys, PNode::Param(u32::MAX))?;
        let target = if is_alias { Bounded::Alias(found_key) } else { Bounded::Trait(found_key) };
        let shown = v.text_at(v.path_range(p)?)?;
        let mut principal: Option<(LibKey, List)> = None;
        let mut preds: blaze_own::Vec<PTy, Alloc<'_>> = blaze_own::Vec::new_in(alloc);
        self.add_dyn_bound(tys, target, &given, &binds, erased, r, shown, r, &mut principal, &mut preds)?;
        self.finish_dyn(tys, principal, &mut preds, erased, real_kids, r)
    }

    /// Processes one resolved bound (`Bounded::Trait` or `Bounded::Alias`) of a trait object
    /// (`dyn` or Rust 2015/2018 bare trait object), updating `principal` and appending its
    /// existential predicates to `preds`.
    #[expect(clippy::too_many_arguments, reason = "one trait object bound: target, arguments, bindings, erased Self, sites, and outputs")]
    fn add_dyn_bound<A: core::alloc::Allocator>(
        &self,
        tys: &mut PortableTys<'_>,
        target: Bounded,
        given: &[PTy],
        binds: &[(Name, PTy)],
        erased: PTy,
        pr: Range,
        shown: &str,
        r: Range,
        principal: &mut Option<(LibKey, List)>,
        preds: &mut blaze_own::Vec<PTy, A>,
    ) -> Result<(), Why> {
        let alloc = tys.alloc();
        // The traits this bound names (`Self` erased) and its `Name = T` projections (the
        // owner's checker key, its arguments `Self` first): one trait and its bindings, or
        // what a trait alias stands for (the unstable book, `trait_alias`: `dyn Alias` is
        // the object of its right-hand side, each trait's dyn-compatibility its own).
        let mut traits: blaze_own::Vec<(LibKey, List), Alloc<'_>> = blaze_own::Vec::new_in(alloc);
        let mut projs: blaze_own::Vec<(ItemKey, Name, List, PTy), Alloc<'_>> = blaze_own::Vec::new_in(alloc);
        match target {
            Bounded::Trait(key) => {
                let (key, args) = self.trait_args(tys, key, pr, erased, given)?;
                if !binds.is_empty() && self.heads.trait_auto(key).ok_or(Why::Need(key))? {
                    return Err(Why::Program("an auto trait in a trait object takes no arguments".into(), pr));
                }
                for &(name, term) in binds {
                    let (owner, oargs) = self.assoc_owner(tys, key, args, name, pr, shown)?.ok_or_else(|| Why::AssocNotFound(shown.into(), pr))?;
                    projs.push((self.heads.checker(owner), name, oargs, term));
                }
                traits.push((key, args));
            }
            Bounded::Alias(alias) => {
                let filled = self.alias_args_with_defaults(tys, alias, given, erased, pr)?;
                let mut clauses: blaze_own::Vec<PClause, Alloc<'_>> = blaze_own::Vec::new_in(alloc);
                self.alias_clauses(tys, alias, pr, erased, &filled, &mut clauses)?;
                let head = self.heads.trait_alias(alias).ok_or(Why::Need(alias))?;
                let mut sargs: blaze_own::Vec<PTy, Alloc<'_>> = blaze_own::Vec::with_capacity_in(filled.len() + 1, alloc);
                sargs.push(erased);
                sargs.extend_from_slice(&filled);
                for &(k, l) in &head.traits {
                    let PClause::Trait { args, .. } = subst_clause(tys, PClause::Trait { trait_: self.heads.checker(k), args: l }, &sargs)? else { continue };
                    traits.push((k, args));
                }
                for c in clauses {
                    let (args, proj) = match c {
                        PClause::Trait { args, .. } => (args, None),
                        PClause::Projection { trait_, args, name, term } => (args, Some((trait_, name, term))),
                        // `trait Alias<'a> = Tr + 'a`: `Self: 'a` is an object-lifetime bound
                        // erased from `PNode::Dynamic` and laid by the region walk.
                        PClause::TypeOutlives { ty, .. } if ty == erased => continue,
                        PClause::Const { .. } => return Err(Why::Unsupported("a trait alias with `where const` in a trait object", pr)),
                        PClause::TypeOutlives { .. } => return Err(Why::Unsupported("a trait alias with a type outlives bound (`T: 'a`) in a trait object", pr)),
                        PClause::RegionOutlives { .. } => return Err(Why::Unsupported("a trait alias with a lifetime outlives bound (`'a: 'b`) in a trait object", pr)),
                        PClause::ForFields { .. } => return Err(Why::Unsupported("a trait alias with `for<F in fields(..)>` in a trait object", pr)),
                        PClause::RowLacks { .. } => return Err(Why::Unsupported("a trait alias with `Lacks` in a trait object", pr)),
                    };
                    let first = tys.view().list(args).map_err(|_| Why::Program("a list outside the table".into(), pr))?.first().copied();
                    if first != Some(erased) {
                        return Err(Why::Unsupported("a trait alias in a trait object whose clauses bound a type other than `Self`", pr));
                    }
                    if let Some((owner, name, term)) = proj {
                        projs.push((owner, name, args, term));
                    }
                }
                if !binds.is_empty() {
                    let mut alias_principal: Option<(LibKey, List)> = None;
                    for &(k, args) in &traits {
                        if self.heads.trait_auto(k).ok_or(Why::Need(k))? {
                            continue;
                        }
                        if let Some((prev, _)) = alias_principal {
                            return Err(Why::TwoPrincipals(prev, k, r));
                        }
                        alias_principal = Some((k, args));
                    }
                    let Some((p_key, p_args)) = alias_principal else {
                        return Err(Why::AssocNotFound(shown.into(), pr));
                    };
                    for &(name, term) in binds {
                        let (owner, oargs) = self.assoc_owner(tys, p_key, p_args, name, pr, shown)?.ok_or_else(|| Why::AssocNotFound(shown.into(), pr))?;
                        projs.push((self.heads.checker(owner), name, oargs, term));
                    }
                }
            }
        }
        for (key, args) in traits {
            if self.heads.trait_auto(key).ok_or(Why::Need(key))? {
                if tys.view().list(args).map_err(|_| Why::Program("a list outside the table".into(), pr))?.len() != 1 {
                    return Err(Why::Program("an auto trait in a trait object takes no arguments".into(), pr));
                }
                preds.push(intern(tys, PNode::ExAuto(self.heads.checker(key)))?);
                continue;
            }
            if let Some((prev, _)) = *principal {
                return Err(Why::TwoPrincipals(prev, key, r));
            }
            *principal = Some((key, args));
            let rest = after_self(tys, args, erased, pr)?;
            preds.push(intern(tys, PNode::ExTrait(self.heads.checker(key), rest))?);
        }
        for (owner, name, oargs, term) in projs {
            let rest = after_self(tys, oargs, erased, pr)?;
            preds.push(intern(tys, PNode::ExProj { trait_: owner, name, args: rest, term })?);
        }
        Ok(())
    }

    /// Materializes associated-type equalities implied by `principal`'s supertraits and interns
    /// the resulting `PNode::Dynamic` type.
    fn finish_dyn<A: core::alloc::Allocator>(
        &self,
        tys: &mut PortableTys<'_>,
        principal: Option<(LibKey, List)>,
        preds: &mut blaze_own::Vec<PTy, A>,
        erased: PTy,
        real_kids: Option<&[PTy]>,
        r: Range,
    ) -> Result<PTy, Why> {
        // Materialize associated-type equalities implied by the principal's supertraits
        // (`trait IterTrait<'a, T>: Iterator<Item = &'a T>`, `trait Transport: Service<..,
        // Response = ..>`): rustc's `lower_trait_object_ty` includes these in `ty::Dynamic`'s
        // existential projections, and blaze-solve (`step_object`, `push_object_bounds`,
        // `step_upcast`) relies on them being present on the object type.
        if let Some((p_key, p_args)) = principal {
            const MOST_SUPERS: usize = 256;
            let alloc = tys.alloc();
            let mut todo: blaze_own::Vec<(LibKey, List), _> = blaze_own::Vec::new_in(alloc);
            let mut seen: blaze_own::Vec<(LibKey, List), _> = blaze_own::Vec::new_in(alloc);
            todo.push((p_key, p_args));
            for _ in 0..MOST_SUPERS {
                let Some((t, a)) = todo.pop() else { break };
                if seen.scan_for(&(t, a)).is_some() {
                    continue;
                }
                seen.push((t, a));
                let given_slice = tys.view().list(a).map_err(|_| Why::Program("a list outside the table".into(), r))?;
                let mut given = blaze_own::Vec::with_capacity_in(given_slice.len(), alloc);
                given.extend_from_slice(given_slice);
                let sps_slice = self.heads.trait_super_projs(t).ok_or(Why::Need(t))?;
                let mut sps = blaze_own::Vec::with_capacity_in(sps_slice.len(), alloc);
                sps.extend_from_slice(sps_slice);
                for sp in sps {
                    let PClause::Projection { trait_: owner, name, args: oargs, term } =
                        subst_clause(tys, PClause::Projection { trait_: sp.trait_, name: sp.name, args: sp.args, term: sp.term }, &given)?
                    else {
                        continue;
                    };
                    let ol = tys.view().list(oargs).map_err(|_| Why::Program("a list outside the table".into(), r))?;
                    let mut rest_v = blaze_own::Vec::with_capacity_in(ol.len().saturating_sub(1), alloc);
                    rest_v.extend_from_slice(ol.get(1..).unwrap_or(&[]));
                    if mentions(tys, &rest_v, erased, r)? || mentions(tys, &[term], erased, r)? {
                        continue;
                    }
                    let rest = intern_list(tys, &rest_v)?;
                    let ex = intern(tys, PNode::ExProj { trait_: owner, name, args: rest, term })?;
                    let covered = preds.iter().any(|&x| {
                        x == ex
                            || real_kids.is_some_and(|rk| unshadow_pty_eq(tys.view(), x, ex, rk))
                    });
                    if !covered {
                        preds.push(ex);
                    }
                }
                let supers_slice = self.heads.trait_supers(t).ok_or(Why::Need(t))?;
                let mut supers = blaze_own::Vec::with_capacity_in(supers_slice.len(), alloc);
                supers.extend_from_slice(supers_slice);
                for (st, sargs) in supers {
                    let written_slice = tys.view().list(sargs).map_err(|_| Why::Program("a list outside the table".into(), r))?;
                    let mut written = blaze_own::Vec::with_capacity_in(written_slice.len(), alloc);
                    written.extend_from_slice(written_slice);
                    let mut out = blaze_own::Vec::with_capacity_in(written.len(), alloc);
                    for &w in &written {
                        out.push(subst(tys, w, &given)?);
                    }
                    todo.push((st, intern_list(tys, &out)?));
                }
            }
            if !todo.is_empty() {
                return Err(Why::Unsupported("a supertrait tree past 256 traits", r));
            }
        }
        tys.dynamic(preds).map_err(|e| Why::Program(format!("the trait object's rows: {e:?}").into_boxed_str(), r))
    }

}

/// A trait's arguments after `Self`, refused where one still names the erased `Self` (E0393, or
/// a supertrait's argument written with `Self`).
fn after_self(tys: &mut PortableTys<'_>, args: List, erased: PTy, r: Range) -> Result<List, Why> {
    let l = tys.view().list(args).map_err(|_| Why::Program("a list outside the table".into(), r))?;
    let mut rest = Vec::with_capacity_in(l.len(), tys.alloc());
    rest.extend_from_slice(l.get(1..).unwrap_or(&[]));
    if mentions(tys, &rest, erased, r)? {
        return Err(Why::Program("a trait object's trait argument names `Self` (a default of `Self` must be written out: E0393)".into(), r));
    }
    intern_list(tys, &rest)
}

/// `t` is the path `Self` alone.
pub(super) fn is_self(v: &ZirBodyView<'_>, t: lf::TypeId) -> Result<bool, Why> {
    let lf::TypeRef::Path(p) = v.ty(t)? else { return Ok(false) };
    let segs = v.segments(v.path(p)?)?;
    let [only] = segs else { return Ok(false) };
    Ok(lf::Segment::decode(*only)?.kind == lf::SegKind::SelfTy)
}

/// Structural equality of two `PTy`s in `tys` after replacing any `Param(SHADOW_BASE + k)`
/// placeholder with `real_kids[k]`, zero-allocation and bounded for `finish_dyn`'s shadow pass.
fn unshadow_pty_eq(tys: blaze_typeck::PTys<'_>, a: PTy, b: PTy, real_kids: &[PTy]) -> bool {
    const MAX_STACK: usize = 64;
    const MAX_STEPS: u32 = 256;
    let resolve = |t: PTy| -> PTy {
        if let Ok(PNode::Param(p)) = tys.node(t) {
            if let Some(off) = p.checked_sub(SHADOW_BASE) {
                if let Ok(k) = usize::try_from(off) {
                    if let Some(&real) = real_kids.get(k) {
                        return real;
                    }
                }
            }
        }
        t
    };
    let push_pair = |stack: &mut [(PTy, PTy); MAX_STACK], len: &mut usize, pa: PTy, pb: PTy| -> bool {
        let Some(slot) = stack.get_mut(*len) else {
            return false;
        };
        *slot = (pa, pb);
        *len += 1;
        true
    };
    let push_list = |stack: &mut [(PTy, PTy); MAX_STACK], len: &mut usize, la: List, lb: List| -> bool {
        let (Ok(xa), Ok(xb)) = (tys.list(la), tys.list(lb)) else {
            return false;
        };
        if xa.len() != xb.len() || *len + xa.len() > MAX_STACK {
            return false;
        }
        for (&ea, &eb) in xa.iter().zip(xb.iter()) {
            if !push_pair(stack, len, ea, eb) {
                return false;
            }
        }
        true
    };
    let mut stack = [(a, b); MAX_STACK];
    let mut len = 1usize;
    let mut steps = 0u32;
    while len > 0 {
        len -= 1;
        steps += 1;
        if steps > MAX_STEPS {
            return false;
        }
        let Some(&(ra, rb)) = stack.get(len) else {
            return false;
        };
        let (ca, cb) = (resolve(ra), resolve(rb));
        if ca == cb {
            continue;
        }
        let (Ok(na), Ok(nb)) = (tys.node(ca), tys.node(cb)) else {
            return false;
        };
        let ok = match na {
            PNode::Bool => matches!(nb, PNode::Bool),
            PNode::Char => matches!(nb, PNode::Char),
            PNode::Str => matches!(nb, PNode::Str),
            PNode::Never => matches!(nb, PNode::Never),
            PNode::Int(x) => matches!(nb, PNode::Int(y) if x == y),
            PNode::Uint(x) => matches!(nb, PNode::Uint(y) if x == y),
            PNode::Float(x) => matches!(nb, PNode::Float(y) if x == y),
            PNode::Param(x) => matches!(nb, PNode::Param(y) if x == y),
            PNode::ConstParam(x) => matches!(nb, PNode::ConstParam(y) if x == y),
            PNode::Foreign(x) => matches!(nb, PNode::Foreign(y) if x == y),
            PNode::ExAuto(x) => matches!(nb, PNode::ExAuto(y) if x == y),
            PNode::Ref(ma, ia) => matches!(nb, PNode::Ref(mb, ib) if ma == mb && push_pair(&mut stack, &mut len, ia, ib)),
            PNode::Ptr(ma, ia) => matches!(nb, PNode::Ptr(mb, ib) if ma == mb && push_pair(&mut stack, &mut len, ia, ib)),
            PNode::OutRef(ia) => matches!(nb, PNode::OutRef(ib) if push_pair(&mut stack, &mut len, ia, ib)),
            PNode::Slice(ia) => matches!(nb, PNode::Slice(ib) if push_pair(&mut stack, &mut len, ia, ib)),
            PNode::Array(ia, la) => matches!(
                nb,
                PNode::Array(ib, lb) if push_pair(&mut stack, &mut len, ia, ib) && push_pair(&mut stack, &mut len, la, lb)
            ),
            PNode::Pat(ia, ra) => matches!(
                nb,
                PNode::Pat(ib, rb) if push_pair(&mut stack, &mut len, ia, ib) && push_list(&mut stack, &mut len, ra, rb)
            ),
            PNode::Tuple(la) => matches!(nb, PNode::Tuple(lb) if push_list(&mut stack, &mut len, la, lb)),
            PNode::Union(la) => matches!(nb, PNode::Union(lb) if push_list(&mut stack, &mut len, la, lb)),
            PNode::Dynamic(la) => matches!(nb, PNode::Dynamic(lb) if push_list(&mut stack, &mut len, la, lb)),
            PNode::Record(sa, la) => matches!(nb, PNode::Record(sb, lb) if sa == sb && push_list(&mut stack, &mut len, la, lb)),
            PNode::Adt(ka, la) => matches!(nb, PNode::Adt(kb, lb) if ka == kb && push_list(&mut stack, &mut len, la, lb)),
            PNode::Opaque(ka, la) => matches!(nb, PNode::Opaque(kb, lb) if ka == kb && push_list(&mut stack, &mut len, la, lb)),
            PNode::FnDef(ka, la) => matches!(nb, PNode::FnDef(kb, lb) if ka == kb && push_list(&mut stack, &mut len, la, lb)),
            PNode::ExTrait(ka, la) => matches!(nb, PNode::ExTrait(kb, lb) if ka == kb && push_list(&mut stack, &mut len, la, lb)),
            PNode::FnPtr(la, ha) => matches!(nb, PNode::FnPtr(lb, hb) if ha == hb && push_list(&mut stack, &mut len, la, lb)),
            PNode::Alias { trait_: ta, name: na_n, args: la } => matches!(
                nb,
                PNode::Alias { trait_: tb, name: nb_n, args: lb } if ta == tb && na_n == nb_n && push_list(&mut stack, &mut len, la, lb)
            ),
            PNode::ExProj { trait_: ta, name: na_n, args: la, term: term_a } => matches!(
                nb,
                PNode::ExProj { trait_: tb, name: nb_n, args: lb, term: term_b }
                    if ta == tb
                        && na_n == nb_n
                        && push_pair(&mut stack, &mut len, term_a, term_b)
                        && push_list(&mut stack, &mut len, la, lb)
            ),
            PNode::Closure { owner: oa, ordinal: da, args: la } => matches!(
                nb,
                PNode::Closure { owner: ob, ordinal: db, args: lb } if oa == ob && da == db && push_list(&mut stack, &mut len, la, lb)
            ),
            PNode::Coroutine { owner: oa, ordinal: da, args: la } => matches!(
                nb,
                PNode::Coroutine { owner: ob, ordinal: db, args: lb } if oa == ob && da == db && push_list(&mut stack, &mut len, la, lb)
            ),
            PNode::Future(ea, out_a, int_a) => matches!(
                nb,
                PNode::Future(eb, out_b, int_b)
                    if ea == eb && push_pair(&mut stack, &mut len, out_a, out_b) && push_pair(&mut stack, &mut len, int_a, int_b)
            ),
            PNode::ConstValue { ty: ta, bits: ba } => matches!(
                nb,
                PNode::ConstValue { ty: tb, bits: bb } if ba == bb && push_pair(&mut stack, &mut len, ta, tb)
            ),
            PNode::Infer | PNode::Error => false,
        };
        if !ok {
            return false;
        }
    }
    true
}
