//! Comptime field unrolling (`inline for pat in iter { body }`) in `front2`.
//!
//! Unrolls `inline for` over structural records, tuples, and single-variant structs (both by
//! value and through `&T` / `&mut T`) into straight-line blocks so every iteration sees its
//! field's exact concrete type and compiles to zero-overhead native code.
//!
//! - Concrete functions: unrolled iteratively before final checking (`unroll_concrete_body`).
//! - Generic functions (`fn f<T>(bundle: T)`): monomorphized per concrete call argument tuple
//!   (`specialize_generic_inline_fors`), creating a specialized `FnHead` + unrolled `Body` +
//!   `Checked` and reaching every newly discovered callee.

use blaze_build::layout::{LayoutCx, LayoutFacts, Layouts, Missing, ReprAttrs, Tail, ValidRange};
use blaze_hash::cap::{Map, Set};
use blaze_ids::Hasher;
use blaze_scope::body_macros::Prepares;
use blaze_typeck::zir::{InlineForKind, InlineForSite};
use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, Rc};
use crate::guarded::OwnedVec;
use blaze_typeck::{
    self as tc, Checked, ItemKey, List, Mutbl, PNode, PTy, PTys, PortableTys,
};
use blaze_zir::body::Pat;

use crate::guarded::{Covariant, format_into};

use super::body::{Body, lower_body_with_text};
use super::check::{CheckFail, Records, check_body, check_rounds_probe, check_rounds_strict, resolve_instance_full};
use super::heads::{FnHead, Want};
use super::heads_regions::{Scope as RegionScope, Src};
use super::preds::Preds;
use super::reach::{Census, First, reach};
use super::source::NamesSource;
use super::spell::Spelling;
use super::types::{Heads as _, SelfTy};

/// Maximum nested `inline for` unrolling rounds per body.
pub const MAX_UNROLL_ROUNDS: usize = 8;

/// Maximum specialization worklist rounds across generic `inline for` functions.
pub const MAX_SPEC_ROUNDS: usize = 32;

/// Maximum nodes compared/walked in one type traversal (bounds iterative worklists).
pub(super) const MAX_TY_WALK: usize = 4096;

/// One tabled specialization of a generic `inline for` function on `Front2Program`.
pub struct SpecRow {
    pub orig: ItemKey,
    pub args: OwnedVec<'static, PTy>,
    pub row: usize,
}

/// One specialized generic `inline for` body before it is tabled on `Front2Program`.
pub struct SpecializedBody<'n> {
    pub orig: ItemKey,
    pub args: OwnedVec<'static, PTy>,
    pub spec_key: ItemKey,
    pub body: Body<'n>,
    pub checked: Checked<'static>,
}

/// Structural equality of two `PTy` argument slices stored in possibly distinct `PTys` tables.
pub fn args_equal(
    a_tys: PTys<'_>,
    a_args: &[PTy],
    b_tys: PTys<'_>,
    b_args: &[PTy],
    alloc: Alloc<'_>,
) -> bool {
    if a_args.len() != b_args.len() {
        return false;
    }
    with alloc = alloc {
        let mut stack = Covariant::new(Vec::with_capacity(a_args.len()), alloc);
        for (&a, &b) in a_args.iter().zip(b_args.iter()) {
            stack.push((a, b));
        }
        let mut steps = 0usize;
        while let Some((a, b)) = stack.pop() {
            steps += 1;
            if steps > MAX_TY_WALK {
                return false;
            }
            let (Ok(na), Ok(nb)) = (a_tys.node(a), b_tys.node(b)) else {
                return false;
            };
            let push_lists = |la: List, lb: List, st: &mut Vec<(PTy, PTy)>| -> bool {
                let (Ok(xs), Ok(ys)) = (a_tys.list(la), b_tys.list(lb)) else {
                    return false;
                };
                if xs.len() != ys.len() {
                    return false;
                }
                for (&x, &y) in xs.iter().zip(ys.iter()) {
                    with alloc = alloc {
                        st.push((x, y));
                    }
                }
                true
            };
            match (na, nb) {
                (PNode::Bool, PNode::Bool)
                | (PNode::Char, PNode::Char)
                | (PNode::Str, PNode::Str)
                | (PNode::Never, PNode::Never)
                | (PNode::Infer, PNode::Infer)
                | (PNode::Error, PNode::Error) => {}
                (PNode::Int(x), PNode::Int(y)) if x == y => {}
                (PNode::Uint(x), PNode::Uint(y)) if x == y => {}
                (PNode::Float(x), PNode::Float(y)) if x == y => {}
                (PNode::Param(x), PNode::Param(y)) if x == y => {}
                (PNode::ConstParam(x), PNode::ConstParam(y)) if x == y => {}
                (PNode::ExAuto(x), PNode::ExAuto(y)) if x == y => {}
                (PNode::Foreign(x), PNode::Foreign(y)) if x == y => {}
                (PNode::ConstValue { ty: ta, bits: ba }, PNode::ConstValue { ty: tb, bits: bb })
                    if ba == bb =>
                {
                    stack.push((ta, tb));
                }
                (PNode::Ref(ma, xa), PNode::Ref(mb, xb)) if ma == mb => stack.push((xa, xb)),
                (PNode::Ptr(ma, xa), PNode::Ptr(mb, xb)) if ma == mb => stack.push((xa, xb)),
                (PNode::Slice(xa), PNode::Slice(xb)) => stack.push((xa, xb)),
                (PNode::Array(ea, la), PNode::Array(eb, lb)) => {
                    stack.push((ea, eb));
                    stack.push((la, lb));
                }
                (PNode::Tuple(la), PNode::Tuple(lb)) | (PNode::Union(la), PNode::Union(lb)) => {
                    if !push_lists(la, lb, &mut stack) {
                        return false;
                    }
                }
                (PNode::Record(sa, la), PNode::Record(sb, lb)) if sa == sb => {
                    if !push_lists(la, lb, &mut stack) {
                        return false;
                    }
                }
                (PNode::Pat(ba, la), PNode::Pat(bb, lb)) => {
                    stack.push((ba, bb));
                    if !push_lists(la, lb, &mut stack) {
                        return false;
                    }
                }
                (PNode::Adt(ka, la), PNode::Adt(kb, lb))
                | (PNode::FnDef(ka, la), PNode::FnDef(kb, lb))
                | (PNode::Opaque(ka, la), PNode::Opaque(kb, lb))
                | (PNode::ExTrait(ka, la), PNode::ExTrait(kb, lb))
                    if ka == kb =>
                {
                    if !push_lists(la, lb, &mut stack) {
                        return false;
                    }
                }
                (PNode::FnPtr(la, ha), PNode::FnPtr(lb, hb)) if ha == hb => {
                    if !push_lists(la, lb, &mut stack) {
                        return false;
                    }
                }
                (
                    PNode::Closure { owner: oa, ordinal: ia, args: la },
                    PNode::Closure { owner: ob, ordinal: ib, args: lb },
                )
                | (
                    PNode::Coroutine { owner: oa, ordinal: ia, args: la },
                    PNode::Coroutine { owner: ob, ordinal: ib, args: lb },
                ) if oa == ob && ia == ib => {
                    if !push_lists(la, lb, &mut stack) {
                        return false;
                    }
                }
                (
                    PNode::Alias { trait_: ta, name: na, args: la },
                    PNode::Alias { trait_: tb, name: nb, args: lb },
                ) if ta == tb && na == nb => {
                    if !push_lists(la, lb, &mut stack) {
                        return false;
                    }
                }
                (PNode::Dynamic(la), PNode::Dynamic(lb)) => {
                    if !push_lists(la, lb, &mut stack) {
                        return false;
                    }
                }
                (
                    PNode::ExProj { trait_: ta, name: na, args: la, term: xa },
                    PNode::ExProj { trait_: tb, name: nb, args: lb, term: xb },
                ) if ta == tb && na == nb => {
                    stack.push((xa, xb));
                    if !push_lists(la, lb, &mut stack) {
                        return false;
                    }
                }
                (
                    PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_)
                    | PNode::Float(_) | PNode::Str | PNode::Never | PNode::Tuple(_)
                    | PNode::Record(..) | PNode::Union(_) | PNode::Ref(..) | PNode::OutRef(_)
                    | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(_) | PNode::Pat(..)
                    | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Param(_)
                    | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
                    | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                    | PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::Dynamic(_)
                    | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_)
                    | PNode::Foreign(_),
                    _,
                ) => return false,
            }
        }
        true
    }
}

/// Checks whether `root` in `tys` contains no generic parameters, inference holes, or errors.
pub fn is_ground_ty(tys: PTys<'_>, root: PTy, alloc: Alloc<'_>) -> bool {
    with alloc = alloc {
        let mut stack = Covariant::new(Vec::with_capacity(16), alloc);
        let mut kids = Covariant::new(Vec::new(), alloc);
        stack.push(root);
        let mut steps = 0usize;
        while let Some(at) = stack.pop() {
            steps += 1;
            if steps > MAX_TY_WALK {
                return false;
            }
            let Ok(node) = tys.node(at) else { return false };
            if matches!(
                node,
                PNode::Param(_) | PNode::ConstParam(_) | PNode::Infer | PNode::Error | PNode::Future(..)
            ) {
                return false;
            }
            kids.clear();
            if tys.children_of(node, &mut TypeChildren { out: &mut kids, alloc }).is_err() {
                return false;
            }
            for &c in kids.iter() {
                stack.push(c);
            }
        }
        true
    }
}

struct TypeChildren<'s, 'a> {
    out: &'s mut Vec<PTy>,
    alloc: Alloc<'a>,
}

impl Extend<PTy> for TypeChildren<'_, '_> {
    fn extend<I: IntoIterator<Item = PTy>>(&mut self, iter: I) {
        with alloc = self.alloc {
            self.out.extend_from_iter(iter);
        }
    }
}

/// Copies `root` from `from` into `into`, optionally substituting `Param(i)` / `ConstParam(i)`
/// with `subst[i]` (already in `into`), registering record schemas as met.
pub fn copy_ty_into(
    from: PTys<'_>,
    root: PTy,
    into: &mut PortableTys<'static>,
    subst: Option<&[PTy]>,
    alloc: Alloc<'_>,
) -> Option<PTy> {
    with alloc = alloc {
        let total = from.len();
        let mut need = Covariant::new(Vec::from_elem(false, total), alloc);
        let mut stack = Covariant::new(Vec::with_capacity(16), alloc);
        let mut kids = Covariant::new(Vec::new(), alloc);
        stack.push(root);
        let mut steps = 0usize;
        while let Some(at) = stack.pop() {
            steps += 1;
            if steps > MAX_TY_WALK {
                return None;
            }
            let idx = usize::try_from(at.0).ok()?;
            let slot = need.as_mut_slice().get_mut(idx)?;
            if *slot {
                continue;
            }
            *slot = true;
            let node = from.node(at).ok()?;
            kids.clear();
            from.children_of(node, &mut TypeChildren { out: &mut kids, alloc }).ok()?;
            for &c in kids.iter() {
                stack.push(c);
            }
        }
        let mut mapped = Covariant::new(Vec::from_elem(None, total), alloc);
        for i in 0..total {
            if !need.as_slice().get(i).copied().unwrap_or(false) {
                continue;
            }
            let idx = u32::try_from(i).ok()?;
            let node = from.node(PTy(idx)).ok()?;
            let m = |c: PTy, mp: &[Option<PTy>]| -> Option<PTy> {
                usize::try_from(c.0).ok().and_then(|at| mp.get(at).copied().flatten())
            };
            let mut l = |list: List, mp: &[Option<PTy>], out: &mut PortableTys<'static>| -> Option<List> {
                with alloc = alloc {
                    kids.clear();
                    for &c in from.list(list).ok()? {
                        kids.push(m(c, mp)?);
                    }
                    out.intern_list(&kids).ok()
                }
            };
            if let PNode::Param(pi) | PNode::ConstParam(pi) = node {
                if let Some(sub) = subst {
                    let p_idx = usize::try_from(pi).ok()?;
                    let &rep = sub.get(p_idx)?;
                    if let Some(slot) = mapped.as_mut_slice().get_mut(i) {
                        *slot = Some(rep);
                    }
                    continue;
                }
            }
            let copied = match node {
                PNode::Infer | PNode::Error | PNode::Future(..) => return None,
                p @ (PNode::Bool
                | PNode::Char
                | PNode::Int(_)
                | PNode::Uint(_)
                | PNode::Float(_)
                | PNode::Str
                | PNode::Never
                | PNode::Param(_)
                | PNode::ConstParam(_)
                | PNode::ExAuto(_)
                | PNode::Foreign(_)) => p,
                PNode::ConstValue { ty, bits } => PNode::ConstValue { ty: m(ty, &mapped)?, bits },
                PNode::Tuple(a) => PNode::Tuple(l(a, &mapped, into)?),
                PNode::Record(s, a) => {
                    if let Some(names) = from.record_names(s) {
                        into.register_record_schema(s, names).ok()?;
                    }
                    let tag = from.record_defaults_tag(PTy(idx));
                    if tag != 0 {
                        let nl = l(a, &mapped, into)?;
                        let id = into.intern_record_with_defaults(s, nl, tag).ok()?;
                        if let Some(slot) = mapped.as_mut_slice().get_mut(i) {
                            *slot = Some(id);
                        }
                        continue;
                    }
                    PNode::Record(s, l(a, &mapped, into)?)
                }
                PNode::Union(a) => PNode::Union(l(a, &mapped, into)?),
                PNode::Ref(mu, a) => PNode::Ref(mu, m(a, &mapped)?),
                PNode::OutRef(a) => PNode::OutRef(m(a, &mapped)?),
                PNode::Ptr(mu, a) => PNode::Ptr(mu, m(a, &mapped)?),
                PNode::Array(a, len) => PNode::Array(m(a, &mapped)?, m(len, &mapped)?),
                PNode::Slice(a) => PNode::Slice(m(a, &mapped)?),
                PNode::Pat(a, r) => PNode::Pat(m(a, &mapped)?, l(r, &mapped, into)?),
                PNode::Adt(k, a) => PNode::Adt(k, l(a, &mapped, into)?),
                PNode::FnDef(k, a) => PNode::FnDef(k, l(a, &mapped, into)?),
                PNode::FnPtr(a, h) => PNode::FnPtr(l(a, &mapped, into)?, h),
                PNode::Closure { owner, ordinal, args } => {
                    PNode::Closure { owner, ordinal, args: l(args, &mapped, into)? }
                }
                PNode::Coroutine { owner, ordinal, args } => {
                    PNode::Coroutine { owner, ordinal, args: l(args, &mapped, into)? }
                }
                PNode::Alias { trait_, name, args } => {
                    PNode::Alias { trait_, name, args: l(args, &mapped, into)? }
                }
                PNode::Opaque(k, a) => PNode::Opaque(k, l(a, &mapped, into)?),
                PNode::Dynamic(a) => PNode::Dynamic(l(a, &mapped, into)?),
                PNode::ExTrait(k, a) => PNode::ExTrait(k, l(a, &mapped, into)?),
                PNode::ExProj { trait_, name, args, term } => {
                    PNode::ExProj { trait_, name, args: l(args, &mapped, into)?, term: m(term, &mapped)? }
                }
            };
            if let Some(slot) = mapped.as_mut_slice().get_mut(i) {
                *slot = Some(into.intern(copied).ok()?);
            }
        }
        usize::try_from(root.0).ok().and_then(|at| mapped.as_slice().get(at).copied().flatten())
    }
}

/// One field's display name, accessor spelling (e.g. `("hp", "hp")` or `("0", "0")`), formatted
/// concrete type name (e.g. `"u32"`, `"&str"`, `"Point"`), byte size, alignment, and canonical
/// type tag (e.g. `"u32"`, `"f32"`, `"bool"`, `"str"`, `"struct"`, `"record"`).
struct FieldSpec<'a> {
    name: Covariant<'a, String>,
    access: Covariant<'a, String>,
    ty_name: Covariant<'a, String>,
    size: u64,
    align: u64,
    type_tag: &'static str,
}

#[derive(Clone, Copy, Default)]
struct NeedMeta {
    ty_name: bool,
    layout: bool,
    type_tag: bool,
    offset: bool,
}

impl NeedMeta {
    const ALL: Self = Self { ty_name: true, layout: true, type_tag: true, offset: true };

    fn add(&mut self, kind: TypeFieldKind) {
        match kind {
            TypeFieldKind::TyName => self.ty_name = true,
            TypeFieldKind::Size | TypeFieldKind::Align => self.layout = true,
            TypeFieldKind::TypeTag => self.type_tag = true,
            TypeFieldKind::Offset => self.offset = true,
            TypeFieldKind::Name | TypeFieldKind::Index => {}
        }
    }

    fn describe<'n, 'a, 's, S: NamesSource<'n>>(
        self,
        r: &Records<'_, 'n, S>,
        tys: PTys<'_>,
        ty: Option<PTy>,
        args: &mut MetaArgsView<'_, 'a>,
        spelling: Option<&dyn Fn(tc::Name) -> Option<&'s str>>,
        alloc: Alloc<'a>,
    ) -> Result<(Covariant<'a, String>, u64, u64, &'static str), &'static str> {
        with alloc = alloc {
            let mut ty_name = Covariant::new(String::new(), alloc);
            if self.ty_name {
                if let Some(ty) = ty {
                    format_pty_name(r, tys, ty, args.names, spelling, &mut ty_name);
                } else {
                    ty_name.push('_');
                }
            }
            let (size, align) = if self.layout {
                let layouts = args.layouts.get_or_insert_with(|| FieldLayouts::new(alloc));
                layouts.size_align(&ReflectionFacts(r.store), tys, ty.ok_or("missing field type")?)?
            } else {
                (0, 1)
            };
            let type_tag = ty.filter(|_| self.type_tag)
                .map_or("opaque", |ty| pty_type_tag(r, tys, ty, args.tags));
            Ok((ty_name, size, align, type_tag))
        }
    }
}

#[derive(Default)]
struct MetaArgsView<'s, 'a> {
    names: &'s [Covariant<'a, String>],
    layouts: Option<FieldLayouts<'a>>,
    tags: &'s [&'static str],
}

/// Structural or nominal aggregate identity (after peeling one `&` / `&mut`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum AggShape {
    Record(tc::RecordSchema),
    Tuple(usize),
    Struct(ItemKey),
}

/// One enum variant's declaration name, optional `#[blaze::tag("...")]` wire string, constructor
/// shape, and field names (empty for unit, `"0"`, `"1"`, ... for tuple, declared identifier names
/// for braced).
struct EnumVariantSpec<'a> {
    name: Covariant<'a, String>,
    tag: Option<Covariant<'a, String>>,
    ctor: tc::CtorKind,
    fields: Covariant<'a, Vec<Covariant<'a, String>>>,
}

/// Written names and variant attributes from one head. Owned spellings let the
/// lowered head's scratch go away.
struct AdtSpelling {
    names: Covariant<'static, Map<tc::Name, Covariant<'static, String>>>,
    tags: Covariant<'static, Vec<Option<Covariant<'static, String>>>>,
}

impl AdtSpelling {
    fn get(&self, name: tc::Name) -> Option<&str> {
        self.names.get().0.get(&name).map(|s| s.as_str())
    }
}

type SharedSpelling = Rc<AdtSpelling, Alloc<'static>>;
type SpellingsByHead = Map<ItemKey, Result<SharedSpelling, EnumRenderError>>;

pub(in crate::front2) struct InlineForSpellings {
    // The first lookup binds the cache to the head store's long-lived allocator.
    by_head: Option<Covariant<'static, SpellingsByHead>>,
}

impl InlineForSpellings {
    pub(in crate::front2) const fn new() -> Self {
        Self { by_head: None }
    }
}

#[thread_local]
static ACTIVE_SPELLINGS: core::cell::RefCell<Option<InlineForSpellings>> =
    core::cell::RefCell::new(None);

/// Lends a lazy program's spellings to the expansion calls made during one front-end request.
/// The request owns its cache and can nest a different front end on the same thread.
pub(in crate::front2) fn with_adt_spellings<T>(
    cache: &mut InlineForSpellings,
    f: impl FnOnce() -> T,
) -> T {
    struct Restore<'a> {
        cache: &'a mut InlineForSpellings,
        previous: Option<InlineForSpellings>,
    }

    impl Drop for Restore<'_> {
        fn drop(&mut self) {
            let active = ACTIVE_SPELLINGS.replace(self.previous.take());
            if let Some(cache) = active {
                *self.cache = cache;
            }
        }
    }

    let active = core::mem::replace(cache, InlineForSpellings::new());
    let previous = ACTIVE_SPELLINGS.replace(Some(active));
    let _restore = Restore { cache, previous };
    f()
}

/// How an enum type is prefixed before `::Variant` in expanded `match` arms.
enum EnumPrefix<'a> {
    /// `<Type>` (generic param or `Self` substituted via `param_subst`, carrying its type args).
    Anchored(Covariant<'a, String>),
    /// Bare or crate/extern-qualified path `crate::mod::Enum` (generic args inferred from scrutinee).
    Path(Covariant<'a, String>),
}

/// Returns `true` if `s` is a Rust strict or reserved keyword that must be written `r#{s}`
/// when emitted as a variant or field identifier in expanded source text.
fn is_rust_keyword(s: &str) -> bool {
    matches!(
        s,
        "as" | "async"
            | "await"
            | "break"
            | "const"
            | "continue"
            | "crate"
            | "dyn"
            | "else"
            | "enum"
            | "extern"
            | "false"
            | "fn"
            | "for"
            | "gen"
            | "if"
            | "impl"
            | "in"
            | "let"
            | "loop"
            | "match"
            | "mod"
            | "move"
            | "mut"
            | "pub"
            | "ref"
            | "return"
            | "self"
            | "Self"
            | "static"
            | "struct"
            | "super"
            | "trait"
            | "true"
            | "type"
            | "unsafe"
            | "use"
            | "where"
            | "while"
            | "abstract"
            | "become"
            | "box"
            | "do"
            | "final"
            | "macro"
            | "override"
            | "priv"
            | "try"
            | "typeof"
            | "unsized"
            | "virtual"
            | "yield"
    )
}

/// Writes `ident` as a valid Rust identifier (`r#{ident}` when `ident` is a keyword).
fn write_rust_ident(out: &mut String, ident: &str) using alloc: Alloc<'_> {
    let bare = display_variant_name(ident);
    if is_rust_keyword(bare) {
        out.push_str("r#");
    }
    out.push_str(bare);
}

impl EnumPrefix<'_> {
    fn write_variant(&self, out: &mut String, variant: &str) using alloc: Alloc<'_> {
        match self {
            EnumPrefix::Anchored(ty) => {
                format_into(out, format_args!("<{}>::", ty.as_str()));
                write_rust_ident(out, variant);
            }
            EnumPrefix::Path(path) => {
                format_into(out, format_args!("{}::", path.as_str()));
                write_rust_ident(out, variant);
            }
        }
    }
}

/// Strips any leading raw-identifier `r#` prefix for display metadata (`name`/`lower`/`snake`),
/// while leaving raw variant names intact in emitted `<E>::r#variant` code/patterns.
fn display_variant_name(raw: &str) -> &str {
    raw.strip_prefix("r#").unwrap_or(raw)
}

/// Checks whether `haystack` mentions `ident` as a standalone identifier token.
fn mentions_ident(haystack: &str, ident: &str) -> bool {
    let bytes = haystack.as_bytes();
    let is_word = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b >= 0x80;
    let mut from = 0usize;
    while let Some(rel) = haystack.get(from..).and_then(|s| s.find(ident)) {
        let start = from + rel;
        let end = start + ident.len();
        let left_ok = start == 0 || !bytes.get(start - 1).is_some_and(|&b| is_word(b));
        let right_ok = !bytes.get(end).is_some_and(|&b| is_word(b));
        if left_ok && right_ok {
            return true;
        }
        from = end;
    }
    false
}

/// Writes `s` converted to ASCII lowercase into `out` (UTF-8 safe).
fn write_ascii_lower(out: &mut String, s: &str) using alloc: Alloc<'_> {
    for ch in s.chars() {
        out.push(ch.to_ascii_lowercase());
    }
}

/// Writes `s` converted from PascalCase / camelCase / acronym identifiers into separated words
/// using separator `sep` (`'_'` or `'-'`) and ASCII case controlled by `upper` (`false` for
/// `snake_case` / `kebab-case`, `true` for `SCREAMING_SNAKE_CASE`). Preserves non-ASCII
/// characters verbatim.
///
/// Examples:
/// - `snake`: `"OnDeleteCascade"` -> `"on_delete_cascade"`, `"HTTPServer"` -> `"http_server"`
/// - `kebab`: `"OnDeleteCascade"` -> `"on-delete-cascade"`, `"HTTPServer"` -> `"http-server"`
/// - `screaming`: `"OnDeleteCascade"` -> `"ON_DELETE_CASCADE"`, `"HTTPServer"` -> `"HTTP_SERVER"`
fn write_separated_case(out: &mut String, s: &str, sep: char, upper: bool) using alloc: Alloc<'_> {
    let mut iter = s.chars().peekable();
    let mut prev: Option<char> = None;
    while let Some(ch) = iter.next() {
        if ch.is_ascii_uppercase() {
            if let Some(p) = prev {
                let next = iter.peek().copied();
                let boundary = p != '_'
                    && p != '-'
                    && (p.is_ascii_lowercase()
                        || p.is_ascii_digit()
                        || !p.is_ascii()
                        || (p.is_ascii_uppercase() && next.is_some_and(|n| n.is_ascii_lowercase())));
                if boundary {
                    out.push(sep);
                }
            }
            out.push(if upper { ch } else { ch.to_ascii_lowercase() });
        } else if ch == '_' {
            out.push(sep);
        } else if upper && ch.is_ascii_lowercase() {
            out.push(ch.to_ascii_uppercase());
        } else {
            out.push(ch);
        }
        prev = Some(ch);
    }
}

/// Writes `s` converted into `snake_case` via [`write_separated_case`].
fn write_snake_case(out: &mut String, s: &str) using alloc: Alloc<'_> {
    write_separated_case(out, s, '_', false);
}

/// Writes `s` converted into `kebab-case` via [`write_separated_case`].
fn write_kebab_case(out: &mut String, s: &str) using alloc: Alloc<'_> {
    write_separated_case(out, s, '-', false);
}

/// Writes `s` converted into `SCREAMING_SNAKE_CASE` via [`write_separated_case`].
fn write_screaming_case(out: &mut String, s: &str) using alloc: Alloc<'_> {
    write_separated_case(out, s, '_', true);
}

/// Writes `s` escaped for inside a Rust double-quoted string literal (`"..."`).
fn write_rust_str_escaped(out: &mut String, s: &str) using alloc: Alloc<'_> {
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            _ => out.push(ch),
        }
    }
}

/// Extracts the string literal argument of `#[blaze::tag("...")]` or `#[blaze::tag = "..."]`.
fn parse_tag_attr_str<'a>(args: &str, alloc: Alloc<'a>) -> Option<Covariant<'a, String>> {
    with alloc = alloc {
        let mut inner = args.trim();
        if let Some(stripped) = inner.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
            inner = stripped.trim();
        } else if let Some(stripped) = inner.strip_prefix('=') {
            inner = stripped.trim();
        }
        if let Some(body) = inner.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
            let mut out = Covariant::new(String::with_capacity(body.len()), alloc);
            let mut chars = body.chars();
            while let Some(ch) = chars.next() {
                if ch == '\\' {
                    match chars.next()? {
                        '\\' => out.push('\\'),
                        '"' => out.push('"'),
                        'n' => out.push('\n'),
                        'r' => out.push('\r'),
                        't' => out.push('\t'),
                        '0' => out.push('\0'),
                        other => out.push(other),
                    }
                } else {
                    out.push(ch);
                }
            }
            return Some(out);
        }
        if let Some(rest) = inner.strip_prefix('r') {
            let hashes = rest.bytes().take_while(|&b| b == b'#').count();
            let after_hashes = rest.get(hashes..)?;
            let body_and_end = after_hashes.strip_prefix('"')?;
            let end_len = 1 + hashes;
            if body_and_end.len() < end_len {
                return None;
            }
            let split = body_and_end.len() - end_len;
            let tail = body_and_end.get(split..)?;
            if !tail.strip_prefix('"')?.bytes().all(|b| b == b'#') {
                return None;
            }
            let body = body_and_end.get(..split)?;
            let out = Covariant::new(String::from_str(body), alloc);
            return Some(out);
        }
        None
    }
}

/// Typed failure while extracting or rendering an enum `inline for` / `variants::<E>()` site.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EnumRenderError {
    AdtLoadFailed,
    AdtUnavailable,
    NotAnEnum,
    NoLibraryKey,
    NoSourceText,
    HeadLowerFailed,
    SpellVariantNames,
    UnspelledVariantName,
    FieldRangeOutOfBounds,
    UnspelledFieldName,
    ReadRecordPat,
    DecodeRecordField,
    ReadRecordFieldName,
    ReadRecordBindRange,
    SliceRecordBind,
    BadEnumRecordField,
    BadVariantsRecordField,
    ReadEnumPat,
    ReadTupleElems,
    SliceTupleElem,
    SlicePat,
    SliceIter,
    SliceTyArg,
    SliceBody,
    VariantsValueNeedsUnitEnum,
}

impl EnumRenderError {
    const fn message(self) -> &'static str {
        match self {
            EnumRenderError::AdtLoadFailed => "enum definition could not be loaded",
            EnumRenderError::AdtUnavailable => "enum definition is not available",
            EnumRenderError::NotAnEnum => "expected an enum type",
            EnumRenderError::NoLibraryKey => "enum has no library key for variant spellings",
            EnumRenderError::NoSourceText => "enum has no source text",
            EnumRenderError::HeadLowerFailed => "enum head did not lower",
            EnumRenderError::SpellVariantNames => "enum variant names could not be spelled",
            EnumRenderError::UnspelledVariantName => "enum variant name is unspelled",
            EnumRenderError::FieldRangeOutOfBounds => "enum variant field range is out of bounds",
            EnumRenderError::UnspelledFieldName => "enum struct variant field name is unspelled",
            EnumRenderError::ReadRecordPat => "could not read enum inline for record pattern",
            EnumRenderError::DecodeRecordField => "could not decode enum inline for record pattern field",
            EnumRenderError::ReadRecordFieldName => "could not read enum inline for record pattern field name",
            EnumRenderError::ReadRecordBindRange => "could not read enum inline for record pattern binding range",
            EnumRenderError::SliceRecordBind => "could not slice enum inline for record pattern binding",
            EnumRenderError::BadEnumRecordField => {
                "enum inline for record pattern fields must be drawn from: name, lower, snake, kebab, screaming, tag, index, payload"
            }
            EnumRenderError::BadVariantsRecordField => {
                "variants::<E>() record pattern fields must be drawn from: name, lower, snake, kebab, screaming, tag, index, value"
            }
            EnumRenderError::ReadEnumPat => "could not read enum inline for pattern",
            EnumRenderError::ReadTupleElems => "could not read enum tuple pattern elements",
            EnumRenderError::SliceTupleElem => "could not slice enum tuple pattern element",
            EnumRenderError::SlicePat => "could not slice enum inline for pattern",
            EnumRenderError::SliceIter => "could not slice enum iterable source text",
            EnumRenderError::SliceTyArg => "could not slice type argument for variants::<E>() expansion",
            EnumRenderError::SliceBody => "could not slice body source text for enum inline for expansion",
            EnumRenderError::VariantsValueNeedsUnitEnum => {
                "variants::<E>() value binding requires a fieldless enum (use a metadata-only pattern like { name, index } or (name, _, _) for enums with fields)"
            }
        }
    }
}

/// Loads spellings once per defining item. Read the defining text even on a hit so
/// this body's records cover the dependency.
fn adt_spelling<'n, S: NamesSource<'n>>(
    r: &Records<'_, 'n, S>,
    local: &mut InlineForSpellings,
    adt_key: ItemKey,
    is_enum: bool,
) -> Result<SharedSpelling, EnumRenderError> {
    let lib = r.keys.library_in(r.names, adt_key).ok_or(EnumRenderError::NoLibraryKey)?;
    let text = r.names.text_of(lib).ok_or(EnumRenderError::NoSourceText)?.text;
    head_spelling(r, local, adt_key, lib, text, is_enum, r.store.tys.alloc())
}

fn head_spelling<'n, S: NamesSource<'n>>(
    r: &Records<'_, 'n, S>,
    local: &mut InlineForSpellings,
    item: ItemKey,
    lib: blaze_id::ItemKey,
    text: &'n str,
    is_enum: bool,
    alloc: Alloc<'static>,
) -> Result<SharedSpelling, EnumRenderError> {
    let mut scoped = ACTIVE_SPELLINGS.borrow_mut();
    let cache = scoped.as_mut().unwrap_or(local);
    let by_head = cache.by_head.get_or_insert_with(|| with alloc = alloc {
        Covariant::new(Map::new(), alloc)
    });
    let alloc = by_head.get().1;
    with alloc = alloc {
        match by_head.entry(item) {
            blaze_hash::cap::Entry::Occupied(entry) => {
                // Replay the crate-wide reads made by signature lowering for this body.
                if let Some(krate) = r.names.crate_of(lib) {
                    let _ = r.names.cfg_atoms(krate);
                    let _ = r.names.has_feature(krate, "cfg_version");
                    let _ = r.names.edition_of(krate);
                    let _ = r.names.blaze_extensions(krate);
                }
                #[cfg(test)]
                tests::count(tests::Work::HeadHit);
                entry.get().clone()
            }
            blaze_hash::cap::Entry::Vacant(entry) => {
                #[cfg(test)]
                tests::count(tests::Work::Head);
                let spelling = super::heads::with_lowered(r.names, lib, text, |view| {
                    let spell = Spelling::of_in(view, r.store.work_alloc())
                        .map_err(|_| EnumRenderError::SpellVariantNames)?;
                    let mut names = Covariant::new(Map::with_capacity(view.names.len()), alloc);
                    for i in 0..view.names.len() {
                        let Ok(i) = u32::try_from(i) else { break };
                        let name = tc::Name(view.name(blaze_zir::body::form::NameIdx(i))
                            .map_err(|_| EnumRenderError::SpellVariantNames)?);
                        if let Ok(text) = spell.get(name) {
                            names.insert(name, Covariant::new(String::from_str(text), alloc));
                        }
                    }
                    let mut tags = Covariant::new(Vec::new(), alloc);
                    if is_enum {
                        for &v_node in view.rows(view.list(blaze_zir::body::head::FIELDS)).unwrap_or(&[]) {
                            let mut tag = None;
                            if let Ok(variant) = blaze_zir::body::Variant::decode(v_node) {
                                if let Ok(attrs) = view.rows(variant.attrs) {
                                    for &attr_node in attrs {
                                        if let Ok(attr) = view.attr(attr_node) {
                                            if let Ok(path) = view.text_at(attr.path) {
                                                if matches!(path.trim(), "blaze::tag" | "::blaze::tag") {
                                                    if let Ok(args) = view.text_at(attr.args) {
                                                        if let Some(parsed) = parse_tag_attr_str(args, alloc) {
                                                            tag = Some(parsed);
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            tags.push(tag);
                        }
                    }
                    Ok(Rc::new_in(AdtSpelling { names, tags }, alloc))
                })
                .map_err(|_| EnumRenderError::HeadLowerFailed)
                .and_then(|spelling| spelling);
                entry.insert(spelling.clone());
                spelling
            }
        }
    }
}

/// Extracts all variants of an `AdtKind::Enum` in declaration order.
fn extract_enum_variants<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    spellings: &mut InlineForSpellings,
    adt_key: ItemKey,
    alloc: Alloc<'a>,
) -> Result<Covariant<'a, Vec<EnumVariantSpec<'a>>>, EnumRenderError> {
    with alloc = alloc {
        if !r.store.adts.contains_key(&adt_key) {
            if let Some(lib) = r.keys.library_in(r.names, adt_key) {
                if r.store.ensure(r.names, r.keys, Want::Adt(lib)).is_err() {
                    return Err(EnumRenderError::AdtLoadFailed);
                }
            }
        }
        let Some(adt) = r.store.adts.get(&adt_key) else {
            return Err(EnumRenderError::AdtUnavailable);
        };
        if adt.kind != tc::AdtKind::Enum {
            return Err(EnumRenderError::NotAnEnum);
        }
        if adt.variants.is_empty() {
            return Ok(Covariant::new(Vec::new(), alloc));
        }
        let head_spell = adt_spelling(r, spellings, adt_key, true)?;
        let mut variants: Covariant<'a, Vec<EnumVariantSpec<'a>>> =
            Covariant::new(Vec::with_capacity(adt.variants.len()), alloc);
        for (vi, v) in adt.variants.iter().enumerate() {
            let Some(v_text) = head_spell.get(v.name) else {
                return Err(EnumRenderError::UnspelledVariantName);
            };
            let name = Covariant::new(String::from_str(v_text), alloc);
            let tag = head_spell.tags.as_slice().get(vi).and_then(Option::as_ref)
                .map(|s| Covariant::new(String::from_str(s.as_str()), alloc));
            let Some(adt_fields) = adt.fields.as_slice().get(v.fields.range()) else {
                return Err(EnumRenderError::FieldRangeOutOfBounds);
            };
            let mut fields: Covariant<'a, Vec<Covariant<'a, String>>> = Covariant::new(Vec::with_capacity(adt_fields.len()), alloc);
            match v.ctor {
                tc::CtorKind::Unit => {}
                tc::CtorKind::Tuple => {
                    for idx in 0..adt_fields.len() {
                        let mut f_name = Covariant::new(String::new(), alloc);
                        format_into(&mut f_name, format_args!("{idx}"));
                        fields.push(f_name);
                    }
                }
                tc::CtorKind::Braces => {
                    for f in adt_fields {
                        let Some(f_text) = head_spell.get(f.name) else {
                            return Err(EnumRenderError::UnspelledFieldName);
                        };
                        let f_name = Covariant::new(String::from_str(f_text), alloc);
                        fields.push(f_name);
                    }
                }
            }
            variants.push(EnumVariantSpec { name, tag, ctor: v.ctor, fields });
        }
        Ok(variants)
    }
}

/// Computes a valid path prefix (`<E>` / `<Self>` / `crate::...::Enum` / `::dep::...::Enum` / `LocalEnum`)
/// for matching variants of `adt_key` inside `body`.
fn spell_enum_prefix<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    spellings: &mut InlineForSpellings,
    body: &Body<'n>,
    probe_tys: PTys<'_>,
    inner_ty: PTy,
    adt_key: ItemKey,
    alloc: Alloc<'a>,
) -> Option<EnumPrefix<'a>> {
    with alloc = alloc {
        // 1. Inside a monomorphized generic body, prefer the in-scope type parameter name (or `Self`)
        //    so private, block-local, and cross-crate enums resolve cleanly via `<E>::Variant`
        //    without visibility or cross-crate path issues.
        if let Some((orig_key, subst_args)) = &body.param_subst {
            let mut self_matches = false;
            let mut matched_param: Option<tc::Name> = None;
            let mut orig_lib_text: Option<(blaze_id::ItemKey, &'n str)> = None;
            if let Some(orig_head) = r.store.fns.get(orig_key) {
                match orig_head.self_ {
                    SelfTy::None => {}
                    SelfTy::Trait(_) => {
                        if let Some(&first) = subst_args.first() {
                            if args_equal(r.store.tys.view(), &[first], probe_tys, &[inner_ty], alloc) {
                                self_matches = true;
                            }
                        }
                    }
                    SelfTy::Ty(self_ty, _) => {
                        if let Ok(sub_self) = r.store.tys.subst(self_ty, subst_args) {
                            if args_equal(r.store.tys.view(), &[sub_self], probe_tys, &[inner_ty], alloc) {
                                self_matches = true;
                            }
                        }
                    }
                }
                if !self_matches {
                    let store_view = r.store.tys.view();
                    for &(param_name, param_idx) in orig_head.params.iter() {
                        if let Ok(ix) = usize::try_from(param_idx) {
                            if let Some(&sub_ty) = subst_args.as_slice().get(ix) {
                                if args_equal(store_view, &[sub_ty], probe_tys, &[inner_ty], alloc) {
                                    matched_param = Some(param_name);
                                    orig_lib_text = Some((orig_head.lib, orig_head.text));
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            if self_matches {
                let s = Covariant::new(String::from_str("Self"), alloc);
                return Some(EnumPrefix::Anchored(s));
            }
            if let Some(param_name) = matched_param {
                let view = body.lowered.view();
                if let Ok(spell) = Spelling::of(&view) {
                    if let Ok(text) = spell.get(param_name) {
                        let s = Covariant::new(String::from_str(text), alloc);
                        return Some(EnumPrefix::Anchored(s));
                    }
                }
                if let Some((lib, text)) = orig_lib_text {
                    if let Ok(spell) = head_spelling(r, spellings, *orig_key, lib, text, false, r.store.tys.alloc()) {
                        if let Some(p_text) = spell.get(param_name) {
                            let s = Covariant::new(String::from_str(p_text), alloc);
                            return Some(EnumPrefix::Anchored(s));
                        }
                    }
                }
            }
        }

        // 2. Concrete enum: use bare name if block-local, else `crate::...::Enum` (same crate)
        //    or `::krate::...::Enum` (external crate).
        let lib = r.keys.library_in(r.names, adt_key)?;
        let name = r.names.name_of(lib)?;
        if let Some(home) = r.names.home_of(lib) {
            if r.store.locals.block_owner(home).is_some() {
                let s = Covariant::new(String::from_str(name), alloc);
                return Some(EnumPrefix::Path(s));
            }
            let segments = super::item_shown::shown_segments(r.names, home, alloc)?;
            if r.names.module_path(home)?.split("::").count() != segments.len() {
                // An anonymous ancestor breaks the absolute path. Only the defining
                // module can use `self` without proving a block-relative path is in scope.
                if home != body.module {
                    return None;
                }
                let mut path = Covariant::new(String::from_str("self::"), alloc);
                path.push_str(name);
                return Some(EnumPrefix::Path(path));
            }
            let same_crate = r.names.crate_of(lib)? == r.names.crate_of(body.item)?;
            let mut buf = Covariant::new(String::new(), alloc);
            if same_crate {
                buf.push_str("crate");
            }
            for seg in segments.iter().skip(usize::from(same_crate)) {
                buf.push_str("::");
                buf.push_str(seg);
            }
            buf.push_str("::");
            buf.push_str(name);
            return Some(EnumPrefix::Path(buf));
        }
        let s = Covariant::new(String::from_str(name), alloc);
        Some(EnumPrefix::Path(s))
    }
}

/// Classification of an `inline for` iterable's type.
enum IterKind<'a> {
    /// Depends on a generic type parameter (`T`, `&T`, `&mut T`): defer to monomorphic specialization.
    Generic,
    /// Concrete record, tuple, or single-variant struct (optionally behind `&` or `&mut`).
    Concrete { shape: AggShape, ref_mutbl: Option<Mutbl>, fields: Covariant<'a, Vec<FieldSpec<'a>>> },
    /// Concrete enum (optionally behind `&` or `&mut`), unrolled as an exhaustive `match`.
    Enum { adt: ItemKey, inner_ty: PTy, variants: Covariant<'a, Vec<EnumVariantSpec<'a>>> },
    /// Not a record, tuple, struct, or enum.
    NotIterable(&'static str),
}

/// Escapes `s` for inclusion inside a Rust double-quoted string literal (without outer quotes).
fn write_str_lit_escaped(out: &mut String, s: &str) using alloc: Alloc<'_> {
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            other => out.push(other),
        }
    }
}

/// Writes a field accessor token (`0`, `1` for tuples/tuple-structs; identifier or `r#kw` for
/// named fields).
fn write_field_accessor(out: &mut String, access: &str) using alloc: Alloc<'_> {
    if access.as_bytes().first().is_some_and(u8::is_ascii_digit) {
        out.push_str(access);
    } else {
        write_rust_ident(out, access);
    }
}

/// Iteratively formats a [`PTy`] into a human-readable type name string (e.g. `"u32"`, `"&str"`,
/// `"Point"`, `"(u32, i64)"`, `"{ a: u32, b: bool }"`), substituting `PNode::Param(i)` from
/// `param_names` when formatting fields of an instantiated generic struct.
fn format_pty_name<'n, 's, S: NamesSource<'n>>(
    r: &Records<'_, 'n, S>,
    tys: PTys<'_>,
    root: PTy,
    param_names: &[Covariant<'_, String>],
    spell: Option<&dyn Fn(tc::Name) -> Option<&'s str>>,
    out: &mut String,
) using alloc: Alloc<'_> {
    #[cfg(test)]
    tests::count(tests::Work::Name);
    enum FmtOp<'s> {
        Ty(PTy),
        Text(&'s str),
    }
    let mut stack: Covariant<'_, Vec<FmtOp<'_>>> = Covariant::new(Vec::with_capacity(16), alloc);
    stack.push(FmtOp::Ty(root));
    let mut steps = 0usize;
    while let Some(op) = stack.pop() {
        steps += 1;
        if steps > MAX_TY_WALK {
            out.push_str("...");
            break;
        }
        match op {
            FmtOp::Text(s) => out.push_str(s),
            FmtOp::Ty(ty) => match tys.get(ty) {
                Some(PNode::Bool) => out.push_str("bool"),
                Some(PNode::Char) => out.push_str("char"),
                Some(PNode::Str) => out.push_str("str"),
                Some(PNode::Never) => out.push('!'),
                Some(PNode::Int(i)) => match i {
                    tc::IntTy::Isize => out.push_str("isize"),
                    tc::IntTy::I8 => out.push_str("i8"),
                    tc::IntTy::I16 => out.push_str("i16"),
                    tc::IntTy::I32 => out.push_str("i32"),
                    tc::IntTy::I64 => out.push_str("i64"),
                    tc::IntTy::I128 => out.push_str("i128"),
                    tc::IntTy::Bits(w) => {
                        format_into(out, format_args!("i{}", w.get()));
                    }
                },
                Some(PNode::Uint(u)) => match u {
                    tc::UintTy::Usize => out.push_str("usize"),
                    tc::UintTy::U8 => out.push_str("u8"),
                    tc::UintTy::U16 => out.push_str("u16"),
                    tc::UintTy::U32 => out.push_str("u32"),
                    tc::UintTy::U64 => out.push_str("u64"),
                    tc::UintTy::U128 => out.push_str("u128"),
                    tc::UintTy::Bits(w) => {
                        format_into(out, format_args!("u{}", w.get()));
                    }
                },
                Some(PNode::Float(f)) => out.push_str(match f {
                    tc::FloatTy::F16 => "f16",
                    tc::FloatTy::F32 => "f32",
                    tc::FloatTy::F64 => "f64",
                    tc::FloatTy::F128 => "f128",
                }),
                Some(PNode::Ref(Mutbl::Not, inner)) => {
                    out.push('&');
                    stack.push(FmtOp::Ty(*inner));
                }
                Some(PNode::Ref(Mutbl::Mut, inner)) => {
                    out.push_str("&mut ");
                    stack.push(FmtOp::Ty(*inner));
                }
                Some(PNode::Ptr(Mutbl::Not, inner)) => {
                    out.push_str("*const ");
                    stack.push(FmtOp::Ty(*inner));
                }
                Some(PNode::Ptr(Mutbl::Mut, inner)) => {
                    out.push_str("*mut ");
                    stack.push(FmtOp::Ty(*inner));
                }
                Some(PNode::Slice(inner)) => {
                    out.push('[');
                    stack.push(FmtOp::Text("]"));
                    stack.push(FmtOp::Ty(*inner));
                }
                Some(PNode::Array(elem, len)) => {
                    out.push('[');
                    stack.push(FmtOp::Text("]"));
                    stack.push(FmtOp::Ty(*len));
                    stack.push(FmtOp::Text("; "));
                    stack.push(FmtOp::Ty(*elem));
                }
                Some(PNode::ConstValue { bits, .. }) => {
                    format_into(out, format_args!("{bits}"));
                }
                Some(PNode::Tuple(l)) => {
                    let elems = tys.list(*l).unwrap_or(&[]);
                    if elems.is_empty() {
                        out.push_str("()");
                    } else {
                        out.push('(');
                        stack.push(FmtOp::Text(")"));
                        if elems.len() == 1 {
                            stack.push(FmtOp::Text(","));
                        }
                        for (i, &e) in elems.iter().enumerate().rev() {
                            stack.push(FmtOp::Ty(e));
                            if i > 0 {
                                stack.push(FmtOp::Text(", "));
                            }
                        }
                    }
                }
                Some(PNode::Record(schema, l)) => {
                    let elems = tys.list(*l).unwrap_or(&[]);
                    let names = tys
                        .record_names(*schema)
                        .or_else(|| r.store.tys.view().record_names(*schema))
                        .unwrap_or(&[]);
                    if elems.is_empty() {
                        out.push_str("{}");
                    } else {
                        out.push_str("{ ");
                        stack.push(FmtOp::Text(" }"));
                        for (i, (&nm, &e)) in names.iter().zip(elems.iter()).enumerate().rev() {
                            stack.push(FmtOp::Ty(e));
                            stack.push(FmtOp::Text(": "));
                            let nm_str = r
                                .store
                                .maps
                                .record_field_name(nm)
                                .or_else(|| spell.and_then(|s| s(nm)))
                                .unwrap_or("_");
                            stack.push(FmtOp::Text(nm_str));
                            if i > 0 {
                                stack.push(FmtOp::Text(", "));
                            }
                        }
                    }
                }
                Some(PNode::Union(l)) => {
                    let elems = tys.list(*l).unwrap_or(&[]);
                    for (i, &e) in elems.iter().enumerate().rev() {
                        stack.push(FmtOp::Ty(e));
                        if i > 0 {
                            stack.push(FmtOp::Text(" | "));
                        }
                    }
                }
                Some(PNode::Adt(k, l)) => {
                    let name = r
                        .keys
                        .library_in(r.names, *k)
                        .and_then(|lib| r.names.name_of(lib))
                        .unwrap_or("_");
                    out.push_str(name);
                    let args = tys.list(*l).unwrap_or(&[]);
                    if !args.is_empty() {
                        out.push('<');
                        stack.push(FmtOp::Text(">"));
                        for (i, &a) in args.iter().enumerate().rev() {
                            stack.push(FmtOp::Ty(a));
                            if i > 0 {
                                stack.push(FmtOp::Text(", "));
                            }
                        }
                    }
                }
                Some(PNode::Param(i)) => {
                    if let Some(p) = usize::try_from(*i).ok().and_then(|ix| param_names.get(ix)) {
                        out.push_str(p.as_str());
                    } else {
                        format_into(out, format_args!("T{i}"));
                    }
                }
                Some(
                    PNode::OutRef(_) | PNode::Pat(..) | PNode::FnDef(..) | PNode::FnPtr(..)
                    | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
                    | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                    | PNode::ConstParam(_) | PNode::Dynamic(_) | PNode::ExTrait(..)
                    | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_),
                ) | None => out.push('_'),
            },
        }
    }
}

/// Returns the deterministic canonical type tag for `root` (`"bool"`, `"i32"`, `"f32"`, `"str"`,
/// `"struct"`, `"enum"`, `"record"`, `"tuple"`, `"array"`, `"slice"`, `"ref"`, `"ptr"`, `"fn"`,
/// `"opaque"`), substituting `PNode::Param(i)` from `param_tags`.
fn pty_type_tag<'n, S: NamesSource<'n>>(
    r: &Records<'_, 'n, S>,
    tys: PTys<'_>,
    mut cur: PTy,
    param_tags: &[&'static str],
) -> &'static str {
    #[cfg(test)]
    tests::count(tests::Work::Tag);
    for _ in 0..16 {
        match tys.get(cur) {
            Some(PNode::Pat(base, _)) => cur = *base,
            Some(PNode::Bool) => return "bool",
            Some(PNode::Char) => return "char",
            Some(PNode::Str) => return "str",
            Some(PNode::Never) => return "never",
            Some(PNode::Int(i)) => {
                return match i {
                    tc::IntTy::Isize => "isize",
                    tc::IntTy::I8 => "i8",
                    tc::IntTy::I16 => "i16",
                    tc::IntTy::I32 => "i32",
                    tc::IntTy::I64 => "i64",
                    tc::IntTy::I128 => "i128",
                    tc::IntTy::Bits(_) => "int_bits",
                };
            }
            Some(PNode::Uint(u)) => {
                return match u {
                    tc::UintTy::Usize => "usize",
                    tc::UintTy::U8 => "u8",
                    tc::UintTy::U16 => "u16",
                    tc::UintTy::U32 => "u32",
                    tc::UintTy::U64 => "u64",
                    tc::UintTy::U128 => "u128",
                    tc::UintTy::Bits(_) => "uint_bits",
                };
            }
            Some(PNode::Float(f)) => {
                return match f {
                    tc::FloatTy::F16 => "f16",
                    tc::FloatTy::F32 => "f32",
                    tc::FloatTy::F64 => "f64",
                    tc::FloatTy::F128 => "f128",
                };
            }
            Some(PNode::Ref(_, inner)) => {
                return if matches!(tys.get(*inner), Some(PNode::Str)) { "str" } else { "ref" };
            }
            Some(PNode::Ptr(..)) => return "ptr",
            Some(PNode::FnPtr(..)) => return "fn",
            Some(PNode::Slice(_)) => return "slice",
            Some(PNode::Array(..)) => return "array",
            Some(PNode::Tuple(_)) => return "tuple",
            Some(PNode::Record(..)) => return "record",
            Some(PNode::Union(_)) => return "union",
            Some(PNode::Adt(k, _)) => {
                return match r.store.adts.get(k).map(|a| a.kind) {
                    Some(tc::AdtKind::Enum) => "enum",
                    Some(tc::AdtKind::Union) => "union",
                    Some(tc::AdtKind::Struct) | None => "struct",
                };
            }
            Some(PNode::Param(i)) => {
                return param_tags
                    .get(blaze_own::blaze_int::idx(*i))
                    .copied()
                    .unwrap_or("opaque");
            }
            Some(
                PNode::OutRef(_) | PNode::FnDef(..) | PNode::Closure { .. }
                | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Alias { .. }
                | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
                | PNode::ConstParam(_) | PNode::Dynamic(_) | PNode::ExTrait(..)
                | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_),
            ) | None => return "opaque",
        }
    }
    "opaque"
}

/// Supply the same ADT facts as code generation. A missing head or discriminant
/// must refuse reflection, since guessing a representation changes field sizes.
struct ReflectionFacts<'s, 'n>(&'s super::heads::Store<'n>);

impl LayoutFacts for ReflectionFacts<'_, '_> {
    fn adt(&self, key: ItemKey) -> Option<tc::Adt<'_>> {
        let row = self.0.adts.get(&key)?;
        Some(tc::Adt {
            kind: row.kind,
            generics: row.generics,
            variants: &row.variants,
            fields: &row.fields,
            types: self.0.tys.view(),
        })
    }

    fn repr(&self, key: ItemKey) -> Result<ReprAttrs, Missing> {
        self.0.adts.get(&key).map(|row| row.repr).ok_or(Missing { item: key })
    }

    fn discriminant(&self, key: ItemKey, variant: u32) -> Result<Option<i128>, Missing> {
        self.0.adts.get(&key)
            .and_then(|row| row.discrs.as_slice().get(blaze_own::blaze_int::idx(variant)))
            .copied().map(Some).ok_or(Missing { item: key })
    }

    fn valid_range(&self, key: ItemKey) -> Result<ValidRange, Missing> {
        self.0.adts.get(&key).map(|row| row.valid).ok_or(Missing { item: key })
    }
}

/// Keep the actual type and const arguments across the head lookup. Substituting
/// only their sizes would lose array lengths and nested enum payload types.
struct FieldLayouts<'a> {
    ground: PortableTys<'a>,
    args: OwnedVec<'a, PTy>,
    layouts: Layouts<Alloc<'a>>,
    checked_nodes: usize,
}

impl<'a> FieldLayouts<'a> {
    fn new(alloc: Alloc<'a>) -> Self {
        Self {
            ground: PortableTys::new_in(alloc),
            args: OwnedVec::new_in(alloc),
            layouts: Layouts::new_in(alloc),
            checked_nodes: 0,
        }
    }

    /// Discover nested ADT heads before borrowing the store's field slices.
    /// The shared layout table retains each completed child for size_align.
    fn prepare<'n, S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        root: PTy,
    ) -> Result<(), &'static str> {
        let scratch = self.ground.alloc();
        loop {
            let facts = ReflectionFacts(r.store);
            let mut cx = LayoutCx { ground: &mut self.ground, facts: &facts, scratch };
            let Err(error) = self.layouts.of(root, &mut cx) else {
                return Ok(());
            };
            let blaze_build::layout::Refusal::NoAdt(missing) = error.why else {
                return Err("aggregate layout requires concrete field types and lengths");
            };
            if r.store.adts.contains_key(&missing) {
                return Err("aggregate layout has incomplete ADT facts");
            }
            let lib = r.keys.library_in(r.names, missing).ok_or("field definition is unavailable")?;
            r.store.ensure(r.names, r.keys, Want::Adt(lib))
                .map_err(|_| "field definition could not be loaded")?;
            if !r.store.adts.contains_key(&missing) {
                return Err("field definition did not provide the requested ADT");
            }
        }
    }

    fn size_align(
        &mut self,
        facts: &dyn LayoutFacts,
        tys: PTys<'_>,
        ty: PTy,
    ) -> Result<(u64, u64), &'static str> {
        #[cfg(test)]
        tests::count(tests::Work::Layout);
        let root = self.ground.copy_from(tys, ty, Some(&self.args))
            .map_err(|_| "field type or array length could not be substituted")?;
        // Layouts::of checks every nested array length via PTys::value_u64
        // and lays out every enum variant, including its repr-specific padding.
        let scratch = self.ground.alloc();
        let mut cx = LayoutCx { ground: &mut self.ground, facts, scratch };
        let id = self.layouts.of(root, &mut cx)
            .map_err(|_| "field layout requires a known definition and concrete field types and lengths")?;
        // The layout engine consumes bits. Also require the declared usize
        // type, including for arrays introduced while grounding ADT fields.
        let ground = self.ground.view();
        for node in ground.nodes().skip(self.checked_nodes) {
            if let PNode::Array(_, len) = node {
                let Some(PNode::ConstValue { ty, .. }) = ground.get(*len) else {
                    return Err("array length is not a concrete constant");
                };
                if !matches!(ground.get(*ty), Some(PNode::Uint(tc::UintTy::Usize)))
                    || ground.value_u64(*len).is_none()
                {
                    return Err("array length must be a valid usize");
                }
            }
        }
        self.checked_nodes = ground.len();
        let layout = self.layouts.get(id);
        if layout.tail != Tail::Sized {
            return Err("an unsized field has no static layout");
        }
        Ok((layout.size, layout.align_bytes()))
    }
}

/// Intermediate step of [`extract_fields`]: either resolved without mutating `Records`, or an ADT
/// whose definition must be ensured/inspected via `&mut Records` after dropping any `PTys` view
/// borrowing `&r.store.tys`.
enum FieldStep<'a> {
    Done(IterKind<'a>),
    Adt {
        ref_mutbl: Option<tc::Mutbl>,
        inner: PTy,
        adt_key: tc::ItemKey,
        adt_arg_names: Covariant<'a, Vec<Covariant<'a, String>>>,
        adt_arg_layouts: Option<FieldLayouts<'a>>,
        adt_arg_tags: Covariant<'a, Vec<&'static str>>,
    },
}

/// Resolves non-ADT field metadata using only a shared `&Records` borrow so callers holding a
/// `PTys` view over `&r.store.tys` can drop that view before calling [`extract_adt_fields`].
fn extract_fields_step<'n, 'a, S: NamesSource<'n>>(
    r: &Records<'_, 'n, S>,
    tys: PTys<'_>,
    ty: PTy,
    body_spell: &Spelling<'_>,
    need: NeedMeta,
    prepared: Option<FieldLayouts<'a>>,
    alloc: Alloc<'a>,
) -> FieldStep<'a> {
    with alloc = alloc {
        let (ref_mutbl, inner) = match tys.get(ty) {
            Some(PNode::Ref(mutbl, inner)) => (Some(*mutbl), *inner),
            Some(_) => (None, ty),
            None => return FieldStep::Done(IterKind::NotIterable("iterable expression has no resolved type")),
        };
        let Some(node) = tys.get(inner) else {
            return FieldStep::Done(IterKind::NotIterable("iterable expression has no resolved inner type"));
        };
        match *node {
            PNode::Param(_) => FieldStep::Done(IterKind::Generic),
            PNode::Record(schema, elem_list) => {
                let names = match tys.record_names(schema) {
                    Some(n) => n,
                    None => match r.store.tys.view().record_names(schema) {
                        Some(n) => n,
                        None => {
                            return FieldStep::Done(IterKind::NotIterable(
                                "structural record schema has no field names",
                            ));
                        }
                    },
                };
                let Ok(elem_tys) = tys.list(elem_list) else {
                    return FieldStep::Done(IterKind::NotIterable("invalid record field types"));
                };
                if elem_tys.len() != names.len() {
                    return FieldStep::Done(IterKind::NotIterable("record field names and types differ in length"));
                }
                let mut args = MetaArgsView { layouts: prepared, ..MetaArgsView::default() };
                let mut fields: Covariant<'a, Vec<FieldSpec<'a>>> = Covariant::new(Vec::with_capacity(names.len()), alloc);
                for (idx, &nm) in names.iter().enumerate() {
                    let text = match r.store.maps.record_field_name(nm) {
                        Some(t) => t,
                        None => match body_spell.get(nm) {
                            Ok(t) => t,
                            Err(_) => {
                                return FieldStep::Done(IterKind::NotIterable(
                                    "structural record field name is unspelled",
                                ));
                            }
                        },
                    };
                    let name = Covariant::new(String::from_str(text), alloc);
                    let access = Covariant::new(String::from_str(text), alloc);
                    let (ty_name, size, align, type_tag) = match need.describe(
                        r, tys, elem_tys.get(idx).copied(), &mut args,
                        Some(&|name| body_spell.get(name).ok()), alloc,
                    ) {
                        Ok(meta) => meta,
                        Err(why) => return FieldStep::Done(IterKind::NotIterable(why)),
                    };
                    fields.push(FieldSpec { name, access, ty_name, size, align, type_tag });
                }
                FieldStep::Done(IterKind::Concrete { shape: AggShape::Record(schema), ref_mutbl, fields })
            }
            PNode::Tuple(elems) => {
                let Ok(elem_tys) = tys.list(elems) else {
                    return FieldStep::Done(IterKind::NotIterable("invalid tuple field types"));
                };
                let count = elem_tys.len();
                let mut args = MetaArgsView { layouts: prepared, ..MetaArgsView::default() };
                let mut fields: Covariant<'a, Vec<FieldSpec<'a>>> = Covariant::new(Vec::with_capacity(count), alloc);
                for idx in 0..count {
                    let mut name = Covariant::new(String::new(), alloc);
                    format_into(&mut name, format_args!("{idx}"));
                    let mut access = Covariant::new(String::new(), alloc);
                    format_into(&mut access, format_args!("{idx}"));
                    let (ty_name, size, align, type_tag) = match need.describe(
                        r, tys, elem_tys.get(idx).copied(), &mut args,
                        Some(&|name| body_spell.get(name).ok()), alloc,
                    ) {
                        Ok(meta) => meta,
                        Err(why) => return FieldStep::Done(IterKind::NotIterable(why)),
                    };
                    fields.push(FieldSpec { name, access, ty_name, size, align, type_tag });
                }
                FieldStep::Done(IterKind::Concrete { shape: AggShape::Tuple(count), ref_mutbl, fields })
            }
            PNode::Adt(adt_key, adt_args) => {
                let mut adt_arg_names = Covariant::new(Vec::new(), alloc);
                let mut adt_arg_layouts = need.layout.then(|| FieldLayouts::new(alloc));
                let mut adt_arg_tags = Covariant::new(Vec::new(), alloc);
                if need.ty_name || need.layout || need.type_tag {
                    let Ok(adt_args) = tys.list(adt_args) else {
                        return FieldStep::Done(IterKind::NotIterable("invalid generic argument list"));
                    };
                    for &arg_ty in adt_args {
                        if need.ty_name {
                            let mut s = Covariant::new(String::new(), alloc);
                            format_pty_name(r, tys, arg_ty, &[], Some(&|name| body_spell.get(name).ok()), &mut s);
                            adt_arg_names.push(s);
                        }
                        if let Some(layouts) = &mut adt_arg_layouts {
                            let Ok(arg) = layouts.ground.copy_from(tys, arg_ty, None) else {
                                return FieldStep::Done(IterKind::NotIterable("invalid field layout argument"));
                            };
                            layouts.args.push_in(arg);
                        }
                        if need.type_tag {
                            adt_arg_tags.push(pty_type_tag(r, tys, arg_ty, &[]));
                        }
                    }
                }
                FieldStep::Adt { ref_mutbl, inner, adt_key, adt_arg_names, adt_arg_layouts, adt_arg_tags }
            }
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_)
            | PNode::Float(_) | PNode::Str | PNode::Never | PNode::Union(_)
            | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Array(..)
            | PNode::Slice(_) | PNode::Pat(..) | PNode::FnDef(..) | PNode::FnPtr(..)
            | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
            | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
            | PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::Dynamic(_)
            | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_)
            | PNode::Foreign(_) => FieldStep::Done(IterKind::NotIterable(
                "inline for requires a structural record, tuple, struct, or enum (or a reference to one)",
            )),
        }
    }
}

/// Finishes [`extract_fields_step`] for an ADT, ensuring its head in `r` if needed.
fn extract_adt_fields<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    spellings: &mut InlineForSpellings,
    ref_mutbl: Option<tc::Mutbl>,
    inner: PTy,
    adt_key: tc::ItemKey,
    mut args: MetaArgsView<'_, 'a>,
    need: NeedMeta,
    alloc: Alloc<'a>,
) -> IterKind<'a> {
    with alloc = alloc {
        if !r.store.adts.contains_key(&adt_key) {
            if let Some(lib) = r.keys.library_in(r.names, adt_key) {
                if r.store.ensure(r.names, r.keys, Want::Adt(lib)).is_err() {
                    return IterKind::NotIterable("struct definition could not be loaded");
                }
            }
        }
        if let Some(layouts) = &mut args.layouts {
            if matches!(r.store.adts.get(&adt_key).map(|adt| adt.kind), Some(tc::AdtKind::Struct)) {
                let Ok(params) = layouts.ground.intern_list(&layouts.args) else {
                    return IterKind::NotIterable("invalid struct arguments");
                };
                let Ok(root) = layouts.ground.intern(PNode::Adt(adt_key, params)) else {
                    return IterKind::NotIterable("invalid struct type");
                };
                if let Err(why) = layouts.prepare(r, root) {
                    return IterKind::NotIterable(why);
                }
            }
        }
        let Some(adt) = r.store.adts.get(&adt_key) else {
            return IterKind::NotIterable("struct definition is not available");
        };
        if adt.kind == tc::AdtKind::Enum {
            return match extract_enum_variants(r, spellings, adt_key, alloc) {
                Ok(variants) => IterKind::Enum { adt: adt_key, inner_ty: inner, variants },
                Err(why) => IterKind::NotIterable(why.message()),
            };
        }
        if adt.kind != tc::AdtKind::Struct {
            return IterKind::NotIterable("inline for supports records, tuples, structs, and enums (not unions)");
        }
        let Some(variant) = adt.variants.first() else {
            return IterKind::Concrete {
                shape: AggShape::Struct(adt_key),
                ref_mutbl,
                fields: Covariant::new(Vec::new(), alloc),
            };
        };
        let Some(adt_fields) = adt.fields.as_slice().get(variant.fields.range()) else {
            return IterKind::NotIterable("struct field range is out of bounds");
        };
        let store_tys = r.store.tys.view();
        match variant.ctor {
            tc::CtorKind::Unit => IterKind::Concrete {
                shape: AggShape::Struct(adt_key),
                ref_mutbl,
                fields: Covariant::new(Vec::new(), alloc),
            },
            tc::CtorKind::Tuple => {
                let mut fields: Covariant<'a, Vec<FieldSpec<'a>>> =
                    Covariant::new(Vec::with_capacity(adt_fields.len()), alloc);
                for (idx, f) in adt_fields.iter().enumerate() {
                    let mut name = Covariant::new(String::new(), alloc);
                    format_into(&mut name, format_args!("{idx}"));
                    let mut access = Covariant::new(String::new(), alloc);
                    format_into(&mut access, format_args!("{idx}"));
                    let (ty_name, size, align, type_tag) = match need.describe(r, store_tys, Some(f.ty), &mut args, None, alloc) {
                        Ok(meta) => meta,
                        Err(why) => return IterKind::NotIterable(why),
                    };
                    fields.push(FieldSpec { name, access, ty_name, size, align, type_tag });
                }
                IterKind::Concrete { shape: AggShape::Struct(adt_key), ref_mutbl, fields }
            }
            tc::CtorKind::Braces => {
                let head_spell = match adt_spelling(r, spellings, adt_key, false) {
                    Ok(spell) => spell,
                    Err(EnumRenderError::NoLibraryKey) => {
                        return IterKind::NotIterable("named struct has no library key for field spellings");
                    }
                    Err(EnumRenderError::NoSourceText) => {
                        return IterKind::NotIterable("named struct has no source text");
                    }
                    Err(EnumRenderError::HeadLowerFailed) => {
                        return IterKind::NotIterable("named struct head did not lower");
                    }
                    Err(_) => return IterKind::NotIterable("named struct field names could not be spelled"),
                };
                let mut fields: Covariant<'a, Vec<FieldSpec<'a>>> =
                    Covariant::new(Vec::with_capacity(adt_fields.len()), alloc);
                for f in adt_fields {
                    let Some(text) = head_spell.get(f.name) else {
                        return IterKind::NotIterable("named struct field name is unspelled");
                    };
                    let name = Covariant::new(String::from_str(text), alloc);
                    let access = Covariant::new(String::from_str(text), alloc);
                    let (ty_name, size, align, type_tag) = match need.describe(
                        r, store_tys, Some(f.ty), &mut args, Some(&|name| head_spell.get(name)), alloc,
                    ) {
                        Ok(meta) => meta,
                        Err(why) => return IterKind::NotIterable(why),
                    };
                    fields.push(FieldSpec { name, access, ty_name, size, align, type_tag });
                }
                IterKind::Concrete { shape: AggShape::Struct(adt_key), ref_mutbl, fields }
            }
        }
    }
}

/// Extracts the concrete field list of `ty` (peeling one `&` / `&mut` if present).
fn extract_fields<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    spellings: &mut InlineForSpellings,
    tys: PTys<'_>,
    ty: PTy,
    body_spell: &Spelling<'_>,
    alloc: Alloc<'a>,
) -> IterKind<'a> {
    let need = NeedMeta::default();
    match extract_fields_step(r, tys, ty, body_spell, need, None, alloc) {
        FieldStep::Done(res) => res,
        FieldStep::Adt { ref_mutbl, inner, adt_key, adt_arg_names, adt_arg_layouts, adt_arg_tags } => {
            let args = MetaArgsView { names: &adt_arg_names, layouts: adt_arg_layouts, tags: &adt_arg_tags };
            extract_adt_fields(r, spellings, ref_mutbl, inner, adt_key, args, need, alloc)
        }
    }
}

/// Checks that two concrete `zip_fields` iterables share the same aggregate shape and field list.
fn zip_fields_match(
    lhs_shape: AggShape,
    lhs_fields: &[FieldSpec<'_>],
    rhs_shape: AggShape,
    rhs_fields: &[FieldSpec<'_>],
) -> bool {
    if lhs_shape != rhs_shape || lhs_fields.len() != rhs_fields.len() {
        return false;
    }
    for (lf, rf) in lhs_fields.iter().zip(rhs_fields.iter()) {
        if lf.name.as_str() != rf.name.as_str() || lf.access.as_str() != rf.access.as_str() {
            return false;
        }
    }
    true
}

/// One byte-range replacement for an `inline for` expression inside an item's source text.
struct Rewrite<'a> {
    start: usize,
    end: usize,
    replacement: Covariant<'a, String>,
}

/// Appends one field access expression for a bound aggregate temporary (`binding_round_site`).
fn write_field_access(
    out: &mut String,
    binding: &str,
    round: usize,
    site_idx: usize,
    ref_mutbl: Option<Mutbl>,
    access: &str,
) using alloc: Alloc<'_> {
    match ref_mutbl {
        None => {
            format_into(out, format_args!("{binding}_{round}_{site_idx}.{access}"));
        }
        Some(Mutbl::Not) => {
            format_into(out, format_args!("&(*{binding}_{round}_{site_idx}).{access}"));
        }
        Some(Mutbl::Mut) => {
            format_into(out, format_args!("&mut (*{binding}_{round}_{site_idx}).{access}"));
        }
    }
}

/// Formats one unrolled `inline for` expansion into `out`.
fn render_unrolled<'a>(
    view: &blaze_zir::body::ZirBodyView<'_>,
    site: InlineForSite,
    ref_mutbl: Option<Mutbl>,
    fields: &[FieldSpec<'a>],
    round: usize,
    site_idx: usize,
    alloc: Alloc<'a>,
) -> Option<Covariant<'a, String>> {
    with alloc = alloc {
        let iter_src = view.text_at(view.expr_range(site.iter).ok()?).ok()?;
        let body_src = view.text_at(view.expr_range(site.body).ok()?).ok()?;
        let mut out = Covariant::new(String::new(), alloc);
        if fields.is_empty() {
            format_into(&mut out, format_args!("{{ let _ = ({iter_src}); }}"));
            return Some(out);
        }
        let two_tuple = match view.pat(site.pat).ok()? {
            blaze_zir::body::Pat::Tuple { elems, rest: None } if elems.len == 2 => {
                let ids = view.ids(elems).ok()?;
                let p0 = tc::PatId(*ids.first()?);
                let p1 = tc::PatId(*ids.get(1)?);
                let k_src = view.text_at(view.pat_range(p0).ok()?).ok()?;
                let v_src = view.text_at(view.pat_range(p1).ok()?).ok()?;
                Some((k_src, v_src))
            }
            Pat::Missing | Pat::Wild | Pat::Bind { .. } | Pat::Tuple { .. } | Pat::Record { .. }
            | Pat::Ref { .. } | Pat::Box(_) | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_)
            | Pat::TupleStruct { .. } | Pat::Struct { .. } | Pat::Or { .. } | Pat::Slice { .. }
            | Pat::Range { .. } | Pat::Rest | Pat::MacroCall { .. }
            | Pat::InferredVariant { .. } | Pat::Regex { .. } => None,
        };
        let pat_src = view.text_at(view.pat_range(site.pat).ok()?).ok()?;
        format_into(&mut out, format_args!("{{ let __blaze_inline_iter_{round}_{site_idx} = ({iter_src});"));
        for field in fields {
            match two_tuple {
                Some((k_src, v_src)) => {
                    format_into(
                        &mut out,
                        format_args!(
                            " {{ let {k_src}: &'static str = \"{}\"; let {v_src} = ",
                            field.name.as_str()
                        ),
                    );
                }
                None => {
                    format_into(&mut out, format_args!(" {{ let {pat_src} = "));
                }
            }
            write_field_access(
                &mut out,
                "__blaze_inline_iter",
                round,
                site_idx,
                ref_mutbl,
                field.access.as_str(),
            );
            format_into(&mut out, format_args!("; {body_src} }}"));
        }
        out.push_str(" }");
        Some(out)
    }
}

/// Binding form for `inline for pat in zip_fields(lhs, rhs) { body }`.
enum ZipPat<'s> {
    /// `(a, b)`
    Pair(&'s str, &'s str),
    /// `(name, a, b)`
    Named(&'s str, &'s str, &'s str),
}

/// Typed failure while parsing or rendering a `zip_fields(lhs, rhs)` unrolling site.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ZipRenderError {
    BadPat,
    ReadPatElems,
    SlicePat,
    SliceLhs,
    SliceRhs,
    SliceBody,
}

impl ZipRenderError {
    const fn message(self) -> &'static str {
        match self {
            ZipRenderError::BadPat => "zip_fields requires a `(a, b)` or `(name, a, b)` tuple pattern",
            ZipRenderError::ReadPatElems => "could not read zip_fields pattern elements",
            ZipRenderError::SlicePat => "could not slice zip_fields pattern",
            ZipRenderError::SliceLhs => "could not slice lhs source text for zip_fields expansion",
            ZipRenderError::SliceRhs => "could not slice rhs source text for zip_fields expansion",
            ZipRenderError::SliceBody => "could not slice body source text for zip_fields expansion",
        }
    }
}

/// Parses a `zip_fields` loop pattern as `(a, b)` or `(name, a, b)`.
fn parse_zip_pat<'v>(view: &blaze_zir::body::ZirBodyView<'v>, pat: tc::PatId) -> Result<ZipPat<'v>, ZipRenderError> {
    let Ok(blaze_zir::body::Pat::Tuple { elems, rest: None }) = view.pat(pat) else {
        return Err(ZipRenderError::BadPat);
    };
    let Ok(ids) = view.ids(elems) else {
        return Err(ZipRenderError::ReadPatElems);
    };
    match ids {
        [p0, p1] => {
            let a_src = view
                .pat_range(tc::PatId(*p0))
                .ok()
                .and_then(|r| view.text_at(r).ok())
                .ok_or(ZipRenderError::SlicePat)?;
            let b_src = view
                .pat_range(tc::PatId(*p1))
                .ok()
                .and_then(|r| view.text_at(r).ok())
                .ok_or(ZipRenderError::SlicePat)?;
            Ok(ZipPat::Pair(a_src, b_src))
        }
        [p0, p1, p2] => {
            let name_src = view
                .pat_range(tc::PatId(*p0))
                .ok()
                .and_then(|r| view.text_at(r).ok())
                .ok_or(ZipRenderError::SlicePat)?;
            let a_src = view
                .pat_range(tc::PatId(*p1))
                .ok()
                .and_then(|r| view.text_at(r).ok())
                .ok_or(ZipRenderError::SlicePat)?;
            let b_src = view
                .pat_range(tc::PatId(*p2))
                .ok()
                .and_then(|r| view.text_at(r).ok())
                .ok_or(ZipRenderError::SlicePat)?;
            Ok(ZipPat::Named(name_src, a_src, b_src))
        }
        [] | [_] | [_, _, _, _, ..] => Err(ZipRenderError::BadPat),
    }
}

/// Metadata or payload binding inside a record pattern over an enum value or `variants::<E>()`.
#[derive(Clone, Copy)]
enum EnumFieldKind {
    Name,
    Lower,
    Snake,
    Kebab,
    Screaming,
    Tag,
    Index,
    Payload,
    Value,
}

/// One record-pattern binding (`field: pat_src`) inside an enum `inline for`.
#[derive(Clone, Copy)]
struct EnumRecordBind<'s> {
    kind: EnumFieldKind,
    pat_src: &'s str,
}

/// Pattern shape for value-level `inline for pat in enum_val { body }`.
enum EnumValuePat<'s, 'a> {
    /// `inline for _ in enum_val` -> discards metadata and payload without moving fields.
    Wild,
    /// `inline for arm in enum_val` -> binds a typed variant descriptor record
    /// `{ name, lower, snake, index }` (plus `payload` when the body references `payload`).
    Descriptor(&'s str),
    /// `inline for (name, payload) in enum_val` / `(name, lower, payload)` /
    /// `(name, lower, snake, index, payload)` / `{ name, lower, snake, index, payload }`.
    Fields(Covariant<'a, Vec<EnumRecordBind<'s>>>),
}

/// Pattern shape for type-level `inline for pat in variants::<E>() { body }`.
enum VariantsPat<'s, 'a> {
    /// `inline for _ in variants::<E>()` -> runs body once per variant without requiring unit enum.
    Wild,
    /// `inline for v in variants::<E>()` -> binds a typed variant descriptor record
    /// `{ name, lower, snake, index, value }` on unit enums, or `{ name, lower, snake, index }`
    /// on payload enums (erroring if the body references `value`).
    Descriptor(&'s str),
    /// `inline for (name, v) in variants::<E>()` / `(name, lower, v)` /
    /// `(name, lower, snake, index, v)` / `{ name, lower, snake, index, value }`.
    Fields(Covariant<'a, Vec<EnumRecordBind<'s>>>),
}

/// Checks whether a pattern node is a plain wildcard `_` (so omitted payload/value slots avoid
/// moving non-Copy fields or requiring a fieldless enum).
fn pat_is_wild(view: &blaze_zir::body::ZirBodyView<'_>, pat: tc::PatId) -> bool {
    matches!(view.pat(pat), Ok(blaze_zir::body::Pat::Wild))
}

/// Slices a tuple pattern element's source text.
fn slice_pat_elem<'v>(
    view: &blaze_zir::body::ZirBodyView<'v>,
    id: u32,
) -> Result<(tc::PatId, &'v str), EnumRenderError> {
    let pid = tc::PatId(id);
    let src = view
        .pat_range(pid)
        .ok()
        .and_then(|r| view.text_at(r).ok())
        .ok_or(EnumRenderError::SliceTupleElem)?;
    Ok((pid, src))
}

/// Parses a `Pat::Record` for either value-level enum reflection (`allow_payload = true`) or
/// `variants::<E>()` (`allow_payload = false`).
fn parse_enum_record_pat<'v, 'a>(
    view: &blaze_zir::body::ZirBodyView<'v>,
    fields: blaze_zir::body::List,
    allow_payload: bool,
    alloc: Alloc<'a>,
) -> Result<Covariant<'a, Vec<EnumRecordBind<'v>>>, EnumRenderError> {
    with alloc = alloc {
        let rows = view.rows(fields).map_err(|_| EnumRenderError::ReadRecordPat)?;
        let mut binds: Covariant<'a, Vec<EnumRecordBind<'v>>> = Covariant::new(Vec::with_capacity(rows.len()), alloc);
        for &row in rows {
            let fp = blaze_zir::body::FieldPat::decode(row)
                .map_err(|_| EnumRenderError::DecodeRecordField)?;
            let field_name = view
                .name_text(fp.name)
                .map_err(|_| EnumRenderError::ReadRecordFieldName)?;
            let pat_range = view
                .pat_range(fp.pat)
                .map_err(|_| EnumRenderError::ReadRecordBindRange)?;
            let pat_src = view
                .text_at(pat_range)
                .map_err(|_| EnumRenderError::SliceRecordBind)?;
            let kind = match field_name {
                "name" => EnumFieldKind::Name,
                "lower" => EnumFieldKind::Lower,
                "snake" => EnumFieldKind::Snake,
                "kebab" => EnumFieldKind::Kebab,
                "screaming" => EnumFieldKind::Screaming,
                "tag" => EnumFieldKind::Tag,
                "index" => EnumFieldKind::Index,
                "payload" if allow_payload => EnumFieldKind::Payload,
                "value" if !allow_payload => EnumFieldKind::Value,
                _ if allow_payload => return Err(EnumRenderError::BadEnumRecordField),
                _ => return Err(EnumRenderError::BadVariantsRecordField),
            };
            if matches!(kind, EnumFieldKind::Payload | EnumFieldKind::Value) && pat_is_wild(view, fp.pat) {
                continue;
            }
            binds.push(EnumRecordBind { kind, pat_src });
        }
        Ok(binds)
    }
}

/// Converts a 2-, 3-, or 5-element tuple pattern `(name, last)`, `(name, lower, last)`, or
/// `(name, lower, snake, index, last)` into `EnumRecordBind` entries, omitting wildcard `_`
/// payload/value slots so non-Copy or payload enums work cleanly without `#![blaze::records]`.
fn parse_enum_tuple_pat<'v, 'a>(
    view: &blaze_zir::body::ZirBodyView<'v>,
    ids: &[u32],
    last_kind: EnumFieldKind,
    alloc: Alloc<'a>,
) -> Result<Option<Covariant<'a, Vec<EnumRecordBind<'v>>>>, EnumRenderError> {
    with alloc = alloc {
        let spec: &[EnumFieldKind] = match ids.len() {
            2 => &[EnumFieldKind::Name, last_kind],
            3 => &[EnumFieldKind::Name, EnumFieldKind::Lower, last_kind],
            5 => &[
                EnumFieldKind::Name,
                EnumFieldKind::Lower,
                EnumFieldKind::Snake,
                EnumFieldKind::Index,
                last_kind,
            ],
            _ => return Ok(None),
        };
        let mut binds: Covariant<'a, Vec<EnumRecordBind<'v>>> = Covariant::new(Vec::with_capacity(ids.len()), alloc);
        for (&id, &kind) in ids.iter().zip(spec.iter()) {
            let (pid, pat_src) = slice_pat_elem(view, id)?;
            if matches!(kind, EnumFieldKind::Payload | EnumFieldKind::Value) && pat_is_wild(view, pid) {
                continue;
            }
            binds.push(EnumRecordBind { kind, pat_src });
        }
        Ok(Some(binds))
    }
}

/// Parses the loop pattern of a value-level `inline for pat in enum_val { body }`.
fn parse_enum_value_pat<'v, 'a>(
    view: &blaze_zir::body::ZirBodyView<'v>,
    pat: tc::PatId,
    alloc: Alloc<'a>,
) -> Result<EnumValuePat<'v, 'a>, EnumRenderError> {
    match view.pat(pat).map_err(|_| EnumRenderError::ReadEnumPat)? {
        blaze_zir::body::Pat::Wild => Ok(EnumValuePat::Wild),
        blaze_zir::body::Pat::Tuple { elems, rest: None } => {
            let ids = view.ids(elems).map_err(|_| EnumRenderError::ReadTupleElems)?;
            if let Some(binds) = parse_enum_tuple_pat(view, ids, EnumFieldKind::Payload, alloc)? {
                return Ok(EnumValuePat::Fields(binds));
            }
            let pat_src = view
                .pat_range(pat)
                .ok()
                .and_then(|r| view.text_at(r).ok())
                .ok_or(EnumRenderError::SlicePat)?;
            Ok(EnumValuePat::Descriptor(pat_src))
        }
        blaze_zir::body::Pat::Record { fields, .. } => {
            Ok(EnumValuePat::Fields(parse_enum_record_pat(view, fields, true, alloc)?))
        }
        Pat::Missing | Pat::Bind { .. } | Pat::Tuple { rest: Some(_), .. }
        | Pat::Ref { .. } | Pat::Box(_) | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_)
        | Pat::TupleStruct { .. } | Pat::Struct { .. } | Pat::Or { .. } | Pat::Slice { .. }
        | Pat::Range { .. } | Pat::Rest | Pat::MacroCall { .. }
        | Pat::InferredVariant { .. } | Pat::Regex { .. } => {
            let pat_src = view
                .pat_range(pat)
                .ok()
                .and_then(|r| view.text_at(r).ok())
                .ok_or(EnumRenderError::SlicePat)?;
            Ok(EnumValuePat::Descriptor(pat_src))
        }
    }
}

/// Parses the loop pattern of `inline for pat in variants::<E>() { body }`.
fn parse_variants_pat<'v, 'a>(
    view: &blaze_zir::body::ZirBodyView<'v>,
    pat: tc::PatId,
    alloc: Alloc<'a>,
) -> Result<VariantsPat<'v, 'a>, EnumRenderError> {
    match view.pat(pat).map_err(|_| EnumRenderError::ReadEnumPat)? {
        blaze_zir::body::Pat::Wild => Ok(VariantsPat::Wild),
        blaze_zir::body::Pat::Tuple { elems, rest: None } => {
            let ids = view.ids(elems).map_err(|_| EnumRenderError::ReadTupleElems)?;
            if let Some(binds) = parse_enum_tuple_pat(view, ids, EnumFieldKind::Value, alloc)? {
                return Ok(VariantsPat::Fields(binds));
            }
            let pat_src = view
                .pat_range(pat)
                .ok()
                .and_then(|r| view.text_at(r).ok())
                .ok_or(EnumRenderError::SlicePat)?;
            Ok(VariantsPat::Descriptor(pat_src))
        }
        blaze_zir::body::Pat::Record { fields, .. } => {
            Ok(VariantsPat::Fields(parse_enum_record_pat(view, fields, false, alloc)?))
        }
        Pat::Missing | Pat::Bind { .. } | Pat::Tuple { rest: Some(_), .. }
        | Pat::Ref { .. } | Pat::Box(_) | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_)
        | Pat::TupleStruct { .. } | Pat::Struct { .. } | Pat::Or { .. } | Pat::Slice { .. }
        | Pat::Range { .. } | Pat::Rest | Pat::MacroCall { .. }
        | Pat::InferredVariant { .. } | Pat::Regex { .. } => {
            let pat_src = view
                .pat_range(pat)
                .ok()
                .and_then(|r| view.text_at(r).ok())
                .ok_or(EnumRenderError::SlicePat)?;
            Ok(VariantsPat::Descriptor(pat_src))
        }
    }
}

/// Emits one metadata binding (`name` / `lower` / `snake` / `kebab` / `screaming` / `tag` /
/// `index`) for `variant` at `idx`.
fn write_enum_meta_binding(
    out: &mut String,
    kind: EnumFieldKind,
    pat_src: &str,
    raw_variant_name: &str,
    tag: Option<&str>,
    idx: usize,
) using alloc: Alloc<'_> {
    let disp = display_variant_name(raw_variant_name);
    match kind {
        EnumFieldKind::Name => {
            format_into(out, format_args!("let {pat_src}: &'static str = \"{disp}\"; "));
        }
        EnumFieldKind::Lower => {
            format_into(out, format_args!("let {pat_src}: &'static str = \""));
            write_ascii_lower(out, disp);
            out.push_str("\"; ");
        }
        EnumFieldKind::Snake => {
            format_into(out, format_args!("let {pat_src}: &'static str = \""));
            write_snake_case(out, disp);
            out.push_str("\"; ");
        }
        EnumFieldKind::Kebab => {
            format_into(out, format_args!("let {pat_src}: &'static str = \""));
            write_kebab_case(out, disp);
            out.push_str("\"; ");
        }
        EnumFieldKind::Screaming => {
            format_into(out, format_args!("let {pat_src}: &'static str = \""));
            write_screaming_case(out, disp);
            out.push_str("\"; ");
        }
        EnumFieldKind::Tag => {
            format_into(out, format_args!("let {pat_src}: &'static str = \""));
            write_rust_str_escaped(out, tag.unwrap_or(disp));
            out.push_str("\"; ");
        }
        EnumFieldKind::Index => {
            format_into(out, format_args!("let {pat_src}: usize = {idx}usize; "));
        }
        EnumFieldKind::Payload | EnumFieldKind::Value => {}
    }
}

/// Emits the metadata fields `name`, `lower`, `snake`, `kebab`, `screaming`, `tag`, and `index`
/// inside a typed variant descriptor record literal.
fn write_descriptor_meta_fields(
    out: &mut String,
    raw_variant_name: &str,
    tag: Option<&str>,
    idx: usize,
) using alloc: Alloc<'_> {
    let disp = display_variant_name(raw_variant_name);
    format_into(out, format_args!("name: \"{disp}\", lower: \""));
    write_ascii_lower(out, disp);
    out.push_str("\", snake: \"");
    write_snake_case(out, disp);
    out.push_str("\", kebab: \"");
    write_kebab_case(out, disp);
    out.push_str("\", screaming: \"");
    write_screaming_case(out, disp);
    out.push_str("\", tag: \"");
    write_rust_str_escaped(out, tag.unwrap_or(disp));
    format_into(out, format_args!("\", index: {idx}usize"));
}

/// Emits the payload aggregate expression for `variant` whose destructured fields are bound as
/// `__blaze_ef_{round}_{site_idx}_{i}`.
fn write_enum_payload_expr(
    out: &mut String,
    variant: &EnumVariantSpec<'_>,
    round: usize,
    site_idx: usize,
) using alloc: Alloc<'_> {
    match variant.ctor {
        tc::CtorKind::Unit => out.push_str("()"),
        tc::CtorKind::Tuple => match variant.fields.len() {
            0 => out.push_str("()"),
            1 => {
                format_into(out, format_args!("(__blaze_ef_{round}_{site_idx}_0,)"));
            }
            n => {
                out.push('(');
                for i in 0..n {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    format_into(out, format_args!("__blaze_ef_{round}_{site_idx}_{i}"));
                }
                out.push(')');
            }
        },
        tc::CtorKind::Braces => {
            if variant.fields.is_empty() {
                out.push_str("()");
            } else {
                out.push_str("{ ");
                for (i, fname) in variant.fields.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    format_into(out, format_args!("{}: __blaze_ef_{round}_{site_idx}_{i}", fname.as_str()));
                }
                out.push_str(" }");
            }
        }
    }
}

/// Formats one value-level `inline for pat in enum_val { body }` into an exhaustive `match`.
fn render_enum_unrolled<'a>(
    view: &blaze_zir::body::ZirBodyView<'_>,
    site: InlineForSite,
    prefix: &EnumPrefix<'_>,
    variants: &[EnumVariantSpec<'a>],
    round: usize,
    site_idx: usize,
    alloc: Alloc<'a>,
) -> Result<Covariant<'a, String>, EnumRenderError> {
    with alloc = alloc {
        let pat = parse_enum_value_pat(view, site.pat, alloc)?;
        let iter_src = view
            .expr_range(site.iter)
            .ok()
            .and_then(|r| view.text_at(r).ok())
            .ok_or(EnumRenderError::SliceIter)?;
        let body_src = view
            .expr_range(site.body)
            .ok()
            .and_then(|r| view.text_at(r).ok())
            .ok_or(EnumRenderError::SliceBody)?;
        let needs_payload = match &pat {
            EnumValuePat::Wild => false,
            EnumValuePat::Descriptor(_) => mentions_ident(body_src, "payload"),
            EnumValuePat::Fields(binds) => binds.iter().any(|b| matches!(b.kind, EnumFieldKind::Payload)),
        };
        let mut out = Covariant::new(String::new(), alloc);
        format_into(
            &mut out,
            format_args!(
                "{{ let __blaze_inline_iter_{round}_{site_idx} = ({iter_src}); match __blaze_inline_iter_{round}_{site_idx} {{"
            ),
        );
        for (v_idx, variant) in variants.iter().enumerate() {
            out.push(' ');
            prefix.write_variant(&mut out, variant.name.as_str());
            match variant.ctor {
                tc::CtorKind::Unit => {}
                tc::CtorKind::Tuple => {
                    if !needs_payload {
                        out.push_str("(..)");
                    } else {
                        out.push('(');
                        for i in 0..variant.fields.len() {
                            if i > 0 {
                                out.push_str(", ");
                            }
                            format_into(&mut out, format_args!("__blaze_ef_{round}_{site_idx}_{i}"));
                        }
                        out.push(')');
                    }
                }
                tc::CtorKind::Braces => {
                    if !needs_payload {
                        out.push_str(" { .. }");
                    } else {
                        out.push_str(" { ");
                        for (i, fname) in variant.fields.iter().enumerate() {
                            if i > 0 {
                                out.push_str(", ");
                            }
                            format_into(&mut out, format_args!("{}: __blaze_ef_{round}_{site_idx}_{i}", fname.as_str()));
                        }
                        out.push_str(" }");
                    }
                }
            }
            out.push_str(" => { ");
            match &pat {
                EnumValuePat::Wild => {}
                EnumValuePat::Descriptor(pat_src) => {
                    format_into(&mut out, format_args!("let {pat_src} = {{ "));
                    write_descriptor_meta_fields(&mut out, variant.name.as_str(), variant.tag.as_ref().map(|tag| tag.as_str()), v_idx);
                    if needs_payload {
                        out.push_str(", payload: ");
                        write_enum_payload_expr(&mut out, variant, round, site_idx);
                    }
                    out.push_str(" }; ");
                }
                EnumValuePat::Fields(binds) => {
                    for b in binds.iter() {
                        if matches!(b.kind, EnumFieldKind::Payload) {
                            format_into(&mut out, format_args!("let {} = ", b.pat_src));
                            write_enum_payload_expr(&mut out, variant, round, site_idx);
                            out.push_str("; ");
                        } else {
                            write_enum_meta_binding(
                                &mut out,
                                b.kind,
                                b.pat_src,
                                variant.name.as_str(),
                                variant.tag.as_ref().map(|tag| tag.as_str()),
                                v_idx,
                            );
                        }
                    }
                }
            }
            format_into(&mut out, format_args!("{body_src} }}"));
        }
        out.push_str(" } }");
        Ok(out)
    }
}

/// Formats one type-level `inline for pat in variants::<E>() { body }` into straight-line blocks.
fn render_variants_unrolled<'a>(
    view: &blaze_zir::body::ZirBodyView<'_>,
    site: InlineForSite,
    ty_arg: blaze_zir::body::TypeId,
    variants: &[EnumVariantSpec<'a>],
    alloc: Alloc<'a>,
) -> Result<Covariant<'a, String>, EnumRenderError> {
    with alloc = alloc {
        let pat = parse_variants_pat(view, site.pat, alloc)?;
        let ty_src = view
            .type_range(ty_arg)
            .ok()
            .and_then(|r| view.text_at(r).ok())
            .ok_or(EnumRenderError::SliceTyArg)?;
        let body_src = view
            .expr_range(site.body)
            .ok()
            .and_then(|r| view.text_at(r).ok())
            .ok_or(EnumRenderError::SliceBody)?;
        let is_unit = variants.iter().all(|v| v.ctor == tc::CtorKind::Unit);
        let needs_value = match &pat {
            VariantsPat::Wild => false,
            VariantsPat::Descriptor(_) => mentions_ident(body_src, "value"),
            VariantsPat::Fields(binds) => binds.iter().any(|b| matches!(b.kind, EnumFieldKind::Value)),
        };
        if needs_value && !is_unit {
            return Err(EnumRenderError::VariantsValueNeedsUnitEnum);
        }
        let mut out = Covariant::new(String::new(), alloc);
        if variants.is_empty() {
            out.push_str("{}");
            return Ok(out);
        }
        out.push('{');
        for (v_idx, variant) in variants.iter().enumerate() {
            out.push_str(" { ");
            match &pat {
                VariantsPat::Wild => {}
                VariantsPat::Descriptor(pat_src) => {
                    format_into(&mut out, format_args!("let {pat_src} = {{ "));
                    write_descriptor_meta_fields(&mut out, variant.name.as_str(), variant.tag.as_ref().map(|tag| tag.as_str()), v_idx);
                    if is_unit {
                        format_into(&mut out, format_args!(", value: <{ty_src}>::"));
                        write_rust_ident(&mut out, variant.name.as_str());
                    }
                    out.push_str(" }; ");
                }
                VariantsPat::Fields(binds) => {
                    for b in binds.iter() {
                        if matches!(b.kind, EnumFieldKind::Value) {
                            format_into(&mut out, format_args!("let {} = <{ty_src}>::", b.pat_src));
                            write_rust_ident(&mut out, variant.name.as_str());
                            out.push_str("; ");
                        } else {
                            write_enum_meta_binding(
                                &mut out,
                                b.kind,
                                b.pat_src,
                                variant.name.as_str(),
                                variant.tag.as_ref().map(|tag| tag.as_str()),
                                v_idx,
                            );
                        }
                    }
                }
            }
            format_into(&mut out, format_args!("{body_src} }}"));
        }
        out.push_str(" }");
        Ok(out)
    }
}

/// Which field metadata slot a `fields::<T>()` / `fields_of::<T>()` pattern binds.
#[derive(Clone, Copy, PartialEq, Eq)]
enum TypeFieldKind {
    Name,
    Index,
    Offset,
    Size,
    Align,
    TyName,
    TypeTag,
}

impl TypeFieldKind {
    fn of(name: &str) -> Option<Self> {
        Some(match name.strip_prefix("r#").unwrap_or(name) {
            "name" => Self::Name,
            "index" => Self::Index,
            "offset" => Self::Offset,
            "size" => Self::Size,
            "align" => Self::Align,
            "ty_name" => Self::TyName,
            "type_tag" => Self::TypeTag,
            _ => return None,
        })
    }
}

/// One parsed binding from a `fields::<T>()` / `fields_of::<T>()` pattern.
struct TypeFieldBind<'v> {
    kind: TypeFieldKind,
    pat_src: &'v str,
}

/// Parsed loop pattern of `for const pat in fields_of::<T>() { body }` /
/// `inline for pat in fields::<T>() { body }`.
enum FieldsMetaPat<'v, 'a> {
    Wild,
    Descriptor { pat_src: &'v str, bound_pat: Option<tc::PatId> },
    Fields(Covariant<'a, Vec<TypeFieldBind<'v>>>),
}

#[derive(Debug)]
enum FieldsMetaError {
    ReadPattern(blaze_zir::body::BadRow),
    PatternRange(blaze_zir::body::BadRow),
    PatternText(blaze_zir::body::TextAt),
    RecordRows(blaze_zir::body::BadRow),
    DecodeField(blaze_zir::body::BadRow),
    FieldName(blaze_zir::body::TextAt),
    BindingRange(blaze_zir::body::BadRow),
    BindingText(blaze_zir::body::TextAt),
    UnknownField,
    TupleElements(blaze_zir::body::BadRow),
    TupleElement(EnumRenderError),
    BodyRange(blaze_zir::body::BadRow),
    BodySite(blaze_zir::body::TextAt),
    BodyText(blaze_zir::body::TextAt),
}

impl FieldsMetaError {
    const fn message(&self) -> &'static str {
        match self {
            Self::ReadPattern(_) => "could not read `fields_of::<T>()` pattern",
            Self::PatternRange(_) | Self::PatternText(_) => "could not slice `fields_of::<T>()` pattern",
            Self::RecordRows(_) => "could not read record pattern in `fields_of::<T>()`",
            Self::DecodeField(_) => "could not decode field pattern in `fields_of::<T>()`",
            Self::FieldName(_) => "could not read field pattern name in `fields_of::<T>()`",
            Self::BindingRange(_) => "could not read field binding range in `fields_of::<T>()`",
            Self::BindingText(_) => "could not slice field binding in `fields_of::<T>()`",
            Self::UnknownField => "`fields_of::<T>()` record patterns only support `name`, `index`, `offset`, `size`, `align`, `ty_name`, and `type_tag`",
            Self::TupleElements(_) => "could not read tuple pattern in `fields_of::<T>()`",
            Self::TupleElement(_) => "could not slice tuple element in `fields_of::<T>()` pattern",
            Self::BodyRange(_) => "could not read body range of `for const .. in fields_of::<T>()`",
            Self::BodySite(_) => "could not resolve body site of `for const .. in fields_of::<T>()`",
            Self::BodyText(_) => "could not slice body of `for const .. in fields_of::<T>()`",
        }
    }
}

/// Parses the loop pattern of `for const pat in fields_of::<T>() { body }` /
/// `inline for pat in fields::<T>() { body }`.
fn parse_fields_meta_pat<'v, 'a>(
    view: &blaze_zir::body::ZirBodyView<'v>,
    pat: tc::PatId,
    alloc: Alloc<'a>,
) -> Result<FieldsMetaPat<'v, 'a>, FieldsMetaError> {
    with alloc = alloc {
        let pattern_text = || {
            let range = view.pat_range(pat).map_err(FieldsMetaError::PatternRange)?;
            view.text_at(range).map_err(FieldsMetaError::PatternText)
        };
        match view.pat(pat).map_err(FieldsMetaError::ReadPattern)? {
            blaze_zir::body::Pat::Wild => Ok(FieldsMetaPat::Wild),
            blaze_zir::body::Pat::Bind { .. } => {
                let pat_src = pattern_text()?;
                Ok(FieldsMetaPat::Descriptor { pat_src, bound_pat: Some(pat) })
            }
            blaze_zir::body::Pat::Record { fields, .. } => {
                let rows = view.rows(fields).map_err(FieldsMetaError::RecordRows)?;
                let mut binds: Covariant<'a, Vec<TypeFieldBind<'v>>> = Covariant::new(Vec::with_capacity(rows.len()), alloc);
                for &row in rows {
                    let fp = blaze_zir::body::FieldPat::decode(row)
                        .map_err(FieldsMetaError::DecodeField)?;
                    let field_key = view
                        .name_text(fp.name)
                        .map_err(FieldsMetaError::FieldName)?;
                    let pat_range = view
                        .pat_range(fp.pat)
                        .map_err(FieldsMetaError::BindingRange)?;
                    let pat_src = view
                        .text_at(pat_range)
                        .map_err(FieldsMetaError::BindingText)?;
                    let kind = TypeFieldKind::of(field_key).ok_or(FieldsMetaError::UnknownField)?;
                    if !pat_is_wild(view, fp.pat) {
                        binds.push(TypeFieldBind { kind, pat_src });
                    }
                }
                Ok(FieldsMetaPat::Fields(binds))
            }
            blaze_zir::body::Pat::Tuple { elems, rest: None } => {
                let ids = view.ids(elems).map_err(FieldsMetaError::TupleElements)?;
                let spec: &[TypeFieldKind] = match ids.len() {
                    2 => &[TypeFieldKind::Name, TypeFieldKind::Offset],
                    3 => &[TypeFieldKind::Name, TypeFieldKind::Index, TypeFieldKind::Offset],
                    4 => &[TypeFieldKind::Name, TypeFieldKind::Index, TypeFieldKind::Offset, TypeFieldKind::TyName],
                    _ => {
                        let pat_src = pattern_text()?;
                        return Ok(FieldsMetaPat::Descriptor { pat_src, bound_pat: None });
                    }
                };
                let mut binds: Covariant<'a, Vec<TypeFieldBind<'v>>> = Covariant::new(Vec::with_capacity(ids.len()), alloc);
                for (&id, &kind) in ids.iter().zip(spec.iter()) {
                    let (_, pat_src) = slice_pat_elem(view, id)
                        .map_err(FieldsMetaError::TupleElement)?;
                    if !pat_is_wild(view, tc::PatId(id)) {
                        binds.push(TypeFieldBind { kind, pat_src });
                    }
                }
                Ok(FieldsMetaPat::Fields(binds))
            }
            Pat::Missing | Pat::Tuple { rest: Some(_), .. }
            | Pat::Ref { .. } | Pat::Box(_) | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_)
            | Pat::TupleStruct { .. } | Pat::Struct { .. } | Pat::Or { .. } | Pat::Slice { .. }
            | Pat::Range { .. } | Pat::Rest | Pat::MacroCall { .. }
            | Pat::InferredVariant { .. } | Pat::Regex { .. } => {
                let pat_src = pattern_text()?;
                Ok(FieldsMetaPat::Descriptor { pat_src, bound_pat: None })
            }
        }
    }
}

fn refers_to_pat(view: &blaze_zir::body::ZirBodyView<'_>, mut expr: tc::ExprId, expected: tc::PatId) -> bool {
    loop {
        let Ok(node) = view.expr(expr) else { return false };
        if let blaze_zir::body::Expr::Paren(inner) = node {
            expr = inner;
        } else {
            return matches!(node, blaze_zir::body::Expr::Local { pat, .. } if pat == expected);
        }
    }
}

/// A descriptor that escapes a projection or a reflected access can be observed through
/// another binding, a call, or a destructuring pattern. Keep all its metadata in that case.
/// For direct uses, also collect the suffix spans that need rewriting to concrete fields.
fn descriptor_uses<'a>(
    view: &blaze_zir::body::ZirBodyView<'_>,
    body_sr: blaze_zir::body::Range,
    bound_pat: tc::PatId,
    alloc: Alloc<'a>,
) -> (NeedMeta, Covariant<'a, Vec<(usize, usize)>>) {
    with alloc = alloc {
        let mut spans: Covariant<'a, Vec<(usize, usize)>> = Covariant::new(Vec::new(), alloc);
        let mut need = NeedMeta::default();
        let mut uses = 0;
        let mut direct_uses = 0;
        for raw_id in 0..view.exprs.len() {
            let Ok(id_u32) = u32::try_from(raw_id) else { break };
            let expr_id = tc::ExprId(id_u32);
            let Ok(node) = view.expr(expr_id) else { continue };
            if let blaze_zir::body::Expr::Local { pat, .. } = node {
                if pat == bound_pat {
                    uses += 1;
                }
                continue;
            }
            if let blaze_zir::body::Expr::Field { base, name } = node {
                if refers_to_pat(view, base, bound_pat) {
                    if let Ok(text) = view.name_text(name) {
                        if let Some(kind) = TypeFieldKind::of(text) {
                            need.add(kind);
                            direct_uses += 1;
                        }
                    }
                }
                continue;
            }
            let blaze_zir::body::Expr::ReflectedField { base, field } = node else {
                continue;
            };
            if !refers_to_pat(view, field, bound_pat) {
                continue;
            }
            let Ok(expr_sr) = view.expr_range(expr_id).ok().and_then(|r| view.site(r).ok()).ok_or(()) else {
                continue;
            };
            let Ok(base_sr) = view.expr_range(base).ok().and_then(|r| view.site(r).ok()).ok_or(()) else {
                continue;
            };
            if expr_sr.start >= body_sr.start
                && expr_sr.end <= body_sr.end
                && base_sr.end >= body_sr.start
                && base_sr.end <= expr_sr.end
            {
                direct_uses += 1;
                let rel_start = usize::try_from(base_sr.end - body_sr.start).unwrap_or(0);
                let rel_end = usize::try_from(expr_sr.end - body_sr.start).unwrap_or(0);
                spans.push((rel_start, rel_end));
            }
        }
        spans.sort_unstable_by_key(|&(s, _)| s);
        if uses != direct_uses {
            need = NeedMeta::ALL;
        }
        (need, spans)
    }
}

/// Appends `body_src` to `out`, rewriting every recorded `.[f]` suffix span to direct field access
/// `.access` (inserting a space before `.` if a tuple index immediately follows a digit so
/// `x.0.[f]` -> `x.0 .1` never fuses into a float literal).
fn write_body_with_reflected_fields(
    out: &mut String,
    body_src: &str,
    reflected_spans: &[(usize, usize)],
    access: &str,
) using alloc: Alloc<'_> {
    if reflected_spans.is_empty() {
        out.push_str(body_src);
        return;
    }
    let is_tuple_index = access.as_bytes().first().is_some_and(u8::is_ascii_digit);
    let mut cursor = 0usize;
    for &(rel_start, rel_end) in reflected_spans {
        if rel_start < cursor || rel_start > rel_end || rel_end > body_src.len() {
            continue;
        }
        if let Some(prefix) = body_src.get(cursor..rel_start) {
            out.push_str(prefix);
        }
        if is_tuple_index
            && body_src
                .get(..rel_start)
                .and_then(|s| s.as_bytes().last())
                .is_some_and(u8::is_ascii_digit)
        {
            out.push(' ');
        }
        out.push('.');
        write_field_accessor(out, access);
        cursor = rel_end;
    }
    if let Some(tail) = body_src.get(cursor..) {
        out.push_str(tail);
    }
}

/// Pushes the decimal representation of `n` onto `out` without `core::fmt`.
fn push_u64_decimal(out: &mut String, mut n: u64) using alloc: Alloc<'_> {
    if n == 0 {
        out.push('0');
        return;
    }
    let mut digits = [0u8; 20];
    let mut len = 0usize;
    while n != 0 {
        let d = blaze_own::blaze_int::Cast::<u64, u8>::truncate(n % 10);
        if let Some(slot) = digits.get_mut(len) {
            *slot = b'0' + d;
            len += 1;
        }
        n /= 10;
    }
    let mut i = len;
    while i > 0 {
        i -= 1;
        if let Some(&b) = digits.get(i) {
            out.push(char::from(b));
        }
    }
}

/// Formats one type-level `for const pat in fields_of::<T>() { body }` /
/// `inline for pat in fields::<T>() { body }` into straight-line blocks binding
/// `{ name, index, offset, ty_name }` (using `builtin # offset_of(T, field)`) and rewriting
/// `x.[f]` (including `&x.[f]`, `&mut x.[f]`, `x.[f] = ...`, `x.0.[f]`) to direct field access
/// `x.<field>`.
struct FieldsMetaSite<'v, 'a> {
    pat: FieldsMetaPat<'v, 'a>,
    need: NeedMeta,
    body_src: &'v str,
    reflected_spans: Covariant<'a, Vec<(usize, usize)>>,
}

fn fields_meta_site<'v, 'a>(
    view: &blaze_zir::body::ZirBodyView<'v>,
    site: InlineForSite,
    alloc: Alloc<'a>,
) -> Result<FieldsMetaSite<'v, 'a>, FieldsMetaError> {
    let pat = parse_fields_meta_pat(view, site.pat, alloc)?;
    let body_br = view.expr_range(site.body)
        .map_err(FieldsMetaError::BodyRange)?;
    let body_sr = view.site(body_br)
        .map_err(FieldsMetaError::BodySite)?;
    let body_src = view.text_at(body_br)
        .map_err(FieldsMetaError::BodyText)?;
    let (need, reflected_spans) = match &pat {
        FieldsMetaPat::Descriptor { bound_pat: Some(bound_pat), .. } => {
            let (mut need, spans) = descriptor_uses(view, body_sr, *bound_pat, alloc);
            if matches!(view.pat(*bound_pat), Ok(blaze_zir::body::Pat::Bind { sub: Some(_), .. })) {
                need = NeedMeta::ALL;
            }
            (need, spans)
        }
        FieldsMetaPat::Wild => (NeedMeta::default(), Covariant::new(Vec::new(), alloc)),
        FieldsMetaPat::Descriptor { bound_pat: None, .. } => {
            (NeedMeta::ALL, Covariant::new(Vec::new(), alloc))
        }
        FieldsMetaPat::Fields(binds) => {
            let mut need = NeedMeta::default();
            for bind in binds.iter() {
                need.add(bind.kind);
            }
            (need, Covariant::new(Vec::new(), alloc))
        }
    };
    Ok(FieldsMetaSite { pat, need, body_src, reflected_spans })
}

fn render_fields_unrolled<'a>(
    view: &blaze_zir::body::ZirBodyView<'_>,
    meta: &FieldsMetaSite<'_, 'a>,
    ty_arg: blaze_zir::body::TypeId,
    fields: &[FieldSpec<'a>],
    alloc: Alloc<'a>,
) -> Result<Covariant<'a, String>, &'static str> {
    with alloc = alloc {
        let ty_src = view
            .type_range(ty_arg)
            .ok()
            .and_then(|r| view.text_at(r).ok())
            .ok_or("could not slice type argument of `fields_of::<T>()`")?;
        let mut out = Covariant::new(String::new(), alloc);
        if fields.is_empty() {
            out.push_str("{}");
            return Ok(out);
        }
        out.push('{');
        for (idx, field) in fields.iter().enumerate() {
            out.push_str(" { ");
            match &meta.pat {
                FieldsMetaPat::Wild => {}
                FieldsMetaPat::Descriptor { pat_src, .. } => {
                    format_into(&mut out, format_args!("let {pat_src} = {{ name: \""));
                    write_str_lit_escaped(&mut out, field.name.as_str());
                    format_into(&mut out, format_args!("\", index: {idx}usize, offset: "));
                    if meta.need.offset {
                        format_into(&mut out, format_args!("builtin # offset_of({ty_src}, "));
                        write_field_accessor(&mut out, field.access.as_str());
                        out.push(')');
                    } else {
                        out.push_str("0usize");
                    }
                    out.push_str(", size: ");
                    push_u64_decimal(&mut out, field.size);
                    out.push_str("usize, align: ");
                    push_u64_decimal(&mut out, field.align);
                    out.push_str("usize, ty_name: \"");
                    write_str_lit_escaped(&mut out, field.ty_name.as_str());
                    out.push_str("\", type_tag: \"");
                    write_str_lit_escaped(&mut out, field.type_tag);
                    out.push_str("\" }; ");
                }
                FieldsMetaPat::Fields(binds) => {
                    for b in binds.iter() {
                        match b.kind {
                            TypeFieldKind::Name => {
                                format_into(&mut out, format_args!("let {}: &'static str = \"", b.pat_src));
                                write_str_lit_escaped(&mut out, field.name.as_str());
                                out.push_str("\"; ");
                            }
                            TypeFieldKind::Index => {
                                format_into(&mut out, format_args!("let {}: usize = {idx}usize; ", b.pat_src));
                            }
                            TypeFieldKind::Offset => {
                                format_into(&mut out, format_args!("let {}: usize = builtin # offset_of({ty_src}, ", b.pat_src));
                                write_field_accessor(&mut out, field.access.as_str());
                                out.push_str("); ");
                            }
                            TypeFieldKind::Size => {
                                out.push_str("let ");
                                out.push_str(b.pat_src);
                                out.push_str(": usize = ");
                                push_u64_decimal(&mut out, field.size);
                                out.push_str("usize; ");
                            }
                            TypeFieldKind::Align => {
                                out.push_str("let ");
                                out.push_str(b.pat_src);
                                out.push_str(": usize = ");
                                push_u64_decimal(&mut out, field.align);
                                out.push_str("usize; ");
                            }
                            TypeFieldKind::TyName => {
                                format_into(&mut out, format_args!("let {}: &'static str = \"", b.pat_src));
                                write_str_lit_escaped(&mut out, field.ty_name.as_str());
                                out.push_str("\"; ");
                            }
                            TypeFieldKind::TypeTag => {
                                out.push_str("let ");
                                out.push_str(b.pat_src);
                                out.push_str(": &'static str = \"");
                                write_str_lit_escaped(&mut out, field.type_tag);
                                out.push_str("\"; ");
                            }
                        }
                    }
                }
            }
            write_body_with_reflected_fields(&mut out, meta.body_src, &meta.reflected_spans, field.access.as_str());
            out.push_str(" }");
        }
        out.push_str(" }");
        Ok(out)
    }
}

/// Formats one unrolled `inline for pat in zip_fields(lhs, rhs) { body }` expansion into `out`.
fn render_zip_unrolled<'a>(
    view: &blaze_zir::body::ZirBodyView<'_>,
    site: InlineForSite,
    lhs: tc::ExprId,
    rhs: tc::ExprId,
    lhs_mutbl: Option<Mutbl>,
    rhs_mutbl: Option<Mutbl>,
    fields: &[FieldSpec<'a>],
    round: usize,
    site_idx: usize,
    alloc: Alloc<'a>,
) -> Result<Covariant<'a, String>, ZipRenderError> {
    with alloc = alloc {
        let zip_pat = parse_zip_pat(view, site.pat)?;
        let lhs_src = view
            .expr_range(lhs)
            .ok()
            .and_then(|r| view.text_at(r).ok())
            .ok_or(ZipRenderError::SliceLhs)?;
        let rhs_src = view
            .expr_range(rhs)
            .ok()
            .and_then(|r| view.text_at(r).ok())
            .ok_or(ZipRenderError::SliceRhs)?;
        let body_src = view
            .expr_range(site.body)
            .ok()
            .and_then(|r| view.text_at(r).ok())
            .ok_or(ZipRenderError::SliceBody)?;
        let mut out = Covariant::new(String::new(), alloc);
        if fields.is_empty() {
            format_into(&mut out, format_args!("{{ let _ = ({lhs_src}); let _ = ({rhs_src}); }}"));
            return Ok(out);
        }
        format_into(
            &mut out,
            format_args!(
                "{{ let __blaze_inline_lhs_{round}_{site_idx} = ({lhs_src}); let __blaze_inline_rhs_{round}_{site_idx} = ({rhs_src});"
            ),
        );
        for field in fields {
            match zip_pat {
                ZipPat::Pair(a_src, b_src) => {
                    format_into(&mut out, format_args!(" {{ let {a_src} = "));
                    write_field_access(
                        &mut out,
                        "__blaze_inline_lhs",
                        round,
                        site_idx,
                        lhs_mutbl,
                        field.access.as_str(),
                    );
                    format_into(&mut out, format_args!("; let {b_src} = "));
                    write_field_access(
                        &mut out,
                        "__blaze_inline_rhs",
                        round,
                        site_idx,
                        rhs_mutbl,
                        field.access.as_str(),
                    );
                    format_into(&mut out, format_args!("; {body_src} }}"));
                }
                ZipPat::Named(name_src, a_src, b_src) => {
                    format_into(
                        &mut out,
                        format_args!(
                            " {{ let {name_src}: &'static str = \"{}\"; let {a_src} = ",
                            field.name.as_str()
                        ),
                    );
                    write_field_access(
                        &mut out,
                        "__blaze_inline_lhs",
                        round,
                        site_idx,
                        lhs_mutbl,
                        field.access.as_str(),
                    );
                    format_into(&mut out, format_args!("; let {b_src} = "));
                    write_field_access(
                        &mut out,
                        "__blaze_inline_rhs",
                        round,
                        site_idx,
                        rhs_mutbl,
                        field.access.as_str(),
                    );
                    format_into(&mut out, format_args!("; {body_src} }}"));
                }
            }
        }
        out.push_str(" }");
        Ok(out)
    }
}

/// Keeps maximal intervals in their original site order.
fn retain_outermost_sites<T: Copy>(sites: &mut Vec<(T, usize, usize)>) using alloc: Alloc<'_> {
    let mut order = Covariant::new(Vec::with_capacity(sites.len()), alloc);
    let mut keep = Covariant::new(Vec::with_capacity(sites.len()), alloc);
    for (index, &(_, start, end)) in sites.iter().enumerate() {
        order.push((start, core::cmp::Reverse(end), index));
        keep.push(true);
    }
    order.sort_unstable();
    // The active stack reduces to its longest-reaching interval: a later start can
    // never fall before it, and any shorter interval can add no new containment.
    let mut outer: Option<(usize, usize)> = None;
    for &(start, core::cmp::Reverse(end), index) in order.iter() {
        match outer {
            Some((os, oe)) if end <= oe => {
                if os < start || end < oe {
                    if let Some(flag) = keep.get_mut(index) {
                        *flag = false;
                    }
                }
            }
            Some(_) | None => outer = Some((start, end)),
        }
    }
    let mut flags = keep.iter();
    sites.retain_mut(|_| flags.next() == Some(&true));
}

/// Iteratively unrolls concrete loops in place. Generic loops remain for specialization.
pub fn expand_concrete_body<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    prepared: &Prepares<'n>,
    body: &mut Body<'n>,
) -> Result<(), CheckFail> {
    let alloc = r.store.work_alloc();
    with alloc = alloc {
        let mut spellings = InlineForSpellings::new();
        for round in 0..MAX_UNROLL_ROUNDS {
            if body.typeck.inline_fors.is_empty() {
                break;
            }
            r.store.inline_for_ran = true;
            let probe = {
                let view = body.lowered.view();
                let spell = Spelling::of(&view).map_err(|_| CheckFail::InlineFor {
                    owner: body.owner,
                    at: tc::Range { start: 0, end: 0 },
                    why: "could not spell names in body containing inline for",
                })?;
                let scope = body.scope(&spell);
                check_rounds_probe(r, body, &scope)?
            };
            let mut top_sites: Covariant<'_, Vec<(InlineForSite, usize, usize)>> =
                Covariant::new(Vec::with_capacity(body.typeck.inline_fors.len()), alloc);
            {
                let view = body.lowered.view();
                for &site in body.typeck.inline_fors.iter() {
                    let Ok(br) = view.expr_range(site.expr) else { continue };
                    let Ok(sr) = view.site(br) else { continue };
                    let (Ok(start), Ok(end)) = (usize::try_from(sr.start), usize::try_from(sr.end)) else {
                        continue;
                    };
                    top_sites.push((site, start, end));
                }
            }
            // Only expand outermost (non-nested) `inline for` sites on this round.
            retain_outermost_sites(&mut top_sites);
            let mut rewrites: Covariant<'_, Vec<Rewrite<'static>>> =
                Covariant::new(Vec::with_capacity(top_sites.len()), alloc);
            let mut any_generic = false;
            let probe_tys = probe.types.view();
            for (site_idx, &(site, start, end)) in top_sites.iter().enumerate() {
                match site.kind {
                    InlineForKind::Single { iter } => {
                        let iter_ty = probe
                            .expr_ty
                            .get(iter.ix())
                            .copied()
                            .ok_or(CheckFail::InlineFor {
                                owner: body.owner,
                                at: body.typeck.expr_ranges.get(site.expr.ix()).copied().unwrap_or_default(),
                                why: "inline for iterable expression has no recorded type",
                            })?;
                        let field_res = {
                            let view = body.lowered.view();
                            let spell = Spelling::of(&view).map_err(|_| CheckFail::InlineFor {
                                owner: body.owner,
                                at: body.typeck.expr_ranges.get(site.expr.ix()).copied().unwrap_or_default(),
                                why: "could not spell names for inline for expansion",
                            })?;
                            extract_fields(r, &mut spellings, probe_tys, iter_ty, &spell, alloc)
                        };
                        match field_res {
                            IterKind::Generic => {
                                any_generic = true;
                            }
                            IterKind::NotIterable(why) => {
                                let at = body.typeck.expr_ranges.get(iter.ix()).copied().unwrap_or_default();
                                return Err(CheckFail::InlineFor { owner: body.owner, at, why });
                            }
                            IterKind::Enum { adt, inner_ty, variants } => {
                                let Some(prefix) =
                                    spell_enum_prefix(r, &mut spellings, body, probe_tys, inner_ty, adt, alloc)
                                else {
                                    let at = body.typeck.expr_ranges.get(site.expr.ix()).copied().unwrap_or_default();
                                    return Err(CheckFail::InlineFor {
                                        owner: body.owner,
                                        at,
                                        why: "could not spell enum path for inline for expansion",
                                    });
                                };
                                let view = body.lowered.view();
                                let replacement = render_enum_unrolled(
                                    &view,
                                    site,
                                    &prefix,
                                    &variants,
                                    round,
                                    site_idx,
                                    alloc,
                                )
                                .map_err(|why| CheckFail::InlineFor {
                                    owner: body.owner,
                                    at: body.typeck.expr_ranges.get(site.expr.ix()).copied().unwrap_or_default(),
                                    why: why.message(),
                                })?;
                                rewrites.push(Rewrite { start, end, replacement });
                            }
                            IterKind::Concrete { ref_mutbl, fields, .. } => {
                                let view = body.lowered.view();
                                let Some(replacement) =
                                    render_unrolled(&view, site, ref_mutbl, &fields, round, site_idx, alloc)
                                else {
                                    let at = body.typeck.expr_ranges.get(site.expr.ix()).copied().unwrap_or_default();
                                    return Err(CheckFail::InlineFor {
                                        owner: body.owner,
                                        at,
                                        why: "could not slice source text for inline for expansion",
                                    });
                                };
                                rewrites.push(Rewrite { start, end, replacement });
                            }
                        }
                    }
                    InlineForKind::Zip { lhs, rhs } => {
                        let lhs_ty = probe
                            .expr_ty
                            .get(lhs.ix())
                            .copied()
                            .ok_or(CheckFail::InlineFor {
                                owner: body.owner,
                                at: body.typeck.expr_ranges.get(lhs.ix()).copied().unwrap_or_default(),
                                why: "zip_fields left expression has no recorded type",
                            })?;
                        let rhs_ty = probe
                            .expr_ty
                            .get(rhs.ix())
                            .copied()
                            .ok_or(CheckFail::InlineFor {
                                owner: body.owner,
                                at: body.typeck.expr_ranges.get(rhs.ix()).copied().unwrap_or_default(),
                                why: "zip_fields right expression has no recorded type",
                            })?;
                        let (lhs_res, rhs_res) = {
                            let view = body.lowered.view();
                            let spell = Spelling::of(&view).map_err(|_| CheckFail::InlineFor {
                                owner: body.owner,
                                at: body.typeck.expr_ranges.get(site.expr.ix()).copied().unwrap_or_default(),
                                why: "could not spell names for zip_fields expansion",
                            })?;
                            (
                                extract_fields(r, &mut spellings, probe_tys, lhs_ty, &spell, alloc),
                                extract_fields(r, &mut spellings, probe_tys, rhs_ty, &spell, alloc),
                            )
                        };
                        match (lhs_res, rhs_res) {
                            (IterKind::NotIterable(why), _) => {
                                let at = body.typeck.expr_ranges.get(lhs.ix()).copied().unwrap_or_default();
                                return Err(CheckFail::InlineFor { owner: body.owner, at, why });
                            }
                            (_, IterKind::NotIterable(why)) => {
                                let at = body.typeck.expr_ranges.get(rhs.ix()).copied().unwrap_or_default();
                                return Err(CheckFail::InlineFor { owner: body.owner, at, why });
                            }
                            (IterKind::Enum { .. }, _) | (_, IterKind::Enum { .. }) => {
                                let at = body.typeck.expr_ranges.get(site.iter.ix()).copied().unwrap_or_default();
                                return Err(CheckFail::InlineFor {
                                    owner: body.owner,
                                    at,
                                    why: "zip_fields supports records, tuples, and structs (not enums)",
                                });
                            }
                            (IterKind::Generic, _) | (_, IterKind::Generic) => {
                                any_generic = true;
                            }
                            (
                                IterKind::Concrete { shape: lhs_shape, ref_mutbl: lhs_mutbl, fields: lhs_fields },
                                IterKind::Concrete { shape: rhs_shape, ref_mutbl: rhs_mutbl, fields: rhs_fields },
                            ) => {
                                if !zip_fields_match(lhs_shape, &lhs_fields, rhs_shape, &rhs_fields) {
                                    let at = body.typeck.expr_ranges.get(site.iter.ix()).copied().unwrap_or_default();
                                    return Err(CheckFail::InlineFor {
                                        owner: body.owner,
                                        at,
                                        why: "zip_fields requires two values of the same record, tuple, or struct type",
                                    });
                                }
                                let view = body.lowered.view();
                                let replacement = render_zip_unrolled(
                                    &view,
                                    site,
                                    lhs,
                                    rhs,
                                    lhs_mutbl,
                                    rhs_mutbl,
                                    &lhs_fields,
                                    round,
                                    site_idx,
                                    alloc,
                                )
                                .map_err(|why| CheckFail::InlineFor {
                                    owner: body.owner,
                                    at: body.typeck.expr_ranges.get(site.expr.ix()).copied().unwrap_or_default(),
                                    why: why.message(),
                                })?;
                                rewrites.push(Rewrite { start, end, replacement });
                            }
                        }
                    }
                    InlineForKind::Variants { ty, ty_arg } => {
                        let node = {
                            let body_tys = body.tys.view(&r.store.tys).map_err(|error| {
                                CheckFail::Check { owner: body.owner, error }
                            })?;
                            body_tys.get(ty).copied()
                        };
                        match node {
                            Some(PNode::Param(_)) => {
                                any_generic = true;
                            }
                            Some(PNode::Adt(adt_key, _)) => {
                                let variants = extract_enum_variants(r, &mut spellings, adt_key, alloc).map_err(|why| {
                                    CheckFail::InlineFor {
                                        owner: body.owner,
                                        at: body.typeck.expr_ranges.get(site.iter.ix()).copied().unwrap_or_default(),
                                        why: why.message(),
                                    }
                                })?;
                                let view = body.lowered.view();
                                let replacement =
                                    render_variants_unrolled(&view, site, ty_arg, &variants, alloc).map_err(
                                        |why| CheckFail::InlineFor {
                                            owner: body.owner,
                                            at: body.typeck.expr_ranges.get(site.expr.ix()).copied().unwrap_or_default(),
                                            why: why.message(),
                                        },
                                    )?;
                                rewrites.push(Rewrite { start, end, replacement });
                            }
                            Some(
                                PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_)
                                | PNode::Float(_) | PNode::Str | PNode::Never | PNode::Tuple(_)
                                | PNode::Record(..) | PNode::Union(_) | PNode::Ref(..) | PNode::OutRef(_)
                                | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(_) | PNode::Pat(..)
                                | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. }
                                | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Alias { .. }
                                | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
                                | PNode::ConstParam(_) | PNode::Dynamic(_) | PNode::ExTrait(..)
                                | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_),
                            ) | None => {
                                let at = body.typeck.expr_ranges.get(site.iter.ix()).copied().unwrap_or_default();
                                return Err(CheckFail::InlineFor {
                                    owner: body.owner,
                                    at,
                                    why: "variants::<T>() requires an enum type",
                                });
                            }
                        }
                    }
                    InlineForKind::Fields { ty, ty_arg } => {
                        let is_ref = {
                            let body_tys = body.tys.view(&r.store.tys).map_err(|error| {
                                CheckFail::Check { owner: body.owner, error }
                            })?;
                            matches!(body_tys.get(ty), Some(PNode::Ref(..)))
                        };
                        if is_ref {
                            let at = body.typeck.expr_ranges.get(site.iter.ix()).copied().unwrap_or_default();
                            return Err(CheckFail::InlineFor {
                                owner: body.owner,
                                at,
                                why: "fields::<T>() requires a struct, tuple, or record type (not a reference)",
                            });
                        }
                        let (meta, field_step) = {
                            let view = body.lowered.view();
                            let meta = fields_meta_site(&view, site, alloc).map_err(|why| CheckFail::InlineFor {
                                owner: body.owner,
                                at: body.typeck.expr_ranges.get(site.expr.ix()).copied().unwrap_or_default(),
                                why: why.message(),
                            })?;
                            let spell = Spelling::of(&view).map_err(|_| CheckFail::InlineFor {
                                owner: body.owner,
                                at: body.typeck.expr_ranges.get(site.expr.ix()).copied().unwrap_or_default(),
                                why: "could not spell names for fields::<T>() expansion",
                            })?;
                            let body_tys = body.tys.view(&r.store.tys).map_err(|error| {
                                CheckFail::Check { owner: body.owner, error }
                            })?;
                            // Tuple and record elements can refer to unloaded ADTs too.
                            // Drop the shared type view before filling any missing heads.
                            let field_layouts = if meta.need.layout
                                && matches!(body_tys.get(ty), Some(PNode::Tuple(_) | PNode::Record(..)))
                            {
                                let at = body.typeck.expr_ranges.get(site.expr.ix()).copied().unwrap_or_default();
                                let mut layouts = FieldLayouts::new(alloc);
                                let root = layouts.ground.copy_from(body_tys, ty, None)
                                    .map_err(|error| CheckFail::Check { owner: body.owner, error })?;
                                layouts.prepare(r, root).map_err(|why| CheckFail::InlineFor {
                                    owner: body.owner, at, why,
                                })?;
                                Some(layouts)
                            } else {
                                None
                            };
                            let body_tys = body.tys.view(&r.store.tys).map_err(|error| {
                                CheckFail::Check { owner: body.owner, error }
                            })?;
                            let step = extract_fields_step(r, body_tys, ty, &spell, meta.need, field_layouts, alloc);
                            (meta, step)
                        };
                        let field_res = match field_step {
                            FieldStep::Done(res) => res,
                            FieldStep::Adt { ref_mutbl, inner, adt_key, adt_arg_names, adt_arg_layouts, adt_arg_tags } => {
                                let args = MetaArgsView { names: &adt_arg_names, layouts: adt_arg_layouts, tags: &adt_arg_tags };
                                extract_adt_fields(r, &mut spellings, ref_mutbl, inner, adt_key, args, meta.need, alloc)
                            }
                        };
                        match field_res {
                            IterKind::Generic => {
                                any_generic = true;
                            }
                            IterKind::Enum { .. } => {
                                let at = body.typeck.expr_ranges.get(site.iter.ix()).copied().unwrap_or_default();
                                return Err(CheckFail::InlineFor {
                                    owner: body.owner,
                                    at,
                                    why: "fields::<T>() requires a struct, tuple, or record type (not an enum)",
                                });
                            }
                            IterKind::NotIterable(why) => {
                                let at = body.typeck.expr_ranges.get(site.iter.ix()).copied().unwrap_or_default();
                                return Err(CheckFail::InlineFor { owner: body.owner, at, why });
                            }
                            IterKind::Concrete { fields, .. } => {
                                let view = body.lowered.view();
                                let replacement =
                                    render_fields_unrolled(&view, &meta, ty_arg, &fields, alloc).map_err(|why| {
                                        CheckFail::InlineFor {
                                            owner: body.owner,
                                            at: body.typeck.expr_ranges.get(site.expr.ix()).copied().unwrap_or_default(),
                                            why,
                                        }
                                    })?;
                                rewrites.push(Rewrite { start, end, replacement });
                            }
                        }
                    }
                }
            }
            if rewrites.is_empty() {
                if any_generic {
                    check_for_fields_generic_bodies(r, prepared, body, &probe, &top_sites)?;
                    check_enum_generic_bodies(r, prepared, body, &probe, &top_sites)?;
                    break;
                }
                break;
            }
            // Splice replacements in one forward pass by ascending byte offset.
            rewrites.sort_unstable_by_key(|rw| rw.start);
            let expanded: &'n str = {
                let view = body.lowered.view();
                let orig_text = view.item();
                let mut buf = Covariant::new(String::with_capacity(orig_text.len() + 128), alloc);
                let mut cursor = 0usize;
                for rw in rewrites.iter() {
                    if rw.start >= cursor && rw.start <= rw.end && rw.end <= orig_text.len() {
                        if let Some(prefix) = orig_text.get(cursor..rw.start) {
                            buf.push_str(prefix);
                        }
                        buf.push_str(rw.replacement.as_str());
                        cursor = rw.end;
                    }
                }
                if let Some(tail) = orig_text.get(cursor..) {
                    buf.push_str(tail);
                }
                r.store.locals.keep_text(buf.as_str())
            };
            let subst_owned = body.param_subst.as_ref().map(|(orig, args)| with alloc = alloc {
                (*orig, Covariant::new(Vec::from_slice(args), alloc))
            });
            let subst_ref = subst_owned.as_ref().map(|(orig, v)| (*orig, v.as_slice()));
            let new_body = lower_body_with_text(
                r.names,
                prepared,
                r.keys,
                r.store,
                body.item,
                body.owner,
                expanded,
                subst_ref,
                None,
            )
            .map_err(|_| CheckFail::InlineFor {
                owner: body.owner,
                at: tc::Range { start: 0, end: 0 },
                why: "re-lowering expanded inline for body failed",
            })?;
            *body = new_body;
        }
        Ok(())
    }
}

/// Checks `body`, iteratively unrolling any concrete `inline for` loops before running the final
/// `check_body`. If all remaining `inline for` iterables depend on generic parameters, checks
/// the body as-is so generic specialization can expand each concrete call site later.
pub fn unroll_concrete_body<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    prepared: &Prepares<'n>,
    body: &mut Body<'n>,
) -> Result<Checked<'static>, CheckFail> {
    expand_concrete_body(r, prepared, body)?;
    let view = body.lowered.view();
    let spell = Spelling::of(&view).map_err(|_| CheckFail::InlineFor {
        owner: body.owner,
        at: tc::Range { start: 0, end: 0 },
        why: "could not spell names in expanded body",
    })?;
    let scope = body.scope(&spell);
    check_body(r, body, &scope)
}

/// Peels one optional `&` / `&mut` reference layer from `ty`.
fn peel_ref_ty(tys: PTys<'_>, ty: PTy) -> (Option<Mutbl>, PTy) {
    if let Ok(PNode::Ref(m, inner)) = tys.node(ty) {
        (Some(m), inner)
    } else {
        (None, ty)
    }
}

/// Reference prefix for a synthetic `ForFields` field binding type annotation.
const fn ref_prefix(mutbl: Option<Mutbl>) -> &'static str {
    match mutbl {
        None => "",
        Some(Mutbl::Not) => "&",
        Some(Mutbl::Mut) => "&mut ",
    }
}

/// Formats a single-iterable `inline for` as a strict definition-time type-check block binding
/// the field pattern to a rigid synthetic field type parameter `__BlazeForField{synth_idx}`.
fn render_for_fields_single<'a>(
    view: &blaze_zir::body::ZirBodyView<'_>,
    site: InlineForSite,
    ref_mutbl: Option<Mutbl>,
    synth_idx: usize,
    alloc: Alloc<'a>,
) -> Option<Covariant<'a, String>> {
    with alloc = alloc {
        let iter_src = view.text_at(view.expr_range(site.iter).ok()?).ok()?;
        let body_src = view.text_at(view.expr_range(site.body).ok()?).ok()?;
        let two_tuple = match view.pat(site.pat).ok()? {
            blaze_zir::body::Pat::Tuple { elems, rest: None } if elems.len == 2 => {
                let ids = view.ids(elems).ok()?;
                let p0 = tc::PatId(*ids.first()?);
                let p1 = tc::PatId(*ids.get(1)?);
                let k_src = view.text_at(view.pat_range(p0).ok()?).ok()?;
                let v_src = view.text_at(view.pat_range(p1).ok()?).ok()?;
                Some((k_src, v_src))
            }
            Pat::Missing | Pat::Wild | Pat::Bind { .. } | Pat::Tuple { .. } | Pat::Record { .. }
            | Pat::Ref { .. } | Pat::Box(_) | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_)
            | Pat::TupleStruct { .. } | Pat::Struct { .. } | Pat::Or { .. } | Pat::Slice { .. }
            | Pat::Range { .. } | Pat::Rest | Pat::MacroCall { .. }
            | Pat::InferredVariant { .. } | Pat::Regex { .. } => None,
        };
        let pat_src = view.text_at(view.pat_range(site.pat).ok()?).ok()?;
        let prefix = ref_prefix(ref_mutbl);
        let mut out = Covariant::new(String::new(), alloc);
        format_into(&mut out, format_args!("{{ let _ = ({iter_src}); while false {{ "));
        match two_tuple {
            Some((k_src, v_src)) => {
                format_into(
                    &mut out,
                    format_args!(
                        "let {k_src}: &'static str = \"\"; let {v_src}: {prefix}__BlazeForField{synth_idx} = loop {{}}; "
                    ),
                );
            }
            None => {
                format_into(
                    &mut out,
                    format_args!(
                        "let {pat_src}: {prefix}__BlazeForField{synth_idx} = loop {{}}; "
                    ),
                );
            }
        }
        format_into(&mut out, format_args!("{body_src} }} }}"));
        Some(out)
    }
}

/// Formats a `zip_fields(lhs, rhs)` `inline for` as a strict definition-time type-check block
/// binding both field patterns to the SAME rigid synthetic field type parameter
/// `__BlazeForField{synth_idx}` (with their respective `&` / `&mut` / by-value wrappers).
#[expect(clippy::too_many_arguments, reason = "mirrors render_zip_unrolled parameters")]
fn render_for_fields_zip<'a>(
    view: &blaze_zir::body::ZirBodyView<'_>,
    site: InlineForSite,
    lhs: tc::ExprId,
    rhs: tc::ExprId,
    lhs_mutbl: Option<Mutbl>,
    rhs_mutbl: Option<Mutbl>,
    synth_idx: usize,
    alloc: Alloc<'a>,
) -> Result<Covariant<'a, String>, ZipRenderError> {
    with alloc = alloc {
        let zip_pat = parse_zip_pat(view, site.pat)?;
        let lhs_src = view
            .expr_range(lhs)
            .ok()
            .and_then(|r| view.text_at(r).ok())
            .ok_or(ZipRenderError::SliceLhs)?;
        let rhs_src = view
            .expr_range(rhs)
            .ok()
            .and_then(|r| view.text_at(r).ok())
            .ok_or(ZipRenderError::SliceRhs)?;
        let body_src = view
            .expr_range(site.body)
            .ok()
            .and_then(|r| view.text_at(r).ok())
            .ok_or(ZipRenderError::SliceBody)?;
        let lpre = ref_prefix(lhs_mutbl);
        let rpre = ref_prefix(rhs_mutbl);
        let mut out = Covariant::new(String::new(), alloc);
        format_into(&mut out, format_args!("{{ let _ = ({lhs_src}); let _ = ({rhs_src}); while false {{ "));
        match zip_pat {
            ZipPat::Pair(a_src, b_src) => {
                format_into(
                    &mut out,
                    format_args!(
                        "let {a_src}: {lpre}__BlazeForField{synth_idx} = loop {{}}; let {b_src}: {rpre}__BlazeForField{synth_idx} = loop {{}}; "
                    ),
                );
            }
            ZipPat::Named(name_src, a_src, b_src) => {
                format_into(
                    &mut out,
                    format_args!(
                        "let {name_src}: &'static str = \"\"; let {a_src}: {lpre}__BlazeForField{synth_idx} = loop {{}}; let {b_src}: {rpre}__BlazeForField{synth_idx} = loop {{}}; "
                    ),
                );
            }
        }
        format_into(&mut out, format_args!("{body_src} }} }}"));
        Ok(out)
    }
}

struct SynthField<'a> {
    param_idx: u32,
    bounds: Covariant<'a, Vec<(ItemKey, List)>>,
    sized: Option<ItemKey>,
}

/// A missing marker is optional. Failure to file a present marker must stop the check.
fn marker_trait_key<'n, S: NamesSource<'n>>(
    r: &Records<'_, 'n, S>,
    owner: ItemKey,
    item: tc::LangItem,
) -> Result<Option<ItemKey>, CheckFail> {
    super::langs::find(r.index, crate::resolve::Paths { names: r.names }, item)
        .map_err(|why| CheckFail::InlineFor { owner, at: tc::Range::default(), why })?
        .map(|lib| r.keys.item(lib))
        .transpose()
        .map_err(|clash| CheckFail::Head { owner, error: super::heads::HeadError::key(clash) })
}

/// Checks generic `inline for` bodies strictly at definition time whenever their container type
/// has one or more `where for<F in fields(T)> F: Bound` clauses in the enclosing `ParamEnv`.
/// Unbounded generic `inline for` loops are skipped so existing monomorphization-time checking
/// behavior is preserved.
fn check_for_fields_generic_bodies<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    prepared: &Prepares<'n>,
    body: &Body<'n>,
    probe: &Checked<'static>,
    top_sites: &[(InlineForSite, usize, usize)],
) -> Result<(), CheckFail> {
    let alloc = r.store.work_alloc();
    with alloc = alloc {
        let owner = body.owner;
        let mut ff_clauses: Covariant<'_, Vec<(PTy, ItemKey, List)>> = Covariant::new(Vec::new(), alloc);
        let mut sized_for_container: Covariant<'_, Vec<(PTy, ItemKey)>> = Covariant::new(Vec::new(), alloc);
        let sized_trait = marker_trait_key(r, owner, tc::LangItem::Sized)?;
        if let Some(preds) = r.store.preds.get(&owner) {
            let store_tys = r.store.tys.view();
            for &c in preds.clauses.iter() {
                match c {
                    tc::PClause::ForFields { container, trait_, args } => {
                        ff_clauses.push((container, trait_, args));
                    }
                    tc::PClause::Trait { trait_, args } => {
                        if sized_trait == Some(trait_) {
                            if let Ok([only]) = store_tys.list(args) {
                                sized_for_container.push((*only, trait_));
                            }
                        }
                    }
                    tc::PClause::Projection { .. } | tc::PClause::Const { .. }
                    | tc::PClause::TypeOutlives { .. } | tc::PClause::RegionOutlives { .. }
                    | tc::PClause::RowLacks { .. } => {}
                }
            }
        }
        if ff_clauses.is_empty() {
            return Ok(());
        }

        let Some(base_generics) = r.store.fns.get(&owner).map(|h| h.parent.saturating_add(h.own)) else {
            return Ok(());
        };
        let probe_tys = probe.types.view();
        let store_tys = r.store.tys.view();
        let mut synth_fields: Covariant<'_, Vec<SynthField<'_>>> = Covariant::new(Vec::new(), alloc);
        let mut rewrites: Covariant<'_, Vec<Rewrite<'static>>> = Covariant::new(Vec::new(), alloc);
        let view = body.lowered.view();

        for &(site, start, end) in top_sites.iter() {
            let collect_bounds = |inner_ty: PTy| -> Option<(Covariant<'_, Vec<(ItemKey, List)>>, Option<ItemKey>)> {
                with alloc = alloc {
                    let mut matched: Covariant<'_, Vec<(ItemKey, List)>> = Covariant::new(Vec::new(), alloc);
                    let mut sized = None;
                    for &(container, trait_, args) in ff_clauses.iter() {
                        if args_equal(store_tys, &[container], probe_tys, &[inner_ty], alloc) {
                            matched.push((trait_, args));
                            if sized.is_none() {
                                for &(sc, st) in sized_for_container.iter() {
                                    if sc == container {
                                        sized = Some(st);
                                        break;
                                    }
                                }
                            }
                        }
                    }
                    if matched.is_empty() { None } else { Some((matched, sized)) }
                }
            };

            match site.kind {
                InlineForKind::Single { iter } => {
                    let Some(&iter_ty) = probe.expr_ty.get(iter.ix()) else { continue };
                    let (ref_mutbl, inner_ty) = peel_ref_ty(probe_tys, iter_ty);
                    let Some((bounds, sized)) = collect_bounds(inner_ty) else { continue };
                    let synth_idx = synth_fields.len();
                    let Ok(offset) = u32::try_from(synth_idx) else { continue };
                    let Some(replacement) = render_for_fields_single(&view, site, ref_mutbl, synth_idx, alloc) else {
                        let at = body.typeck.expr_ranges.get(site.expr.ix()).copied().unwrap_or_default();
                        return Err(CheckFail::InlineFor {
                            owner,
                            at,
                            why: "could not slice source text for for-fields body check",
                        });
                    };
                    synth_fields.push(SynthField {
                        param_idx: base_generics.saturating_add(offset),
                        bounds,
                        sized,
                    });
                    rewrites.push(Rewrite { start, end, replacement });
                }
                InlineForKind::Zip { lhs, rhs } => {
                    let Some(&lhs_ty) = probe.expr_ty.get(lhs.ix()) else { continue };
                    let Some(&rhs_ty) = probe.expr_ty.get(rhs.ix()) else { continue };
                    let (lhs_mutbl, lhs_inner) = peel_ref_ty(probe_tys, lhs_ty);
                    let (rhs_mutbl, rhs_inner) = peel_ref_ty(probe_tys, rhs_ty);
                    if !args_equal(probe_tys, &[lhs_inner], probe_tys, &[rhs_inner], alloc) {
                        continue;
                    }
                    let Some((bounds, sized)) = collect_bounds(lhs_inner) else { continue };
                    let synth_idx = synth_fields.len();
                    let Ok(offset) = u32::try_from(synth_idx) else { continue };
                    let replacement =
                        render_for_fields_zip(&view, site, lhs, rhs, lhs_mutbl, rhs_mutbl, synth_idx, alloc).map_err(
                            |why| CheckFail::InlineFor {
                                owner,
                                at: body.typeck.expr_ranges.get(site.expr.ix()).copied().unwrap_or_default(),
                                why: why.message(),
                            },
                        )?;
                    synth_fields.push(SynthField {
                        param_idx: base_generics.saturating_add(offset),
                        bounds,
                        sized,
                    });
                    rewrites.push(Rewrite { start, end, replacement });
                }
                InlineForKind::Variants { .. } | InlineForKind::Fields { .. } => {}
            }
        }

        if synth_fields.is_empty() {
            return Ok(());
        }

        rewrites.sort_unstable_by_key(|rw| rw.start);
        let check_text: &'n str = {
            let orig_text = view.item();
            let mut buf = Covariant::new(String::with_capacity(orig_text.len() + 128), alloc);
            let mut cursor = 0usize;
            for rw in rewrites.iter() {
                if rw.start >= cursor && rw.start <= rw.end && rw.end <= orig_text.len() {
                    if let Some(prefix) = orig_text.get(cursor..rw.start) {
                        buf.push_str(prefix);
                    }
                    buf.push_str(rw.replacement.as_str());
                    cursor = rw.end;
                }
            }
            if let Some(tail) = orig_text.get(cursor..) {
                buf.push_str(tail);
            }
            r.store.locals.keep_text(buf.as_str())
        };

        let Ok(synth_count) = u32::try_from(synth_fields.len()) else {
            return Ok(());
        };
        let (lib, head) = {
            let Some(orig_head) = r.store.fns.get(&owner) else {
                return Ok(());
            };
            let head_alloc = r.store.tys.alloc();
            let lib = orig_head.lib;
            let mut head = FnHead {
                lib,
                text: check_text,
                text_prefix: orig_head.text_prefix,
                text_inline: true,
                container: orig_head.container,
                parent: orig_head.parent,
                own: orig_head.own.saturating_add(synth_count),
                declared: orig_head.declared,
                self_param: orig_head.self_param,
                header: orig_head.header,
                c_variadic: orig_head.c_variadic,
                qualifiers: orig_head.qualifiers,
                const_unstable: orig_head.const_unstable.as_ref().map(super::heads::Unstable::copy_owned),
                allow_const_fn_unstable: OwnedVec::with_capacity_in(orig_head.allow_const_fn_unstable.len(), head_alloc),
                cost: orig_head.cost,
                effects: orig_head.effects,
                open_effect_base: orig_head.open_effect_base,
                linear_type_params: orig_head.linear_type_params,
                consumes_params: orig_head.consumes_params,
                param_views: OwnedVec::new_in(alloc),
                fn_ptr_effects: OwnedVec::from_slice_in(&orig_head.fn_ptr_effects, head_alloc),
                effect_type_params: OwnedVec::with_capacity_in(orig_head.effect_type_params.len(), head_alloc),
                legacy_const_generics: OwnedVec::with_capacity_in(orig_head.legacy_const_generics.len(), head_alloc),
                inputs: OwnedVec::with_capacity_in(orig_head.inputs.len(), head_alloc),
                input_names: OwnedVec::from_slice_in(&orig_head.input_names, head_alloc),
                positional_opt_out: OwnedVec::from_slice_in(&orig_head.positional_opt_out, head_alloc),
                output: orig_head.output,
                using_params: OwnedVec::with_capacity_in(orig_head.using_params.len(), head_alloc),
                explicit_empty_using: orig_head.explicit_empty_using,
                return_regions: OwnedVec::with_capacity_in(orig_head.return_regions.len(), head_alloc),
                param_regions: OwnedVec::with_capacity_in(orig_head.param_regions.len(), head_alloc),
                has_body: true,
                module: orig_head.module,
                params: OwnedVec::with_capacity_in(orig_head.params.len() + synth_fields.len(), head_alloc),
                consts: OwnedVec::with_capacity_in(orig_head.consts.len(), head_alloc),
                bounds: OwnedVec::with_capacity_in(orig_head.bounds.len(), head_alloc),
                self_: orig_head.self_,
                self_assoc: OwnedVec::with_capacity_in(orig_head.self_assoc.len(), head_alloc),
            };
            head.allow_const_fn_unstable.extend_from_slice_in(&orig_head.allow_const_fn_unstable);
            head.effect_type_params.extend_from_slice_in(&orig_head.effect_type_params);
            head.legacy_const_generics.extend_from_slice_in(&orig_head.legacy_const_generics);
            head.inputs.extend_from_slice_in(&orig_head.inputs);
            head.using_params.extend_from_slice_in(&orig_head.using_params);
            head.return_regions.extend_from_slice_in(&orig_head.return_regions);
            head.param_regions.extend_from_slice_in(&orig_head.param_regions);
            head.params.extend_from_slice_in(&orig_head.params);
            head.consts.extend_from_slice_in(&orig_head.consts);
            head.bounds.extend_from_slice_in(&orig_head.bounds);
            head.self_assoc.extend_from_slice_in(&orig_head.self_assoc);
            let mut name_buf = Covariant::new(String::new(), alloc);
            for (idx, sf) in synth_fields.iter().enumerate() {
                name_buf.clear();
                format_into(&mut name_buf, format_args!("__BlazeForField{idx}"));
                head.params.push_in((tc::Name::of(name_buf.as_str()), sf.param_idx));
            }
            (lib, head)
        };

        let mut shadow_preds = Preds::new_in(RegionScope::new_in(alloc));
        if let Some(op) = r.store.preds.get(&owner) {
            for &c in op.clauses.iter() {
                shadow_preds.push(c, Src::Derived);
            }
        }
        let mut arg_buf: Covariant<'_, Vec<PTy>> = Covariant::new(Vec::new(), alloc);
        for sf in synth_fields.iter() {
            let Ok(field_param) = r.store.tys.intern(PNode::Param(sf.param_idx)) else {
                return Ok(());
            };
            for &(trait_, args_after_self) in sf.bounds.iter() {
                arg_buf.clear();
                arg_buf.push(field_param);
                if let Ok(rest) = r.store.tys.view().list(args_after_self) {
                    arg_buf.extend_from_slice(rest);
                }
                if let Ok(full_args) = r.store.tys.intern_list(&arg_buf) {
                    shadow_preds.push(tc::PClause::Trait { trait_, args: full_args }, Src::Derived);
                }
            }
            if let Some(sized_key) = sf.sized {
                if let Ok(sized_args) = r.store.tys.intern_list(&[field_param]) {
                    shadow_preds.push(tc::PClause::Trait { trait_: sized_key, args: sized_args }, Src::Derived);
                }
            }
        }
        // The extra field parameters belong only to the definition-time check.
        // Give that body its own key so it cannot be mistaken for a trait member
        // with a different signature from the declared one.
        let digest = Hasher::new("blaze-ladder inline-for field check")
            .part(&owner.0.to_le_bytes())
            .finish();
        let mut bytes = [0; 16];
        for (byte, &part) in bytes.iter_mut().zip(digest.0.iter()) {
            *byte = part;
        }
        let shadow = ItemKey(u128::from_le_bytes(bytes));
        let failed = |error| CheckFail::Head { owner, error: super::heads::HeadError::rows(Want::Fn(lib), error) };
        let prev_fn = r.store.fns.push_override(shadow, head).map_err(failed)?;
        let prev_preds = match r.store.preds.push_override(shadow, shadow_preds) {
            Ok(prev) => prev,
            Err(error) => {
                r.store.fns.restore_override(shadow, prev_fn);
                return Err(failed(error));
            }
        };

        let shadow_lower = lower_body_with_text(
            r.names,
            prepared,
            r.keys,
            r.store,
            lib,
            shadow,
            check_text,
            None,
            None,
        );
        let res = match shadow_lower {
            Ok(shadow_body) => {
                let shadow_view = shadow_body.lowered.view();
                match Spelling::of(&shadow_view) {
                    Ok(spell) => {
                        let shadow_scope = shadow_body.scope(&spell);
                        check_rounds_strict(r, &shadow_body, &shadow_scope).map(|_| ())
                    }
                    Err(_) => Err(CheckFail::InlineFor {
                        owner,
                        at: tc::Range { start: 0, end: 0 },
                        why: "could not spell names in for-fields checked body",
                    }),
                }
            }
            Err(_) => Err(CheckFail::InlineFor {
                owner,
                at: tc::Range { start: 0, end: 0 },
                why: "lowering for-fields definition-checked body failed",
            }),
        };

        r.store.fns.restore_override(shadow, prev_fn);
        r.store.preds.restore_override(shadow, prev_preds);

        match res {
            Ok(()) => Ok(()),
            Err(CheckFail::Diags { diags, filed, .. }) => Err(CheckFail::Diags { owner, diags, filed }),
            Err(other) => Err(other),
        }
    }
}

/// Strength of an enum marker bound (`Enum` or `UnitEnum`) proven by a function's `ParamEnv`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum EnumBound {
    None,
    Enum,
    UnitEnum,
}

/// Checks whether `target_ty` (in `target_tys`) has an `Enum` or `UnitEnum` bound in `owner`'s
/// `ParamEnv` (including transitively through supertraits such as `UnitEnum: Enum` or user traits).
#[expect(clippy::too_many_arguments, reason = "records + target type + resolved lang trait keys")]
fn enum_bound_of_param<'n, S: NamesSource<'n>>(
    r: &Records<'_, 'n, S>,
    owner: ItemKey,
    target_tys: PTys<'_>,
    target_ty: PTy,
    enum_trait: Option<ItemKey>,
    unit_enum_trait: Option<ItemKey>,
) -> EnumBound using alloc: Alloc<'_> {
    if enum_trait.is_none() && unit_enum_trait.is_none() {
        return EnumBound::None;
    }
    let Some(preds) = r.store.preds.get(&owner) else {
        return EnumBound::None;
    };
    let store_tys = r.store.tys.view();
    let mut queue: Covariant<'_, Vec<ItemKey>> = Covariant::new(Vec::new(), alloc);
    for &c in preds.clauses.iter() {
        let tc::PClause::Trait { trait_, args } = c else { continue };
        let Ok(list) = store_tys.list(args) else { continue };
        let Some(&first) = list.first() else { continue };
        if args_equal(store_tys, &[first], target_tys, &[target_ty], alloc) {
            queue.push(trait_);
        }
    }
    let mut best = EnumBound::None;
    let mut seen: Covariant<'_, Vec<ItemKey>> = Covariant::new(Vec::new(), alloc);
    let mut steps = 0usize;
    while let Some(tr) = queue.pop() {
        steps += 1;
        if steps > 32 || seen.contains(&tr) {
            continue;
        }
        seen.push(tr);
        if unit_enum_trait == Some(tr) {
            return EnumBound::UnitEnum;
        }
        if enum_trait == Some(tr) {
            best = EnumBound::Enum;
        }
        if let Some(lib) = r.keys.library_in(r.names, tr) {
            if let Some(supers) = r.store.maps.supers.get(&lib) {
                for &(sup_lib, _) in supers.iter() {
                    if let Ok(sup_ck) = r.keys.item(sup_lib) {
                        queue.push(sup_ck);
                    }
                }
            }
        }
    }
    best
}

/// Checks generic enum `inline for` / `variants::<E>()` bodies strictly at definition time:
/// - When `LangItem::Enum` exists in the crate graph, generic `variants::<E>()` requires `E: Enum`
///   (and `E: UnitEnum` whenever the body constructs variant values).
/// - When an iterable parameter is bounded by `E: Enum` / `E: UnitEnum`, metadata-only loops and
///   `variants::<E>()` loops are type-checked against typed descriptor records with zero callers.
fn check_enum_generic_bodies<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    prepared: &Prepares<'n>,
    body: &Body<'n>,
    probe: &Checked<'static>,
    top_sites: &[(InlineForSite, usize, usize)],
) -> Result<(), CheckFail> {
    let alloc = r.store.work_alloc();
    with alloc = alloc {
        let owner = body.owner;
        let enum_trait = marker_trait_key(r, owner, tc::LangItem::Enum)?;
        let unit_enum_trait = marker_trait_key(r, owner, tc::LangItem::UnitEnum)?;
        if enum_trait.is_none() && unit_enum_trait.is_none() {
            return Ok(());
        }
        let body_tys = body
            .tys
            .view(&r.store.tys)
            .map_err(|error| CheckFail::Check { owner, error })?;
        let probe_tys = probe.types.view();
        let view = body.lowered.view();
        let mut rewrites: Covariant<'_, Vec<Rewrite<'static>>> = Covariant::new(Vec::new(), alloc);

        for &(site, start, end) in top_sites.iter() {
            let site_at = body.typeck.expr_ranges.get(site.expr.ix()).copied().unwrap_or_default();
            match site.kind {
                InlineForKind::Variants { ty, ty_arg } => {
                    if !matches!(body_tys.get(ty), Some(PNode::Param(_))) {
                        continue;
                    }
                    let bound = enum_bound_of_param(r, owner, body_tys, ty, enum_trait, unit_enum_trait);
                    if enum_trait.is_some() && bound == EnumBound::None {
                        return Err(CheckFail::InlineFor {
                            owner,
                            at: site_at,
                            why: "generic `variants::<E>()` requires `E: Enum` (or `E: UnitEnum` to construct variant values)",
                        });
                    }
                    let pat = parse_variants_pat(&view, site.pat, alloc).map_err(|why| CheckFail::InlineFor {
                        owner,
                        at: site_at,
                        why: why.message(),
                    })?;
                    let ty_src = view
                        .type_range(ty_arg)
                        .ok()
                        .and_then(|rg| view.text_at(rg).ok())
                        .ok_or(CheckFail::InlineFor { owner, at: site_at, why: EnumRenderError::SliceTyArg.message() })?;
                    let body_src = view
                        .expr_range(site.body)
                        .ok()
                        .and_then(|rg| view.text_at(rg).ok())
                        .ok_or(CheckFail::InlineFor { owner, at: site_at, why: EnumRenderError::SliceBody.message() })?;
                    let needs_value = match &pat {
                        VariantsPat::Wild => false,
                        VariantsPat::Descriptor(_) => mentions_ident(body_src, "value"),
                        VariantsPat::Fields(binds) => binds.iter().any(|b| matches!(b.kind, EnumFieldKind::Value)),
                    };
                    if needs_value && unit_enum_trait.is_some() && bound != EnumBound::UnitEnum {
                        return Err(CheckFail::InlineFor {
                            owner,
                            at: site_at,
                            why: "constructing variant values in generic `variants::<E>()` requires `E: UnitEnum`",
                        });
                    }
                    if bound == EnumBound::None {
                        continue;
                    }
                    let mut out = Covariant::new(String::new(), alloc);
                    out.push_str("{ while false { ");
                    match &pat {
                        VariantsPat::Wild => {}
                        VariantsPat::Descriptor(pat_src) => {
                            format_into(&mut out, format_args!("let {pat_src} = {{ "));
                            write_descriptor_meta_fields(&mut out, "", None, 0);
                            if bound == EnumBound::UnitEnum {
                                format_into(&mut out, format_args!(", value: {{ let __blaze_v: {ty_src} = loop {{}}; __blaze_v }}"));
                            }
                            out.push_str(" }; ");
                        }
                        VariantsPat::Fields(binds) => {
                            for b in binds.iter() {
                                if matches!(b.kind, EnumFieldKind::Value) {
                                    format_into(&mut out, format_args!("let {}: {ty_src} = loop {{}}; ", b.pat_src));
                                } else {
                                    write_enum_meta_binding(&mut out, b.kind, b.pat_src, "", None, 0);
                                }
                            }
                        }
                    }
                    format_into(&mut out, format_args!("{body_src} }} }}"));
                    rewrites.push(Rewrite { start, end, replacement: out });
                }
                InlineForKind::Single { iter } => {
                    let Some(&iter_ty) = probe.expr_ty.get(iter.ix()) else { continue };
                    let (_, inner_ty) = peel_ref_ty(probe_tys, iter_ty);
                    if !matches!(probe_tys.get(inner_ty), Some(PNode::Param(_))) {
                        continue;
                    }
                    let bound = enum_bound_of_param(r, owner, probe_tys, inner_ty, enum_trait, unit_enum_trait);
                    if bound == EnumBound::None {
                        continue;
                    }
                    let pat = parse_enum_value_pat(&view, site.pat, alloc).map_err(|why| CheckFail::InlineFor {
                        owner,
                        at: site_at,
                        why: why.message(),
                    })?;
                    let iter_src = view
                        .expr_range(site.iter)
                        .ok()
                        .and_then(|rg| view.text_at(rg).ok())
                        .ok_or(CheckFail::InlineFor { owner, at: site_at, why: EnumRenderError::SliceIter.message() })?;
                    let body_src = view
                        .expr_range(site.body)
                        .ok()
                        .and_then(|rg| view.text_at(rg).ok())
                        .ok_or(CheckFail::InlineFor { owner, at: site_at, why: EnumRenderError::SliceBody.message() })?;
                    let needs_payload = match &pat {
                        EnumValuePat::Wild => false,
                        EnumValuePat::Descriptor(_) => mentions_ident(body_src, "payload"),
                        EnumValuePat::Fields(binds) => binds.iter().any(|b| matches!(b.kind, EnumFieldKind::Payload)),
                    };
                    if needs_payload {
                        continue;
                    }
                    let mut out = Covariant::new(String::new(), alloc);
                    format_into(&mut out, format_args!("{{ let _ = ({iter_src}); "));
                    match &pat {
                        EnumValuePat::Wild => {}
                        EnumValuePat::Descriptor(pat_src) => {
                            format_into(&mut out, format_args!("let {pat_src} = {{ "));
                            write_descriptor_meta_fields(&mut out, "", None, 0);
                            out.push_str(" }; ");
                        }
                        EnumValuePat::Fields(binds) => {
                            for b in binds.iter() {
                                write_enum_meta_binding(&mut out, b.kind, b.pat_src, "", None, 0);
                            }
                        }
                    }
                    format_into(&mut out, format_args!("{body_src} }}"));
                    rewrites.push(Rewrite { start, end, replacement: out });
                }
                InlineForKind::Zip { .. } | InlineForKind::Fields { .. } => {}
            }
        }

        if rewrites.is_empty() {
            return Ok(());
        }

        rewrites.sort_unstable_by_key(|rw| rw.start);
        let check_text: &'n str = {
            let orig_text = view.item();
            let mut buf = Covariant::new(String::with_capacity(orig_text.len() + 128), alloc);
            let mut cursor = 0usize;
            for rw in rewrites.iter() {
                if rw.start >= cursor && rw.start <= rw.end && rw.end <= orig_text.len() {
                    if let Some(prefix) = orig_text.get(cursor..rw.start) {
                        buf.push_str(prefix);
                    }
                    buf.push_str(rw.replacement.as_str());
                    cursor = rw.end;
                }
            }
            if let Some(tail) = orig_text.get(cursor..) {
                buf.push_str(tail);
            }
            r.store.locals.keep_text(buf.as_str())
        };
        let Some(lib) = r.store.fns.get(&owner).map(|h| h.lib) else {
            return Ok(());
        };
        let shadow_body = lower_body_with_text(
            r.names,
            prepared,
            r.keys,
            r.store,
            lib,
            owner,
            check_text,
            None,
            None,
        )
        .map_err(|_| CheckFail::InlineFor {
            owner,
            at: tc::Range { start: 0, end: 0 },
            why: "lowering enum definition-checked body failed",
        })?;
        // If other non-enum generic `inline for` loops remain in the same function, defer strict check.
        if !shadow_body.typeck.inline_fors.is_empty() {
            return Ok(());
        }
        let shadow_view = shadow_body.lowered.view();
        let spell = Spelling::of(&shadow_view).map_err(|_| CheckFail::InlineFor {
            owner,
            at: tc::Range { start: 0, end: 0 },
            why: "could not spell names in enum definition-checked body",
        })?;
        let shadow_scope = shadow_body.scope(&spell);
        match check_rounds_strict(r, &shadow_body, &shadow_scope) {
            Ok(_) => Ok(()),
            Err(CheckFail::Diags { diags, filed, .. }) => Err(CheckFail::Diags { owner, diags, filed }),
            Err(other) => Err(other),
        }
    }
}

/// Deterministic synthetic checker key for a monomorphized `inline for` specialization.
/// Fails closed if any type node/list is missing or the walk exceeds [`MAX_TY_WALK`], so
/// truncated traversals can never collide on a valid `ItemKey`.
fn synth_spec_key(orig: ItemKey, args: &[PTy], tys: PTys<'_>, alloc: Alloc<'_>) -> Result<ItemKey, CheckFail> {
    let fail = |why: &'static str| CheckFail::InlineFor {
        owner: orig,
        at: tc::Range { start: 0, end: 0 },
        why,
    };
    if args.len() > MAX_TY_WALK {
        return Err(fail("inline for specialization type arguments exceeded traversal bound"));
    }
    with alloc = alloc {
        let mut h = Hasher::new("blaze-ladder inline-for specialization 2");
        h.update(&orig.0.to_le_bytes());
        h.update(&u64::try_from(args.len()).map_err(|_| fail("inline for specialization type arguments exceeded traversal bound"))?.to_le_bytes());
        let mut stack = Covariant::new(Vec::with_capacity(args.len()), alloc);
        let mut kids = Covariant::new(Vec::new(), alloc);
        for &a in args.iter().rev() {
            stack.push(a);
        }
        let mut steps = 0usize;
        while let Some(at) = stack.pop() {
            steps += 1;
            if steps > MAX_TY_WALK {
                return Err(fail("inline for specialization type arguments exceeded traversal bound"));
            }
            let node = tys.node(at).map_err(|_| fail("missing type node while keying inline for specialization"))?;
            match node {
                PNode::Bool => { h.update(&[1]); }
                PNode::Char => { h.update(&[2]); }
                PNode::Int(i) => {
                    h.update(&[3, i.code_u8()]);
                }
                PNode::Uint(u) => {
                    h.update(&[4, u.code_u8()]);
                }
                PNode::Float(f) => {
                    let tag = match f {
                        tc::FloatTy::F16 => 0u8,
                        tc::FloatTy::F32 => 1,
                        tc::FloatTy::F64 => 2,
                        tc::FloatTy::F128 => 3,
                    };
                    h.update(&[5, tag]);
                }
                PNode::Str => { h.update(&[6]); }
                PNode::Never => { h.update(&[7]); }
                PNode::Tuple(l) => {
                    h.update(&[8]);
                    h.update(&l.len.to_le_bytes());
                }
                PNode::Record(s, l) => {
                    h.update(&[9]);
                    h.update(&s.0.to_le_bytes());
                    h.update(&l.len.to_le_bytes());
                }
                PNode::Union(l) => {
                    h.update(&[10]);
                    h.update(&l.len.to_le_bytes());
                }
                PNode::Ref(m, _) => {
                    let tag = match m {
                        Mutbl::Not => 0u8,
                        Mutbl::Mut => 1,
                    };
                    h.update(&[11, tag]);
                }
                PNode::Ptr(m, _) => {
                    let tag = match m {
                        Mutbl::Not => 0u8,
                        Mutbl::Mut => 1,
                    };
                    h.update(&[12, tag]);
                }
                PNode::Array(_, _) => { h.update(&[13]); }
                PNode::Slice(_) => { h.update(&[14]); }
                PNode::Adt(k, l) => {
                    h.update(&[15]);
                    h.update(&k.0.to_le_bytes());
                    h.update(&l.len.to_le_bytes());
                }
                PNode::FnDef(k, l) => {
                    h.update(&[16]);
                    h.update(&k.0.to_le_bytes());
                    h.update(&l.len.to_le_bytes());
                }
                PNode::FnPtr(l, header) => {
                    h.update(&[17, header.bits()]);
                    h.update(&l.len.to_le_bytes());
                }
                PNode::ConstValue { bits, .. } => {
                    h.update(&[18]);
                    h.update(&bits.to_le_bytes());
                }
                PNode::Opaque(k, l) => {
                    h.update(&[19]);
                    h.update(&k.0.to_le_bytes());
                    h.update(&l.len.to_le_bytes());
                }
                PNode::Closure { owner, ordinal, args } => {
                    h.update(&[20]);
                    h.update(&owner.0.to_le_bytes());
                    h.update(&ordinal.to_le_bytes());
                    h.update(&args.len.to_le_bytes());
                }
                PNode::Alias { trait_, name, args } => {
                    h.update(&[21]);
                    h.update(&trait_.0.to_le_bytes());
                    h.update(&name.0.to_le_bytes());
                    h.update(&args.len.to_le_bytes());
                }
                PNode::OutRef(_) => { h.update(&[22]); }
                PNode::Pat(_, ranges) => {
                    h.update(&[23]);
                    h.update(&ranges.len.to_le_bytes());
                }
                PNode::Future(expr, _, _) => {
                    h.update(&[24]);
                    h.update(&expr.0.to_le_bytes());
                }
                PNode::Coroutine { owner, ordinal, args } => {
                    h.update(&[25]);
                    h.update(&owner.0.to_le_bytes());
                    h.update(&ordinal.to_le_bytes());
                    h.update(&args.len.to_le_bytes());
                }
                PNode::Param(ix) => {
                    h.update(&[26]);
                    h.update(&ix.to_le_bytes());
                }
                PNode::ConstParam(ix) => {
                    h.update(&[27]);
                    h.update(&ix.to_le_bytes());
                }
                PNode::Dynamic(l) => {
                    h.update(&[28]);
                    h.update(&l.len.to_le_bytes());
                }
                PNode::ExTrait(k, l) => {
                    h.update(&[29]);
                    h.update(&k.0.to_le_bytes());
                    h.update(&l.len.to_le_bytes());
                }
                PNode::ExProj { trait_, name, args, .. } => {
                    h.update(&[30]);
                    h.update(&trait_.0.to_le_bytes());
                    h.update(&name.0.to_le_bytes());
                    h.update(&args.len.to_le_bytes());
                }
                PNode::ExAuto(k) => {
                    h.update(&[31]);
                    h.update(&k.0.to_le_bytes());
                }
                PNode::Foreign(k) => {
                    h.update(&[32]);
                    h.update(&k.0.to_le_bytes());
                }
                PNode::Infer => { h.update(&[33]); }
                PNode::Error => { h.update(&[34]); }
            }
            kids.clear();
            tys.children_of(node, &mut TypeChildren { out: &mut kids, alloc })
                .map_err(|_| fail("missing type list while keying inline for specialization"))?;
            if steps.saturating_add(stack.len()).saturating_add(kids.len()) > MAX_TY_WALK {
                return Err(fail("inline for specialization type arguments exceeded traversal bound"));
            }
            for &c in kids.iter().rev() {
                stack.push(c);
            }
        }
        let id = h.finish();
        let mut bytes = [0u8; 16];
        for (byte, &part) in bytes.iter_mut().zip(id.0.iter()) {
            *byte = part;
        }
        Ok(ItemKey(u128::from_le_bytes(bytes)))
    }
}

/// Inserts a monomorphized `FnHead` + empty `Preds` into `r.store` under `spec_key`.
fn install_spec_head<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    orig_key: ItemKey,
    spec_key: ItemKey,
    concrete_args: &[PTy],
    override_text: Option<&'n str>,
) -> Result<blaze_id::ItemKey, CheckFail> {
    r.store.inline_for_ran = true;
    let alloc = r.store.tys.alloc();
    if override_text.is_none() && r.store.fns.contains_key(&spec_key) {
        let lib = r
            .store
            .fns
            .get(&spec_key)
            .map(|h| h.lib)
            .ok_or(CheckFail::InlineFor {
                owner: orig_key,
                at: tc::Range { start: 0, end: 0 },
                why: "missing specialized fn head",
            })?;
        return Ok(lib);
    }
    let (lib, text, text_prefix, container, self_param, header, c_variadic, qualifiers, cost,
        effects, open_effect_base, module, raw_inputs, input_names, positional_opt_out, using_params, explicit_empty_using,
        fn_ptr_effects, raw_output, raw_self) = {
        let Some(orig) = r.store.fns.get(&orig_key) else {
            return Err(CheckFail::InlineFor {
                owner: orig_key,
                at: tc::Range { start: 0, end: 0 },
                why: "generic inline for function has no head in store",
            });
        };
        let raw_inputs = with alloc = alloc {
            Covariant::new(Vec::from_slice(&orig.inputs), alloc)
        };
        (
            orig.lib,
            override_text.unwrap_or(orig.text),
            orig.text_prefix,
            orig.container,
            orig.self_param,
            orig.header,
            orig.c_variadic,
            orig.qualifiers,
            orig.cost,
            orig.effects,
            orig.open_effect_base,
            orig.module,
            raw_inputs,
            OwnedVec::from_slice_in(&orig.input_names, alloc),
            OwnedVec::from_slice_in(&orig.positional_opt_out, alloc),
            OwnedVec::from_slice_in(&orig.using_params, alloc),
            orig.explicit_empty_using,
            OwnedVec::from_slice_in(&orig.fn_ptr_effects, alloc),
            orig.output,
            orig.self_,
        )
    };
    let mut head = FnHead {
        lib,
        text,
        text_prefix,
        text_inline: override_text.is_some(),
        container,
        parent: 0,
        own: 0,
        declared: 0,
        self_param,
        header,
        c_variadic,
        qualifiers,
        const_unstable: None,
        allow_const_fn_unstable: OwnedVec::new_in(alloc),
        cost,
        effects,
        open_effect_base,
        linear_type_params: 0,
        consumes_params: 0,
        param_views: OwnedVec::new_in(alloc),
        fn_ptr_effects,
        effect_type_params: OwnedVec::new_in(alloc),
        legacy_const_generics: OwnedVec::new_in(alloc),
        inputs: OwnedVec::with_capacity_in(raw_inputs.len(), alloc),
        input_names,
        positional_opt_out,
        output: raw_output,
        using_params,
        explicit_empty_using,
        return_regions: OwnedVec::new_in(alloc),
        param_regions: OwnedVec::new_in(alloc),
        has_body: true,
        module,
        params: OwnedVec::new_in(alloc),
        consts: OwnedVec::new_in(alloc),
        bounds: OwnedVec::new_in(alloc),
        self_: SelfTy::None,
        self_assoc: OwnedVec::new_in(alloc),
    };
    for &inp in raw_inputs.iter() {
        let sub = r.store.tys.subst(inp, concrete_args).map_err(|error| CheckFail::Check {
            owner: orig_key,
            error,
        })?;
        head.inputs.push_in(sub);
    }
    head.output = r
        .store
        .tys
        .subst(raw_output, concrete_args)
        .map_err(|error| CheckFail::Check { owner: orig_key, error })?;
    head.self_ = match raw_self {
        SelfTy::None => SelfTy::None,
        SelfTy::Trait(_) => match concrete_args.first().copied() {
            Some(self_ty) => SelfTy::Ty(self_ty, None),
            None => SelfTy::None,
        },
        SelfTy::Ty(t, tr) => {
            let sub_t = r
                .store
                .tys
                .subst(t, concrete_args)
                .map_err(|error| CheckFail::Check { owner: orig_key, error })?;
            let sub_tr = match tr {
                None => None,
                Some((k, list)) => {
                    let raw_tr = with alloc = alloc {
                        let args = r.store.tys.view().list(list).unwrap_or(&[]);
                        Covariant::new(Vec::from_slice(args), alloc)
                    };
                    let mut out_tr = with alloc = alloc {
                        Covariant::new(Vec::with_capacity(raw_tr.len()), alloc)
                    };
                    for &item_ty in raw_tr.iter() {
                        let s = r
                            .store
                            .tys
                            .subst(item_ty, concrete_args)
                            .map_err(|error| CheckFail::Check { owner: orig_key, error })?;
                        with alloc = alloc {
                            out_tr.push(s);
                        }
                    }
                    let interned = r
                        .store
                        .tys
                        .intern_list(&out_tr)
                        .map_err(|error| CheckFail::Check { owner: orig_key, error })?;
                    Some((k, interned))
                }
            };
            SelfTy::Ty(sub_t, sub_tr)
        }
    };
    let failed = |error| CheckFail::Head { owner: orig_key, error: super::heads::HeadError::rows(Want::Fn(lib), error) };
    let prev = r.store.fns.push_override(spec_key, head).map_err(failed)?;
    if let Err(error) = r.store.preds.insert(spec_key, Preds::new_in(RegionScope::new_in(alloc))) {
        r.store.fns.restore_override(spec_key, prev);
        return Err(failed(error));
    }
    Ok(lib)
}

/// Specializes a single generic `inline for` function `orig_key` at already-imported
/// `args` (interned in `r.store.tys`), unrolling and checking its monomorphized body.
fn specialize_one_imported<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    prepared: &Prepares<'n>,
    orig_key: ItemKey,
    args: &[PTy],
) -> Result<SpecializedBody<'n>, CheckFail> {
    let alloc = r.store.work_alloc();
    let spec_key = synth_spec_key(orig_key, args, r.store.tys.view(), alloc)?;
    let lib = install_spec_head(r, orig_key, spec_key, args, None)?;
    let orig_text = r
        .store
        .fns
        .get(&orig_key)
        .map(|h| h.text)
        .ok_or(CheckFail::InlineFor {
            owner: orig_key,
            at: tc::Range { start: 0, end: 0 },
            why: "generic inline for function has no source text",
        })?;
    let mut spec_body = lower_body_with_text(
        r.names,
        prepared,
        r.keys,
        r.store,
        lib,
        spec_key,
        orig_text,
        Some((orig_key, args)),
        None,
    )
    .map_err(|_| CheckFail::InlineFor {
        owner: orig_key,
        at: tc::Range { start: 0, end: 0 },
        why: "lowering specialized generic inline for body failed",
    })?;
    let mut spec_checked = unroll_concrete_body(r, prepared, &mut spec_body)?;
    if !super::program::publish_exec(&mut spec_body, &mut spec_checked, alloc)? {
        return Err(CheckFail::InlineFor {
            owner: orig_key,
            at: tc::Range { start: 0, end: 0 },
            why: "a verification function cannot be specialized for execution",
        });
    }
    // Update `spec_head.text` so `FnFacts::text` and `symbols_of` see the expanded text.
    if let Some(exp) = spec_body.expanded_text {
        // Its failure stops the body: a head left with the unexpanded text is another fn's.
        install_spec_head(r, orig_key, spec_key, args, Some(exp))?;
    }
    Ok(SpecializedBody {
        orig: orig_key,
        args: OwnedVec::from_slice_in(args, alloc),
        spec_key,
        body: spec_body,
        checked: spec_checked,
    })
}

/// Specializes a single generic `inline for` function `orig_key` on demand at concrete
/// `ground_args` (interned in `ground_tys`), unrolling all now-concrete `inline for` loops
/// and checking the resulting monomorphic body. Returns `Ok(None)` if `ground_args` is empty
/// or contains a non-ground type.
pub fn specialize_one_generic_inline_for<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    prepared: &Prepares<'n>,
    orig_key: ItemKey,
    ground_tys: PTys<'_>,
    ground_args: &[PTy],
) -> Result<Option<SpecializedBody<'n>>, CheckFail> {
    if ground_args.is_empty() {
        return Ok(None);
    }
    r.store.inline_for_ran = true;
    let alloc = r.store.work_alloc();
    with alloc = alloc {
        let mut args = Covariant::new(Vec::with_capacity(ground_args.len()), alloc);
        for &raw in ground_args {
            let Some(copied) = copy_ty_into(ground_tys, raw, &mut r.store.tys, None, alloc) else {
                return Ok(None);
            };
            if !is_ground_ty(r.store.tys.view(), copied, alloc) {
                return Ok(None);
            }
            args.push(copied);
        }
        specialize_one_imported(r, prepared, orig_key, &args).map(Some)
    }
}

type ConcreteCall = (ItemKey, Covariant<'static, Vec<PTy>>);

/// When `callee` is `PartialEq::eq`, `Hash::hash`, or `Debug::fmt` at concrete ground `args`
/// whose `Self` is a Blaze-edition all-`pub` struct with no explicit impl (`resolve_instance_full`
/// returned `None`), returns the `bstd`-owned `#[blaze::auto_pub_struct(..)]` `inline for` hook
/// and its concrete type arguments so eager `Front2Program` specializes it on demand too.
fn auto_struct_inline_hook<'n>(
    r: &mut Records<'_, 'n>,
    callee: ItemKey,
    args: &[PTy],
    generic_inline: &Set<ItemKey>,
    alloc: Alloc<'static>,
) -> Result<Option<(ItemKey, Covariant<'static, Vec<PTy>>)>, CheckFail> {
    let Some(&me) = args.first() else { return Ok(None) };
    let Ok(PNode::Adt(adt_k, _)) = r.store.tys.view().node(me) else {
        return Ok(None);
    };
    let flags = r.store.auto_pub_flags(r.names, r.keys, adt_k);
    if !flags.has(super::heads::AutoPubFlags::STRUCTURAL) {
        return Ok(None);
    }
    let paths = crate::resolve::Paths { names: r.names };
    let trait_fn = |li: tc::LangItem, name: &str| -> Option<ItemKey> {
        let lib = super::langs::find(r.index, paths, li).ok().flatten()?;
        let trait_key = super::keys::checker_of(lib);
        r.keys.filed_member(trait_key, super::keys::MemberKind::Fn, name)
    };
    let (hook_lang, hook_slice): (&str, &[PTy]) =
        if trait_fn(tc::LangItem::PartialEq, "eq") == Some(callee) {
            let [lhs, rhs] = args else { return Ok(None) };
            if lhs != rhs || flags.has(super::heads::AutoPubFlags::NO_PARTIAL_EQ) {
                return Ok(None);
            }
            ("blaze_auto_partial_eq", core::slice::from_ref(lhs))
        } else if trait_fn(tc::LangItem::Hash, "hash") == Some(callee) {
            if args.len() != 2 || flags.has(super::heads::AutoPubFlags::NO_HASH) {
                return Ok(None);
            }
            ("blaze_auto_hash", args)
        } else if trait_fn(tc::LangItem::FmtDebug, "fmt") == Some(callee) {
            if args.len() != 1 || flags.has(super::heads::AutoPubFlags::NO_DEBUG) {
                return Ok(None);
            }
            ("blaze_auto_debug_fmt", args)
        } else {
            return Ok(None);
        };
    let Some(hook_lib) = r.index.lang(hook_lang) else { return Ok(None) };
    let hook_item = r.keys.file_asked_key(r.names, hook_lib)
        .map_err(|clash| CheckFail::Head { owner: callee, error: super::heads::HeadError::key(clash) })?;
    if !generic_inline.contains(&hook_item) {
        return Ok(None);
    }
    let hook_args = with alloc = alloc { Covariant::new(Vec::from_slice(hook_slice), alloc) };
    Ok(Some((hook_item, hook_args)))
}

/// Discovers every concrete call `(callee, concrete_args)` targeting any reached generic
/// `inline for` function, specializes & unrolls each concrete instance, and reaches all newly
/// discovered callees into `census`.
pub fn specialize_generic_inline_fors<'n>(
    r: &mut Records<'_, 'n>,
    prepared: &Prepares<'n>,
    mains: &[Body<'n>],
    main_checked: &[Option<Checked<'static>>],
    census: &mut Census<'n>,
) -> Result<OwnedVec<'static, SpecializedBody<'n>>, CheckFail> {
    let alloc = r.store.work_alloc();
    with alloc = alloc {
        let mut generic_inline = Covariant::new(Set::new(), alloc);
        for m in mains.iter() {
            if !m.typeck.inline_fors.is_empty() {
                generic_inline.insert(m.owner);
            }
        }
        for (b, _) in census.bodies.iter() {
            if !b.typeck.inline_fors.is_empty() {
                generic_inline.insert(b.owner);
            }
        }
        let mut out: OwnedVec<'static, SpecializedBody<'n>> = OwnedVec::new_in(alloc);
        if generic_inline.is_empty() {
            return Ok(out);
        }

        // Track already-seen reached fns & bodies so merging sub-censuses never duplicates rows.
        let mut seen_fns = Covariant::new(Set::new(), alloc);
        let mut seen_bodies = Covariant::new(Set::new(), alloc);
        for m in mains.iter() {
            seen_fns.insert(m.owner);
            seen_bodies.insert(m.owner);
        }
        for (k, _) in census.fns.iter() {
            seen_fns.insert(*k);
        }
        for (b, _) in census.bodies.iter() {
            seen_bodies.insert(b.owner);
        }

        // Concrete instances of generic functions already queued/processed (including transitive wrappers).
        let mut concrete_calls = Covariant::new(Vec::new(), alloc);

        let add_call = |calls: &mut Vec<ConcreteCall>,
                        tys: PTys<'_>,
                        callee: ItemKey,
                        args: Covariant<'static, Vec<PTy>>| {
            if args.is_empty() {
                return;
            }
            for &(k, ref existing) in calls.iter() {
                if k == callee && args_equal(tys, &args, tys, existing, alloc) {
                    return;
                }
            }
            with alloc = alloc {
                calls.push((callee, args));
            }
        };

        // Helper: extract all ground calls from one checked body (optionally substituting caller_args).
        let collect_calls = |store_tys: &mut PortableTys<'static>,
                             checked: &Checked<'static>,
                             caller_args: Option<&[PTy]>,
                             calls: &mut Vec<ConcreteCall>| {
            with alloc = alloc {
                let items = checked.callees.column::<1>();
                let arg_lists = checked.callees.column::<2>();
                let from_tys = checked.types.view();
                for (&callee, &list) in items.iter().zip(arg_lists.iter()) {
                    let Ok(raw_args) = from_tys.list(list) else { continue };
                    if raw_args.is_empty() {
                        continue;
                    }
                    let mut imported = Covariant::new(Vec::with_capacity(raw_args.len()), alloc);
                    let mut all_ground = true;
                    for &raw in raw_args {
                        let Some(copied) = copy_ty_into(from_tys, raw, store_tys, caller_args, alloc) else {
                            all_ground = false;
                            break;
                        };
                        if !is_ground_ty(store_tys.view(), copied, alloc) {
                            all_ground = false;
                            break;
                        }
                        imported.push(copied);
                    }
                    if all_ground {
                        add_call(calls, store_tys.view(), callee, imported);
                    }
                }
            }
        };

        // Seed from concrete roots and concrete reached bodies.
        for (m, c) in mains.iter().zip(main_checked.iter()) {
            if let Some(c) = c {
                let is_generic = r.store.fns.get(&m.owner).is_some_and(|h| h.parent + h.own > 0);
                if !is_generic {
                    collect_calls(&mut r.store.tys, c, None, &mut concrete_calls);
                }
            }
        }
        for (b, c) in census.bodies.iter() {
            let is_generic = r.store.fns.get(&b.owner).is_some_and(|h| h.parent + h.own > 0);
            if !is_generic {
                collect_calls(&mut r.store.tys, c, None, &mut concrete_calls);
            }
        }

        let mut processed = 0usize;
        for _round in 0..MAX_SPEC_ROUNDS {
            if processed >= concrete_calls.len() {
                break;
            }
            let batch_end = concrete_calls.len();
            for idx in processed..batch_end {
                let Some((callee, args)) = concrete_calls.as_slice().get(idx) else { continue };
                let callee = *callee;
                if generic_inline.contains(&callee) {
                    let already = out.iter().any(|s| {
                        s.orig == callee
                            && args_equal(r.store.tys.view(), &s.args, r.store.tys.view(), args, alloc)
                    });
                    if already {
                        continue;
                    }
                    let SpecializedBody { orig: _, args: args_copy, spec_key, body: spec_body, checked: mut spec_checked } =
                        specialize_one_imported(r, prepared, callee, args)?;
                    // Reach every newly discovered callee from the specialized unrolled body.
                    let sub_census = {
                        let view = spec_body.lowered.view();
                        let spell = Spelling::of(&view).map_err(|_| CheckFail::InlineFor {
                            owner: callee,
                            at: tc::Range { start: 0, end: 0 },
                            why: "spelling specialized inline for body failed",
                        })?;
                        let scope = spec_body.scope(&spell);
                        reach(
                            r,
                            prepared,
                            spec_body.owner,
                            First::CheckedBody(&spec_body, &mut spec_checked),
                            &scope,
                        )
                    };
                    collect_calls(&mut r.store.tys, &spec_checked, None, &mut concrete_calls);
                    for (k, outcome) in sub_census.fns {
                        if k == spec_key {
                            continue;
                        }
                        if seen_fns.insert(k) {
                            census.fns.push((k, outcome));
                        }
                    }
                    for (b, c) in sub_census.bodies {
                        if b.owner == spec_key {
                            continue;
                        }
                        if !b.typeck.inline_fors.is_empty() {
                            generic_inline.insert(b.owner);
                        }
                        let is_generic = r.store.fns.get(&b.owner).is_some_and(|h| h.parent + h.own > 0);
                        if !is_generic {
                            collect_calls(&mut r.store.tys, &c, None, &mut concrete_calls);
                        }
                        if seen_bodies.insert(b.owner) {
                            census.bodies.push((b, c));
                        }
                    }
                    census.recipes.extend(sub_census.recipes);
                    census.edges.extend(sub_census.edges);
                    out.push_in(SpecializedBody {
                        orig: callee,
                        args: args_copy,
                        spec_key,
                        body: spec_body,
                        checked: spec_checked,
                    });
                } else {
                    let args = Covariant::new(Vec::from_slice(args), alloc);
                    // If `callee` is a trait method at concrete ground args, resolve it to its
                    // selected impl method so blanket impls with `inline for` specialize cleanly.
                    if let Some((impl_item, impl_args)) = resolve_instance_full(r, callee, &args)? {
                        if !impl_args.is_empty() {
                            let imported = Covariant::new(Vec::from_slice(&impl_args), alloc);
                            add_call(&mut concrete_calls, r.store.tys.view(), impl_item, imported);
                        }
                    } else if let Some((hook_item, hook_args)) =
                        auto_struct_inline_hook(r, callee, &args, &generic_inline, alloc)?
                    {
                        add_call(&mut concrete_calls, r.store.tys.view(), hook_item, hook_args);
                    }
                    // Propagate concrete args through generic wrapper functions (e.g. `wrapper<U>` -> `score_all<U>`).
                    let found_checked = census
                        .bodies
                        .iter()
                        .find(|(b, _)| b.owner == callee)
                        .map(|(_, c)| c);
                    if let Some(c) = found_checked {
                        collect_calls(&mut r.store.tys, c, Some(&args), &mut concrete_calls);
                    }
                }
            }
            processed = batch_end;
        }

        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        AggShape, Alloc, Covariant, FieldLayouts, FieldSpec, InlineForKind, InlineForSpellings,
        ItemKey, Mutbl, PNode, PTy, PortableTys, ReflectionFacts, String, Vec, fields_meta_site,
        format_into, parse_tag_attr_str, render_fields_unrolled, render_zip_unrolled,
        retain_outermost_sites, synth_spec_key, tc, with_adt_spellings, write_ascii_lower,
        write_kebab_case, write_screaming_case, write_snake_case, zip_fields_match,
    };
    use crate::refusal::SourceFile;
    use crate::run::{NewFront, RunError, run};
    use blaze_typeck::zir::{Refused, Types, no_const_arg, to_typeck};
    use blaze_zir::body::{
        Cfg, CfgAnswer, ConstIdx, Edition, ExprId, NoModule, TypeId, ZirBodyView, lower_body,
    };

    pub(super) enum Work {
        Head,
        HeadHit,
        Name,
        Layout,
        Tag,
    }

    #[thread_local]
    static WORK: core::cell::Cell<[usize; 5]> = core::cell::Cell::new([0; 5]);

    pub(super) fn count(kind: Work) {
        let mut work = WORK.get();
        let index = match kind {
            Work::Head => 0,
            Work::HeadHit => 1,
            Work::Name => 2,
            Work::Layout => 3,
            Work::Tag => 4,
        };
        work[index] += 1;
        WORK.set(work);
    }

    struct NoCfg;

    impl Cfg for NoCfg {
        fn atom(&mut self, _: &str, _: Option<&str>) -> CfgAnswer {
            CfgAnswer::No
        }
    }

    struct DummyTypes;

    impl Types for DummyTypes {
        fn ty(&mut self, _view: &ZirBodyView<'_>, _t: TypeId, tys: &mut PortableTys<'_>) -> Result<PTy, Refused> {
            tys.intern(PNode::Infer).map_err(Refused::Check)
        }

        fn repeat_len(&mut self, _view: &ZirBodyView<'_>, _len: ExprId) -> Result<u64, Refused> {
            Ok(0)
        }

        fn const_arg(&mut self, view: &ZirBodyView<'_>, c: ConstIdx, _tys: &mut PortableTys<'_>) -> Result<PTy, Refused> {
            Err(no_const_arg(view, c))
        }
    }

    fn make_field<'a>(name: &str, alloc: Alloc<'a>) -> FieldSpec<'a> {
        with alloc = alloc {
            FieldSpec {
                name: Covariant::new(String::from_str(name), alloc),
                access: Covariant::new(String::from_str(name), alloc),
                ty_name: Covariant::new(String::from_str("u32"), alloc),
                size: 4,
                align: 4,
                type_tag: "u32",
            }
        }
    }

    const NEW_FRONT: NewFront<'static> = NewFront {
        package: "ladder",
        edition: "blaze-2026.11",
        shelf: None,
        overflow: blaze_build::OverflowChecks::Off,
    };

    const ZIP_HEAD: &str = "#![blaze::records]
#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = \"sized\"]
trait Sized {}

#[lang = \"panic_bounds_check\"]
fn panic_bounds_check(_index: usize, _len: usize) -> ! {
    loop {}
}

#[lang = \"copy\"]
trait Copy {}

impl Copy for u8 {}
impl Copy for u32 {}
impl Copy for i32 {}
impl Copy for usize {}
impl Copy for bool {}
";

    fn run_zip(body: &str) -> Result<u8, RunError> {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let src = with alloc = alloc {
            let mut out = Covariant::new(String::with_capacity(ZIP_HEAD.len() + body.len()), alloc);
            out.push_str(ZIP_HEAD);
            out.push_str(body);
            out
        };
        let files = [SourceFile { path: "src/main.rs", text: src.as_str() }];
        run(&files, "src/main.rs", None, NEW_FRONT, heap.shared())
    }

    #[test]
    fn inline_for_reuses_named_fields_and_enum_heads_without_unused_metadata() {
        WORK.set([0; 5]);
        let mut spellings = InlineForSpellings::new();
        let got = with_adt_spellings(&mut spellings, || run_zip(
            r#"
struct Point<T> { x: T }
enum Mode { A, B }

fn count(p: &Point<u32>) -> u32 {
    let mut total = 0u32;
    inline for (_, value) in p { total = total + *value; }
    inline for { index } in variants::<Mode>() { total = total + index as u32; }
    total
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let p = Point { x: 7 };
    let mut total = count(&p);
    inline for (_, value) in &p { total = total + *value; }
    inline for { index } in variants::<Mode>() { total = total + index as u32; }
    total as i32
}
"#,
        ));
        assert!(matches!(got, Ok(16)), "unexpected result: {got:?}");
        assert_eq!(WORK.get(), [2, 2, 0, 0, 0]);
    }

    #[test]
    fn inline_for_computes_only_the_requested_field_metadata() {
        let cases = [
            ("f.index", [1, 0, 0, 0, 0]),
            ("f.ty_name", [1, 0, 2, 0, 0]),
            // One field query. T is substituted with u32 before layout,
            // so the argument no longer needs a separate size/align query.
            ("f.size", [1, 0, 0, 1, 0]),
            ("f.align", [1, 0, 0, 1, 0]),
            ("f.type_tag", [1, 0, 0, 0, 2]),
        ];
        let alloc = blaze_own::testing::heap().alloc();
        for (expr, expected) in cases {
            let src = with alloc = alloc {
                let mut src = Covariant::new(String::new(), alloc);
                format_into(&mut src, format_args!(
                    "struct Point<T> {{ x: T }}
                    #[unsafe(no_mangle)]
                    pub extern \"C\" fn main() -> i32 {{
                        inline for f in fields::<Point<u32>>() {{ let _ = {expr}; }}
                        0
                    }}"
                ));
                src
            };
            WORK.set([0; 5]);
            let got = run_zip(src.as_str());
            assert!(matches!(got, Ok(0)), "{expr}: {got:?}");
            assert_eq!(WORK.get(), expected, "{expr}");
        }
    }

    #[test]
    fn inline_for_outermost_preserves_strict_containment_and_site_order() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let spans = [
                (0, 8, 11),   // Crosses the end of the interval starting at 2.
                (1, 3, 5),    // Nested.
                (2, 2, 10),   // Outermost, despite appearing after its child.
                (3, 2, 8),    // Same start as its parent.
                (4, 9, 11),   // Same end as its parent.
                (5, 2, 10),   // Equal intervals both survive.
                (6, 11, 12),  // Touches the end of another interval.
                (7, 14, 14),  // Empty interval outside all others.
                (8, 15, 17),  // Disjoint.
            ];
            let mut sites = Covariant::new(Vec::new(), alloc);
            sites.extend_from_iter(spans);
            retain_outermost_sites(&mut sites);
            let expected = spans.iter().copied().filter(|&(_, start, end)| {
                !spans.iter().any(|&(_, other_start, other_end)| {
                    other_start <= start && end <= other_end
                        && (other_start < start || end < other_end)
                })
            });
            assert!(sites.iter().copied().eq(expected));
        }
    }

    #[test]
    fn zip_fields_lowers_and_renders_all_forms() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let text = "fn f(lhs: i32, rhs: i32) {
    inline for (a, b) in zip_fields(lhs, rhs) { a; b; }
    inline for (name, x, y) in zip_fields(&mut lhs, &rhs) { name; x; y; }
    inline for bad in zip_fields(lhs, rhs) { bad; }
}";
        let mut cfg = NoCfg;
        let mut values = NoModule;
        let Ok(lowered) = lower_body(text, Edition::E2024, &mut cfg, &mut values, alloc) else {
            assert!(false, "lower_body failed");
            return;
        };
        let view = lowered.view();
        let mut tys = PortableTys::new_in(alloc);
        let mut dt = DummyTypes;
        let Ok(tb) = (with alloc = alloc { to_typeck(&view, ItemKey(1), &mut tys, &mut dt) }) else {
            assert!(false, "to_typeck failed");
            return;
        };
        assert_eq!(tb.inline_fors.len(), 3);

        // Site 0: `(a, b)` in `zip_fields(lhs, rhs)`
        let Some(&site0) = tb.inline_fors.first() else {
            assert!(false, "missing site 0");
            return;
        };
        let InlineForKind::Zip { lhs: lhs0, rhs: rhs0 } = site0.kind else {
            assert!(false, "expected Zip kind for site 0");
            return;
        };
        assert!(matches!(tb.exprs.get(site0.iter.ix()), Some(tc::Expr::Missing)));
        let Some(tc::Expr::Block { stmts, tail: None, .. }) = tb.exprs.get(site0.expr.ix()) else {
            assert!(false, "expected wired 2-stmt probe block");
            return;
        };
        assert_eq!(stmts.len, 2);

        let fields = [make_field("x", alloc), make_field("y", alloc)];

        // `&T` + `&T`
        let rendered_ref = render_zip_unrolled(
            &view,
            site0,
            lhs0,
            rhs0,
            Some(Mutbl::Not),
            Some(Mutbl::Not),
            &fields,
            0,
            0,
            alloc,
        );
        assert_eq!(
            rendered_ref.as_ref().map(|s| s.as_str()),
            Ok("{ let __blaze_inline_lhs_0_0 = (lhs); let __blaze_inline_rhs_0_0 = (rhs); { let a = &(*__blaze_inline_lhs_0_0).x; let b = &(*__blaze_inline_rhs_0_0).x; { a; b; } } { let a = &(*__blaze_inline_lhs_0_0).y; let b = &(*__blaze_inline_rhs_0_0).y; { a; b; } } }")
        );

        // By-value `T` + `T`
        let rendered_val = render_zip_unrolled(&view, site0, lhs0, rhs0, None, None, &fields, 0, 1, alloc);
        assert_eq!(
            rendered_val.as_ref().map(|s| s.as_str()),
            Ok("{ let __blaze_inline_lhs_0_1 = (lhs); let __blaze_inline_rhs_0_1 = (rhs); { let a = __blaze_inline_lhs_0_1.x; let b = __blaze_inline_rhs_0_1.x; { a; b; } } { let a = __blaze_inline_lhs_0_1.y; let b = __blaze_inline_rhs_0_1.y; { a; b; } } }")
        );

        // Zero-field aggregate
        let rendered_empty = render_zip_unrolled(&view, site0, lhs0, rhs0, None, None, &[], 0, 2, alloc);
        assert_eq!(
            rendered_empty.as_ref().map(|s| s.as_str()),
            Ok("{ let _ = (lhs); let _ = (rhs); }")
        );

        // Site 1: `(name, x, y)` in `zip_fields(&mut lhs, &rhs)` with mixed mutability
        let Some(&site1) = tb.inline_fors.get(1) else {
            assert!(false, "missing site 1");
            return;
        };
        let InlineForKind::Zip { lhs: lhs1, rhs: rhs1 } = site1.kind else {
            assert!(false, "expected Zip kind for site 1");
            return;
        };
        let rendered_named = render_zip_unrolled(
            &view,
            site1,
            lhs1,
            rhs1,
            Some(Mutbl::Mut),
            Some(Mutbl::Not),
            &fields,
            1,
            0,
            alloc,
        );
        assert_eq!(
            rendered_named.as_ref().map(|s| s.as_str()),
            Ok("{ let __blaze_inline_lhs_1_0 = (&mut lhs); let __blaze_inline_rhs_1_0 = (&rhs); { let name: &'static str = \"x\"; let x = &mut (*__blaze_inline_lhs_1_0).x; let y = &(*__blaze_inline_rhs_1_0).x; { name; x; y; } } { let name: &'static str = \"y\"; let x = &mut (*__blaze_inline_lhs_1_0).y; let y = &(*__blaze_inline_rhs_1_0).y; { name; x; y; } } }")
        );

        // Site 2: invalid 1-binding pattern rejected
        let Some(&site2) = tb.inline_fors.get(2) else {
            assert!(false, "missing site 2");
            return;
        };
        let InlineForKind::Zip { lhs: lhs2, rhs: rhs2 } = site2.kind else {
            assert!(false, "expected Zip kind for site 2");
            return;
        };
        let rendered_bad = render_zip_unrolled(&view, site2, lhs2, rhs2, None, None, &fields, 0, 0, alloc);
        assert!(rendered_bad.is_err());

        // `zip_fields_match` checks aggregate shape and field names
        assert!(zip_fields_match(AggShape::Tuple(2), &fields, AggShape::Tuple(2), &fields));
        assert!(!zip_fields_match(AggShape::Tuple(2), &fields, AggShape::Tuple(3), &fields));
        assert!(!zip_fields_match(AggShape::Struct(ItemKey(1)), &fields, AggShape::Struct(ItemKey(2)), &fields));
    }

    #[test]
    fn zip_fields_generic_eq_diff_copy_and_by_value_run() {
        let got = run_zip(
            "
#[repr(C)]
struct Words {
    data: usize,
    len: usize,
}
impl Copy for Words {}
union Wide {
    s: &'static str,
    words: Words,
}
fn str_len(s: &'static str) -> u32 {
    unsafe { Wide { s }.words.len as u32 }
}

trait EqVal {
    fn eq_val(&self, other: &Self) -> bool;
}

trait CopyFrom {
    fn copy_from(&mut self, src: &Self);
}

trait TakeDiff {
    fn take_diff(self, other: Self) -> u32;
}

struct A(u32);
struct B(u32);
struct C(u32);

impl EqVal for A {
    fn eq_val(&self, other: &A) -> bool { self.0 == other.0 }
}
impl EqVal for B {
    fn eq_val(&self, other: &B) -> bool { self.0 == other.0 }
}
impl EqVal for C {
    fn eq_val(&self, other: &C) -> bool { self.0 == other.0 }
}

impl CopyFrom for A {
    fn copy_from(&mut self, src: &A) { self.0 = src.0; }
}
impl CopyFrom for B {
    fn copy_from(&mut self, src: &B) { self.0 = src.0; }
}

impl TakeDiff for A {
    fn take_diff(self, other: A) -> u32 { if self.0 >= other.0 { self.0 - other.0 } else { other.0 - self.0 } }
}
impl TakeDiff for B {
    fn take_diff(self, other: B) -> u32 { if self.0 >= other.0 { self.0 - other.0 } else { other.0 - self.0 } }
}

struct Named {
    alpha: A,
    beta: B,
}

struct Pair(A, B);

struct Empty;

fn eq_all<T>(lhs: &T, rhs: &T) -> bool {
    inline for (a, b) in zip_fields(lhs, rhs) {
        if !a.eq_val(b) {
            return false;
        }
    }
    true
}

fn diff_name_len<T>(lhs: &T, rhs: &T) -> u32 {
    let mut acc: u32 = 0;
    inline for (name, a, b) in zip_fields(lhs, rhs) {
        if !a.eq_val(b) {
            acc = acc + str_len(name);
        }
    }
    acc
}

fn copy_into<T>(dst: &mut T, src: &T) {
    inline for (d, s) in zip_fields(dst, src) {
        d.copy_from(s);
    }
}

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let mut score: u32 = 0;
    // 1. Structural records (including swapped literal field order): +1, +0 => 1
    let r1 = { hp: A(10), mp: B(20) };
    let r2 = { mp: B(20), hp: A(10) };
    let r3 = { hp: A(10), mp: B(99) };
    if eq_all(lhs: &r1, rhs: &r2) { score = score + 1; }
    if !eq_all(lhs: &r1, rhs: &r3) { score = score + 2; }
    // 2. Heterogeneous tuples: +4 => 7
    let t1 = (A(1), B(2), C(3));
    let t2 = (A(1), B(2), C(3));
    let t3 = (A(1), B(9), C(3));
    if eq_all(lhs: &t1, rhs: &t2) && !eq_all(lhs: &t1, rhs: &t3) { score = score + 4; }
    // 3. Named struct & 3-binding diff: \"alpha\" (5) differs -> +5; equal pair -> +8 => 20
    let n1 = Named { alpha: A(5), beta: B(6) };
    let n2 = Named { alpha: A(7), beta: B(6) };
    let n3 = Named { alpha: A(5), beta: B(6) };
    if eq_all(lhs: &n1, rhs: &n3) { score = score + 8; }
    score = score + diff_name_len(lhs: &n1, rhs: &n2);
    // 4. Tuple struct: +10 => 30
    let p1 = Pair(A(3), B(4));
    let p2 = Pair(A(3), B(4));
    if eq_all(lhs: &p1, rhs: &p2) { score = score + 10; }
    // 5. Zero-field aggregates (unit struct and empty tuple): +2 => 32
    let e1 = Empty;
    let e2 = Empty;
    if eq_all(lhs: &e1, rhs: &e2) { score = score + 1; }
    let u1 = ();
    let u2 = ();
    if eq_all(lhs: &u1, rhs: &u2) { score = score + 1; }
    // 6. Mixed mutability &mut + & (both generic copy_into and concrete zip_fields):
    //    dst becomes { hp: 10, mp: 20 } -> +30 => 62
    let mut dst = { hp: A(1), mp: B(2) };
    copy_into(&mut dst, &r1);
    let mut dst2 = Named { alpha: A(0), beta: B(0) };
    inline for (d, s) in zip_fields(&mut dst2, &n1) {
        d.copy_from(s);
    }
    score = score + dst.hp.0 + dst.mp.0 + dst2.alpha.0 + dst2.beta.0;
    // 7. By-value non-Copy zip_fields: |9-4| + |8-3| = 10 => 72 + 11 = 83
    let mv1 = { x: A(9), y: B(8) };
    let mv2 = { x: A(4), y: B(3) };
    inline for (a, b) in zip_fields(mv1, mv2) {
        score = score + a.take_diff(b);
    }
    // Total: 1+2+4+8+5+10+1+1 + (10+20+5+6=41) + 10 = 83
    score as i32
}
",
        );
        assert!(matches!(got, Ok(83)));
    }

    #[test]
    fn zip_fields_rejects_mismatched_and_non_aggregate_types() {
        let cases = [
            // Mismatched record schemas
            "
#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let a = { x: 1u32 };
    let b = { y: 1u32 };
    inline for (l, r) in zip_fields(&a, &b) { let _ = l; let _ = r; }
    0
}
",
            // Mismatched tuple arities
            "
#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let a = (1u32, 2u32);
    let b = (1u32, 2u32, 3u32);
    inline for (l, r) in zip_fields(&a, &b) { let _ = l; let _ = r; }
    0
}
",
            // Mismatched named struct types
            "
struct S1 { x: u32 }
struct S2 { x: u32 }
#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let a = S1 { x: 1 };
    let b = S2 { x: 1 };
    inline for (l, r) in zip_fields(&a, &b) { let _ = l; let _ = r; }
    0
}
",
            // Non-aggregate types
            "
#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let a: u32 = 1;
    let b: u32 = 2;
    inline for (l, r) in zip_fields(&a, &b) { let _ = l; let _ = r; }
    0
}
",
        ];
        for src in cases {
            assert!(run_zip(src).is_err());
        }
    }

    #[test]
    fn enum_case_helpers_format_lower_snake_kebab_and_screaming() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let lower_of = |s: &str| with alloc = alloc {
            let mut out = Covariant::new(String::new(), alloc);
            write_ascii_lower(&mut out, s);
            out
        };
        let snake_of = |s: &str| with alloc = alloc {
            let mut out = Covariant::new(String::new(), alloc);
            write_snake_case(&mut out, s);
            out
        };
        let kebab_of = |s: &str| with alloc = alloc {
            let mut out = Covariant::new(String::new(), alloc);
            write_kebab_case(&mut out, s);
            out
        };
        let screaming_of = |s: &str| with alloc = alloc {
            let mut out = Covariant::new(String::new(), alloc);
            write_screaming_case(&mut out, s);
            out
        };
        assert_eq!(lower_of("Inspector").as_str(), "inspector");
        assert_eq!(lower_of("OnDeleteCascade").as_str(), "ondeletecascade");
        assert_eq!(snake_of("Inspector").as_str(), "inspector");
        assert_eq!(snake_of("ViewKind").as_str(), "view_kind");
        assert_eq!(snake_of("OnDeleteCascade").as_str(), "on_delete_cascade");
        assert_eq!(snake_of("HTTPServer").as_str(), "http_server");
        assert_eq!(snake_of("F32").as_str(), "f32");
        assert_eq!(snake_of("Vec2D").as_str(), "vec2_d");
        assert_eq!(kebab_of("Inspector").as_str(), "inspector");
        assert_eq!(kebab_of("ViewKind").as_str(), "view-kind");
        assert_eq!(kebab_of("OnDeleteCascade").as_str(), "on-delete-cascade");
        assert_eq!(kebab_of("HTTPServer").as_str(), "http-server");
        assert_eq!(kebab_of("A_B").as_str(), "a-b");
        assert_eq!(screaming_of("Inspector").as_str(), "INSPECTOR");
        assert_eq!(screaming_of("ViewKind").as_str(), "VIEW_KIND");
        assert_eq!(screaming_of("OnDeleteCascade").as_str(), "ON_DELETE_CASCADE");
        assert_eq!(screaming_of("HTTPServer").as_str(), "HTTP_SERVER");
        assert_eq!(screaming_of("F32").as_str(), "F32");
        assert_eq!(
            parse_tag_attr_str("(\"--emit-mir\")", alloc).as_ref().map(|tag| tag.as_str()),
            Some("--emit-mir")
        );
        assert_eq!(
            parse_tag_attr_str("= \"aarch64-apple-darwin\"", alloc).as_ref().map(|tag| tag.as_str()),
            Some("aarch64-apple-darwin")
        );
        assert_eq!(
            parse_tag_attr_str("(r#\"BLAZE_HOME\"#)", alloc).as_ref().map(|tag| tag.as_str()),
            Some("BLAZE_HOME")
        );
    }

    #[test]
    fn enum_reflection_kebab_screaming_and_blaze_tag_run() {
        let got = run_zip(
            "
#[repr(C)]
struct StrParts { ptr: *const u8, len: usize }
impl Copy for StrParts {}
union StrWide { s: &'static str, parts: StrParts }

fn str_eq(a: &'static str, b: &'static str) -> bool {
    let pa = unsafe { StrWide { s: a }.parts };
    let pb = unsafe { StrWide { s: b }.parts };
    if pa.len != pb.len { return false; }
    let mut i: usize = 0;
    while i < pa.len {
        let ba = unsafe { *((pa.ptr as usize + i) as *const u8) };
        let bb = unsafe { *((pb.ptr as usize + i) as *const u8) };
        if ba != bb { return false; }
        i = i + 1;
    }
    true
}

enum MyOpt<T> { None, Some(T) }

enum WireVocab {
    #[blaze::tag(\"--emit-mir\")]
    EmitMir,
    #[blaze::tag(\"aarch64-apple-darwin\")]
    MacArm64,
    #[blaze::tag(\"BLAZE_HOME\")]
    BlazeHome,
    PlainItem,
}
impl Copy for WireVocab {}

fn as_kebab<E>(v: E) -> &'static str {
    inline for arm in v { arm.kebab }
}

fn as_screaming<E>(v: E) -> &'static str {
    inline for arm in v { arm.screaming }
}

fn as_tag<E>(v: E) -> &'static str {
    inline for arm in v { arm.tag }
}

fn from_tag<E>(s: &'static str) -> MyOpt<E> {
    inline for { tag, value } in variants::<E>() {
        if str_eq(a: s, b: tag) {
            return MyOpt::Some(value);
        }
    }
    MyOpt::None
}

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let mut score: u32 = 0;
    if str_eq(a: as_kebab(WireVocab::EmitMir), b: \"emit-mir\") { score = score + 1; }
    if str_eq(a: as_screaming(WireVocab::BlazeHome), b: \"BLAZE_HOME\") { score = score + 2; }
    if str_eq(a: as_tag(WireVocab::EmitMir), b: \"--emit-mir\") { score = score + 4; }
    if str_eq(a: as_tag(WireVocab::MacArm64), b: \"aarch64-apple-darwin\") { score = score + 8; }
    if str_eq(a: as_tag(WireVocab::PlainItem), b: \"PlainItem\") { score = score + 16; }
    if let MyOpt::Some(WireVocab::MacArm64) = from_tag::<WireVocab>(\"aarch64-apple-darwin\") {
        score = score + 32;
    }
    if let MyOpt::None = from_tag::<WireVocab>(\"unknown\") {
        score = score + 64;
    }
    score as i32
}
",
        );
        assert!(matches!(got, Ok(127)), "unexpected result: {got:?}");
    }

    #[test]
    fn variants_lowers_all_pattern_forms() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let src = "fn f<E>() {
    inline for v in variants::<E>() { let _ = v; }
    inline for (name, v) in variants::<E>() { let _ = name; let _ = v; }
    inline for { name, lower, snake, index, value } in variants::<E>() {
        let _ = (name, lower, snake, index, value);
    }
}";
        let mut cfg = NoCfg;
        let mut values = NoModule;
        let Ok(lowered) = blaze_zir::body::lower_body_with_extensions(
            src,
            Edition::E2024,
            parser::Extensions::RECORDS,
            &mut cfg,
            &mut values,
            alloc,
        ) else {
            assert!(false, "lower_body_with_extensions failed");
            return;
        };
        let view = lowered.view();
        let mut tys = PortableTys::new_in(alloc);
        let mut types = DummyTypes;
        let Ok(tb) = (with alloc = alloc { to_typeck(&view, ItemKey(1), &mut tys, &mut types) }) else {
            assert!(false, "to_typeck failed");
            return;
        };
        assert_eq!(tb.inline_fors.len(), 3);
        for site in tb.inline_fors.iter() {
            let InlineForKind::Variants { ty_arg, .. } = site.kind else {
                assert!(false, "expected InlineForKind::Variants");
                return;
            };
            let ty_src = view
                .type_range(ty_arg)
                .ok()
                .and_then(|r| view.text_at(r).ok());
            assert_eq!(ty_src, Some("E"));
        }
    }

    #[test]
    fn enum_reflection_unit_enums_as_str_from_str_and_cross_module_run() {
        let got = run_zip(
            "
#[repr(C)]
struct StrParts { ptr: *const u8, len: usize }

impl Copy for StrParts {}

union StrWide { s: &'static str, parts: StrParts }

fn str_eq(a: &'static str, b: &'static str) -> bool {
    let pa = unsafe { StrWide { s: a }.parts };
    let pb = unsafe { StrWide { s: b }.parts };
    if pa.len != pb.len {
        return false;
    }
    let mut i: usize = 0;
    while i < pa.len {
        let ba = unsafe { *((pa.ptr as usize + i) as *const u8) };
        let bb = unsafe { *((pb.ptr as usize + i) as *const u8) };
        if ba != bb {
            return false;
        }
        i = i + 1;
    }
    true
}

fn str_len(s: &'static str) -> u32 {
    unsafe { StrWide { s }.parts.len as u32 }
}

enum MyOpt<T> {
    None,
    Some(T),
}

mod reflect {
    use super::{MyOpt, str_eq};

    pub fn as_str<E>(v: E) -> &'static str {
        inline for arm in v { arm.name }
    }

    pub fn as_lowercase_str<E>(v: E) -> &'static str {
        inline for { lower } in v { lower }
    }

    pub fn as_snake_str<E>(v: E) -> &'static str {
        inline for { snake } in v { snake }
    }

    pub fn variant_index<E>(v: E) -> usize {
        inline for { index } in v { index }
    }

    pub fn from_str<E>(s: &'static str) -> MyOpt<E> {
        inline for (name, v) in variants::<E>() {
            if str_eq(a: s, b: name) {
                return MyOpt::Some(v);
            }
        }
        MyOpt::None
    }

    pub fn from_lowercase_str<E>(s: &'static str) -> MyOpt<E> {
        inline for { lower, value } in variants::<E>() {
            if str_eq(a: s, b: lower) {
                return MyOpt::Some(value);
            }
        }
        MyOpt::None
    }

    pub fn from_snake_str<E>(s: &'static str) -> MyOpt<E> {
        inline for { snake, value } in variants::<E>() {
            if str_eq(a: s, b: snake) {
                return MyOpt::Some(value);
            }
        }
        MyOpt::None
    }

    pub fn variant_count<E>() -> u32 {
        let mut n: u32 = 0;
        inline for { index: _ } in variants::<E>() {
            n = n + 1;
        }
        n
    }
}

enum ViewKind {
    Inspector,
    Graph,
    Archetypes,
    Query,
    Schemas,
}

impl Copy for ViewKind {}

impl ViewKind {
    fn lower_self(self) -> &'static str {
        inline for { lower } in self { lower }
    }
    fn parse_self(s: &'static str) -> MyOpt<Self> {
        inline for { lower, value } in variants::<Self>() {
            if str_eq(a: s, b: lower) {
                return MyOpt::Some(value);
            }
        }
        MyOpt::None
    }
}

enum BuiltinRel {
    ChildOf,
    IsA,
    OnDeleteCascade,
    HTTPServer,
}

impl Copy for BuiltinRel {}

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let mut score: u32 = 0;

    // 1. Generic cross-module as_str / as_lowercase_str / as_snake_str / variant_index: +15
    if str_eq(a: reflect::as_str(ViewKind::Inspector), b: \"Inspector\") { score = score + 1; }
    if str_eq(a: reflect::as_lowercase_str(ViewKind::Archetypes), b: \"archetypes\") { score = score + 2; }
    if str_eq(a: reflect::as_snake_str(BuiltinRel::OnDeleteCascade), b: \"on_delete_cascade\") { score = score + 4; }
    if str_eq(a: reflect::as_snake_str(BuiltinRel::HTTPServer), b: \"http_server\") { score = score + 8; }

    // 2. Variant index & count: index(Schemas)=4, count(ViewKind)=5, count(BuiltinRel)=4 -> +13 => 28
    score = score + reflect::variant_index(ViewKind::Schemas) as u32;
    score = score + reflect::variant_count::<ViewKind>();
    score = score + reflect::variant_count::<BuiltinRel>();

    // 3. Generic cross-module from_str / from_lowercase_str / from_snake_str: +15 => 43
    if let MyOpt::Some(ViewKind::Graph) = reflect::from_str::<ViewKind>(\"Graph\") {
        score = score + 1;
    }
    if let MyOpt::Some(ViewKind::Query) = reflect::from_lowercase_str::<ViewKind>(\"query\") {
        score = score + 2;
    }
    if let MyOpt::None = reflect::from_lowercase_str::<ViewKind>(\"bogus\") {
        score = score + 4;
    }
    if let MyOpt::Some(BuiltinRel::OnDeleteCascade) = reflect::from_snake_str::<BuiltinRel>(\"on_delete_cascade\") {
        score = score + 8;
    }

    // 4. Inherent impl methods using `self` and `variants::<Self>()`: +6 => 49
    if str_eq(a: ViewKind::Schemas.lower_self(), b: \"schemas\") { score = score + 2; }
    if let MyOpt::Some(ViewKind::Inspector) = ViewKind::parse_self(\"inspector\") {
        score = score + 4;
    }

    // 5. Concrete `inline for` over unit enum value and `variants::<E>()` value binding: +10 => 59
    let rel_tag = inline for { snake } in BuiltinRel::ChildOf { snake };
    if str_eq(a: rel_tag, b: \"child_of\") { score = score + 3; }
    let mut all_idx_sum: u32 = 0;
    inline for v in variants::<ViewKind>() {
        all_idx_sum = all_idx_sum + reflect::variant_index(v.value) as u32;
    }
    // 0+1+2+3+4 = 10 -> +7 => 59
    if all_idx_sum == 10 { score = score + 7; }

    // 6. Block-local private enum passed into cross-module generic reflect functions: +11 => 70
    enum LocalTab {
        AlphaOne,
        BetaTwo,
    }
    impl Copy for LocalTab {}
    if str_eq(a: reflect::as_snake_str(LocalTab::AlphaOne), b: \"alpha_one\") { score = score + 5; }
    if let MyOpt::Some(LocalTab::BetaTwo) = reflect::from_lowercase_str::<LocalTab>(\"betatwo\") {
        score = score + 6;
    }

    // 7. Concrete reference `&ViewKind` reflection via typed descriptor: +4 => 74
    let tab = ViewKind::Graph;
    let tab_len = str_len(inline for arm in &tab { arm.name });
    if tab_len == 5 { score = score + 4; }

    score as i32
}
",
        );
        assert!(matches!(got, Ok(74)), "unexpected result: {got:?}");
    }

    #[test]
    fn enum_reflection_payload_enums_and_nested_inline_for_run() {
        let got = run_zip(
            "
#[repr(C)]
struct StrParts { ptr: *const u8, len: usize }

impl Copy for StrParts {}

union StrWide { s: &'static str, parts: StrParts }

fn str_len(s: &'static str) -> u32 {
    unsafe { StrWide { s }.parts.len as u32 }
}

trait ReadU32 {
    fn read_u32(&self) -> u32;
    fn add_u32(&mut self, delta: u32);
}

impl ReadU32 for u32 {
    fn read_u32(&self) -> u32 { *self }
    fn add_u32(&mut self, delta: u32) { *self = *self + delta; }
}

// Non-Copy payload type to prove metadata-only enum reflection does not move payloads.
struct Token(u32);

impl ReadU32 for Token {
    fn read_u32(&self) -> u32 { self.0 }
    fn add_u32(&mut self, delta: u32) { self.0 = self.0 + delta; }
}

enum Shape {
    Empty,
    Circle(u32),
    Segment(u32, u32),
    Rect { w: u32, h: u32 },
}

enum Msg {
    Ping,
    One(Token),
    Two { a: Token, b: Token },
}

enum Maybe<T> {
    Nothing,
    Just(T),
    Named { val: T },
}

fn sum_payload<E>(v: &E) -> u32 {
    let mut total: u32 = 0;
    inline for (_name, payload) in v {
        inline for field in payload {
            total = total + field.read_u32();
        }
    }
    total
}

fn bump_payload<E>(v: &mut E, delta: u32) {
    inline for { payload } in v {
        inline for field in payload {
            field.add_u32(delta);
        }
    }
}

fn tag_len<E>(v: &E) -> u32 {
    inline for { lower } in v { str_len(lower) }
}

fn variant_name_len_sum<E>() -> u32 {
    let mut total: u32 = 0;
    inline for { name, index: _ } in variants::<E>() {
        total = total + str_len(name);
    }
    total
}

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let mut score: u32 = 0;

    // 1. Generic sum_payload across all 4 variant shapes (unit, 1-tuple, 2-tuple, braced):
    //    0 + 7 + (3+4) + (5+6) = 25
    let mut s0 = Shape::Empty;
    let mut s1 = Shape::Circle(7);
    let mut s2 = Shape::Segment(3, 4);
    let mut s3 = Shape::Rect { w: 5, h: 6 };
    score = score + sum_payload(&s0) + sum_payload(&s1) + sum_payload(&s2) + sum_payload(&s3);

    // 2. Generic mutable bump_payload (+2 per field):
    //    s0: 0 fields (+0), s1: 1 field (+2 -> 9), s2: 2 fields (+4 -> 11), s3: 2 fields (+4 -> 15)
    //    sum after bump = 0 + 9 + 11 + 15 = 35 => score = 60
    bump_payload(&mut s0, 2);
    bump_payload(&mut s1, 2);
    bump_payload(&mut s2, 2);
    bump_payload(&mut s3, 2);
    score = score + sum_payload(&s0) + sum_payload(&s1) + sum_payload(&s2) + sum_payload(&s3);

    // 3. Non-Copy payload enum: metadata-only tag_len doesn't move Token, and sum_payload reads &Token:
    //    \"two\" (3) + (10 + 11 = 21) = 24 => score = 84
    let m = Msg::Two { a: Token(10), b: Token(11) };
    score = score + tag_len(&m) + sum_payload(&m);

    // 4. Metadata-only `variants::<Shape>()` works even on payload enums:
    //    \"Empty\"(5) + \"Circle\"(6) + \"Segment\"(7) + \"Rect\"(4) = 22 => score = 106
    score = score + variant_name_len_sum::<Shape>();

    // 5. Generic enum `Maybe<u32>` reflected both concretely and generically:
    //    sum_payload(&Maybe::Named { val: 8 }) = 8, concrete tag len \"just\" = 4 => +12 => 118
    let mb = Maybe::Named { val: 8u32 };
    let mb2 = Maybe::Just(1u32);
    score = score + sum_payload(&mb);
    score = score + inline for { lower } in &mb2 { str_len(lower) };

    score as i32
}
",
        );
        assert!(matches!(got, Ok(118)), "unexpected result: {got:?}");
    }

    #[test]
    fn enum_reflection_rejects_invalid_uses() {
        let cases = [
            // variants::<Struct>() rejected
            "
struct Point { x: u32 }
#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    inline for { name } in variants::<Point>() { let _ = name; }
    0
}
",
            // variants::<u32>() rejected
            "
#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    inline for { name } in variants::<u32>() { let _ = name; }
    0
}
",
            // variants::<PayloadEnum>() accessing `v.value` rejected
            "
enum Payload { A, B(u32) }
#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    inline for v in variants::<Payload>() { let _ = v.value; }
    0
}
",
            // variants::<PayloadEnum>() with (name, v) rejected
            "
enum Payload { A, B { x: u32 } }
#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    inline for (n, v) in variants::<Payload>() { let _ = (n, v); }
    0
}
",
            // unknown record field on variants::<E>() rejected
            "
enum Mode { A, B }
#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    inline for { bogus } in variants::<Mode>() { let _ = bogus; }
    0
}
",
            // unknown record field on value-level enum inline for rejected
            "
enum Mode { A, B }
#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let m = Mode::A;
    inline for { bogus } in m { let _ = bogus; }
    0
}
",
            // zip_fields on enum rejected
            "
enum Mode { A, B }
#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let a = Mode::A;
    let b = Mode::B;
    inline for (x, y) in zip_fields(&a, &b) { let _ = (x, y); }
    0
}
",
        ];
        for src in cases {
            assert!(run_zip(src).is_err(), "expected enum reflection error for:\n{src}");
        }
    }

    #[test]
    fn fields_of_lowers_and_renders_with_reflected_field_rewrites() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let src = "fn demo<T>(x: &mut T, p: &(T, u32), arr: &[u32; 2]) {
    for const f in fields_of::<T>() {
        let _ = (f.name, f.index, f.offset, f.ty_name);
        let _ = &x.[f];
        let _ = &mut x.[f];
        x.[f] = arr[0];
        let _ = p.0.[f];
    }
    for const { name, index, offset, ty_name } in bstd::reflect::fields_of::<T>() {
        let _ = (name, index, offset, ty_name);
    }
}";
        let mut cfg = NoCfg;
        let mut values = NoModule;
        let Ok(lowered) = blaze_zir::body::lower_body_with_extensions(
            src,
            Edition::E2024,
            parser::Extensions::RECORDS,
            &mut cfg,
            &mut values,
            alloc,
        ) else {
            assert!(false, "lower_body_with_extensions failed");
            return;
        };
        let view = lowered.view();
        let mut tys = PortableTys::new_in(alloc);
        let mut dt = DummyTypes;
        let Ok(tb) = (with alloc = alloc { to_typeck(&view, ItemKey(1), &mut tys, &mut dt) }) else {
            assert!(false, "to_typeck failed");
            return;
        };
        assert_eq!(tb.inline_fors.len(), 2);

        let mk = |name: &str, access: &str, ty_name: &'static str| with alloc = alloc {
            let (size, align, type_tag) = match ty_name {
                "bool" | "u8" | "i8" => (1, 1, ty_name),
                "u16" | "i16" => (2, 2, ty_name),
                "u32" | "i32" | "f32" => (4, 4, ty_name),
                "u64" | "i64" | "f64" | "usize" | "isize" => (8, 8, ty_name),
                _ => (0, 1, "opaque"),
            };
            FieldSpec {
                name: Covariant::new(String::from_str(name), alloc),
                access: Covariant::new(String::from_str(access), alloc),
                ty_name: Covariant::new(String::from_str(ty_name), alloc),
                size,
                align,
                type_tag,
            }
        };

        // 1. Named struct fields: `x.[f]` -> `x.hp`, `p.0.[f]` -> `p.0.hp`, `arr[0]` untouched.
        let named_fields = [mk("hp", "hp", "u32"), mk("mp", "mp", "i64")];
        let site0 = tb.inline_fors[0];
        let InlineForKind::Fields { ty_arg: ty0, .. } = site0.kind else {
            assert!(false, "expected InlineForKind::Fields for site 0");
            return;
        };
        let meta0 = crate::must_ok(fields_meta_site(&view, site0, alloc), "analyze descriptor");
        let rendered_named = crate::must_ok(
            render_fields_unrolled(&view, &meta0, ty0, &named_fields, alloc),
            "render named fields_of",
        );
        assert!(rendered_named.as_str().contains("ty_name: \"u32\""), "{}", rendered_named.as_str());
        assert!(rendered_named.as_str().contains("ty_name: \"i64\""), "{}", rendered_named.as_str());
        assert!(rendered_named.as_str().contains("&x.hp;"), "{}", rendered_named.as_str());
        assert!(rendered_named.as_str().contains("&mut x.hp;"), "{}", rendered_named.as_str());
        assert!(rendered_named.as_str().contains("x.hp = arr[0];"), "{}", rendered_named.as_str());
        assert!(rendered_named.as_str().contains("p.0.hp;"), "{}", rendered_named.as_str());
        assert!(rendered_named.as_str().contains("&mut x.mp;"), "{}", rendered_named.as_str());
        assert!(!rendered_named.as_str().contains(".["), "no leftover `.[`: {}", rendered_named.as_str());

        // 2. Tuple struct fields: `p.0.[f]` -> `p.0 .1` (space prevents float-token merge!).
        let tuple_fields = [mk("0", "0", "u32"), mk("1", "1", "bool")];
        let rendered_tuple = crate::must_ok(
            render_fields_unrolled(&view, &meta0, ty0, &tuple_fields, alloc),
            "render tuple fields_of",
        );
        assert!(rendered_tuple.as_str().contains("offset_of(T, 0)"), "{}", rendered_tuple.as_str());
        assert!(rendered_tuple.as_str().contains("offset_of(T, 1)"), "{}", rendered_tuple.as_str());
        assert!(rendered_tuple.as_str().contains("x.0 = arr[0];"), "{}", rendered_tuple.as_str());
        assert!(rendered_tuple.as_str().contains("p.0 .1;"), "{}", rendered_tuple.as_str());

        // 3. Record pattern destructuring `{ name, index, offset, ty_name }` on `bstd::reflect::fields_of::<T>()`
        let site1 = tb.inline_fors[1];
        let InlineForKind::Fields { ty_arg: ty1, .. } = site1.kind else {
            assert!(false, "expected InlineForKind::Fields for site 1");
            return;
        };
        let meta1 = crate::must_ok(fields_meta_site(&view, site1, alloc), "analyze record pattern");
        let rendered_pat = crate::must_ok(
            render_fields_unrolled(&view, &meta1, ty1, &named_fields, alloc),
            "render destructured fields_of",
        );
        assert!(rendered_pat.as_str().contains("let ty_name: &'static str = \"u32\";"), "{}", rendered_pat.as_str());
        assert!(rendered_pat.as_str().contains("let ty_name: &'static str = \"i64\";"), "{}", rendered_pat.as_str());
    }

    #[test]
    fn for_const_fields_of_concrete_structs_tuples_and_records_run() {
        let got = run_zip(
            "
#[repr(C)]
struct StrParts { ptr: *const u8, len: usize }
impl Copy for StrParts {}
union StrWide { s: &'static str, parts: StrParts }

fn str_eq(a: &'static str, b: &'static str) -> bool {
    let pa = unsafe { StrWide { s: a }.parts };
    let pb = unsafe { StrWide { s: b }.parts };
    if pa.len != pb.len { return false; }
    let mut i: usize = 0;
    while i < pa.len {
        let ba = unsafe { *((pa.ptr as usize + i) as *const u8) };
        let bb = unsafe { *((pb.ptr as usize + i) as *const u8) };
        if ba != bb { return false; }
        i = i + 1;
    }
    true
}

mod bstd {
    pub mod reflect {
        pub struct FieldsOf<T: ?Sized>(*const T);
        pub const fn fields_of<T: ?Sized>() -> FieldsOf<T> {
            FieldsOf(0 as *const T)
        }
    }
}

#[repr(C)]
struct Point {
    x: u32,
    y: u32,
}

#[repr(C)]
struct Pair(u32, u32);

struct Unit;

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let mut score: u32 = 0;

    // 1. Concrete named struct: read `f.name`, `f.index`, `f.offset`, `f.ty_name`, read `s.[f]`, mutate `&mut s.[f]` & `s.[f] = ...`
    let mut p = Point { x: 10, y: 20 };
    let mut idx_sum: usize = 0;
    let mut off_sum: usize = 0;
    for const f in fields_of::<Point>() {
        idx_sum = idx_sum + f.index;
        off_sum = off_sum + f.offset;
        if f.index == 0 && str_eq(a: f.name, b: \"x\") && str_eq(a: f.ty_name, b: \"u32\") {
            score = score + 1;
        }
        if f.index == 1 && str_eq(a: f.name, b: \"y\") && str_eq(a: f.ty_name, b: \"u32\") {
            score = score + 2;
        }
        let r: &mut u32 = &mut p.[f];
        *r = *r + 5;
    }
    // idx_sum = 0+1 = 1, off_sum = 0+4 = 4, p = {15, 25}
    if idx_sum == 1 { score = score + 4; }
    if off_sum == 4 { score = score + 8; }
    // Read via `p.[f]`: 15 + 25 = 40
    let mut p_sum: u32 = 0;
    for const f in bstd::reflect::fields_of::<Point>() {
        p_sum = p_sum + p.[f];
    }
    if p_sum == 40 { score = score + 16; }

    // 2. Concrete tuple struct: direct assignment `pair.[f] = ...` and reading `f.name` (\"0\", \"1\")
    let mut pair = Pair(3, 7);
    for const f in fields_of::<Pair>() {
        if f.index == 0 && str_eq(a: f.name, b: \"0\") {
            score = score + 1;
        }
        if f.index == 1 && str_eq(a: f.name, b: \"1\") {
            score = score + 2;
        }
        pair.[f] = pair.[f] * 2;
    }
    // pair = (6, 14) -> sum = 20
    if pair.0 + pair.1 == 20 { score = score + 4; }

    // 3. Concrete structural record `{ a: u32, b: u32 }`
    let mut rec = { a: 4u32, b: 9u32 };
    let mut rec_sum: u32 = 0;
    for const f in fields_of::<{ a: u32, b: u32 }>() {
        rec.[f] = rec.[f] + 1;
        rec_sum = rec_sum + rec.[f];
    }
    // (5 + 10) = 15
    if rec_sum == 15 { score = score + 8; }

    // 4. Zero-field unit struct loops 0 times cleanly
    let mut unit_iters: u32 = 0;
    for const _f in fields_of::<Unit>() {
        unit_iters = unit_iters + 1;
    }
    if unit_iters == 0 { score = score + 16; }

    // Total: (1+2+4+8+16) + (1+2+4) + 8 + 16 = 31 + 7 + 8 + 16 = 62
    score as i32
}
",
        );
        assert!(matches!(got, Ok(62)), "unexpected result: {got:?}");
    }

    #[test]
    fn for_const_fields_of_generic_codec_and_drop_with_run() {
        let got = run_zip(
            "
#[repr(C)]
struct StrParts { ptr: *const u8, len: usize }
impl Copy for StrParts {}
union StrWide { s: &'static str, parts: StrParts }

fn str_len(s: &'static str) -> u32 {
    unsafe { StrWide { s }.parts.len as u32 }
}

trait Encode {
    fn encode(&self, acc: &mut u32);
}

impl Encode for u32 {
    fn encode(&self, acc: &mut u32) {
        *acc = *acc + *self;
    }
}

struct Tag(u32);

impl Encode for Tag {
    fn encode(&self, acc: &mut u32) {
        *acc = *acc + self.0 * 10;
    }
}

trait DropWith {
    fn drop_with(&mut self, freed: &mut u32);
}

// Non-Copy owned handle proving `for const f in fields_of::<T>()` works for generic `DropWith`!
struct Handle(u32);

impl DropWith for Handle {
    fn drop_with(&mut self, freed: &mut u32) {
        *freed = *freed + self.0;
        self.0 = 0;
    }
}

struct Header {
    magic: u32,
    tag: Tag,
}

struct Packet(u32, Tag, u32);

struct Wrap<U> {
    inner: U,
    extra: u32,
}

struct Session {
    rx: Handle,
    tx: Handle,
}

struct PairHandles(Handle, Handle);

struct Inner {
    a: u32,
    b: u32,
}

struct Outer {
    left: Inner,
    right: Inner,
}

// Generic struct encoder using `for const f in fields_of::<T>()` + `f.name` + `f.index` + `&x.[f]`!
fn generic_encode<T>(x: &T) -> u32 {
    let mut acc: u32 = 0;
    for const f in fields_of::<T>() {
        acc = acc + str_len(f.name) + (f.index as u32);
        (&x.[f]).encode(&mut acc);
    }
    acc
}

// Generic `DropWith` over arbitrary structs via `for const f in fields_of::<T>()` + `x.[f]`!
fn generic_drop_with<T>(x: &mut T, freed: &mut u32) {
    for const f in fields_of::<T>() {
        x.[f].drop_with(freed);
    }
}

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let mut score: u32 = 0;

    // 1. Generic encode over named struct `Header`:
    //    field 0 \"magic\" (len 5, idx 0, val 3) -> 8
    //    field 1 \"tag\"   (len 3, idx 1, val 2*10=20) -> 24
    //    total = 32
    let h = Header { magic: 3, tag: Tag(2) };
    if generic_encode(&h) == 32 { score = score + 10; }

    // 2. Generic encode over tuple struct `Packet`:
    //    field 0 \"0\" (len 1, idx 0, val 4) -> 5
    //    field 1 \"1\" (len 1, idx 1, val 1*10=10) -> 12
    //    field 2 \"2\" (len 1, idx 2, val 6) -> 9
    //    total = 26
    let pkt = Packet(4, Tag(1), 6);
    if generic_encode(&pkt) == 26 { score = score + 20; }

    // 3. Generic encode over instantiated generic struct `Wrap<u32>`:
    //    field 0 \"inner\" (len 5, idx 0, val 7) -> 12
    //    field 1 \"extra\" (len 5, idx 1, val 8) -> 14
    //    total = 26
    let w = Wrap { inner: 7u32, extra: 8u32 };
    if generic_encode(&w) == 26 { score = score + 30; }

    // 4. Generic encode over structural record `{ hp: u32, mp: u32 }`:
    //    field 0 \"hp\" (len 2, idx 0, val 5) -> 7
    //    field 1 \"mp\" (len 2, idx 1, val 9) -> 12
    //    total = 19
    let rec = { hp: 5u32, mp: 9u32 };
    if generic_encode(&rec) == 19 { score = score + 15; }

    // 5. Generic `DropWith` over two distinct non-Copy struct types (named & tuple):
    let mut freed: u32 = 0;
    let mut sess = Session { rx: Handle(11), tx: Handle(13) };
    let mut ph = PairHandles(Handle(5), Handle(7));
    generic_drop_with(&mut sess, &mut freed);
    generic_drop_with(&mut ph, &mut freed);
    // freed = 11+13+5+7 = 36, all handles zeroed
    if freed == 36 && sess.rx.0 == 0 && sess.tx.0 == 0 && ph.0.0 == 0 && ph.1.0 == 0 {
        score = score + 25;
    }

    // 6. Nested `for const` loops with chained `outer.[f].[g]`:
    let outer = Outer { left: Inner { a: 1, b: 2 }, right: Inner { a: 3, b: 4 } };
    let mut nested_sum: u32 = 0;
    for const f in fields_of::<Outer>() {
        for const g in fields_of::<Inner>() {
            nested_sum = nested_sum + outer.[f].[g];
        }
    }
    if nested_sum == 10 { score = score + 12; }

    // Total: 10 + 20 + 30 + 15 + 25 + 12 = 112
    score as i32
}
",
        );
        assert!(matches!(got, Ok(112)), "unexpected result: {got:?}");
    }

    #[test]
    fn reflection_array_requires_a_concrete_usize_length() {
        let alloc = Alloc::global();
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
        let store = super::super::heads::Store::new(None, &frame, alloc);
        let facts = ReflectionFacts(&store);
        let mut tys = PortableTys::new_in(alloc);
        let byte = crate::must_ok(tys.intern(PNode::Uint(tc::UintTy::U8)), "u8");
        let n = crate::must_ok(tys.intern(PNode::ConstParam(0)), "N");
        let array = crate::must_ok(tys.intern(PNode::Array(byte, n)), "[u8; N]");
        let mut fields = FieldLayouts::new(alloc);
        assert!(fields.size_align(&facts, tys.view(), array).is_err());

        let usize_ty = crate::must_ok(fields.ground.intern(PNode::Uint(tc::UintTy::Usize)), "usize");
        let zero = crate::must_ok(fields.ground.intern(PNode::ConstValue { ty: usize_ty, bits: 0 }), "0");
        fields.args.push_in(zero);
        assert_eq!(fields.size_align(&facts, tys.view(), array), Ok((0, 1)));
        let bad = crate::must_ok(tys.intern(PNode::ConstValue { ty: byte, bits: 3 }), "3u8");
        let wrong = crate::must_ok(tys.intern(PNode::Array(byte, bad)), "[u8; 3u8]");
        assert!(fields.size_align(&facts, tys.view(), wrong).is_err());
    }

    #[test]
    fn reflection_enum_layout_includes_aligned_variant_payloads() {
        let got = run_zip(r#"
mod bstd {
    pub mod reflect {
        pub struct FieldsOf<T: ?Sized>(*const T);
        impl<T: ?Sized> Copy for FieldsOf<T> {}
        pub const fn fields_of<T: ?Sized>() -> FieldsOf<T> {
            FieldsOf(0usize as *const T)
        }
    }
}
use bstd::reflect::fields_of;

#[repr(C)]
enum C { A(u64), B(u8, u32) }
#[repr(u8)]
enum Small { A(u8, u32), B }
#[repr(i16)]
enum Tag { A, B }
#[blaze::reflect]
struct Sizes { c: C, small: Small, tag: Tag }

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let mut score: i32 = 0;
    inline for f in fields_of::<(C, Small)>() {
        if f.index == 0 && f.size == 16 && f.align == 8 { score = score + 8; }
        if f.index == 1 && f.size == 8 && f.align == 4 { score = score + 16; }
    }
    inline for f in fields_of::<Sizes>() {
        if f.index == 0 && f.size == 16 && f.align == 8 { score = score + 1; }
        if f.index == 1 && f.size == 8 && f.align == 4 { score = score + 2; }
        if f.index == 2 && f.size == 2 && f.align == 2 { score = score + 4; }
    }
    score
}
"#);
        assert!(matches!(got, Ok(31)), "unexpected result: {got:?}");
    }

    #[test]
    fn reflect_attr_inline_for_descriptors_size_align_tag_and_offsets_run() {
        let got = run_zip(
            "
#[repr(C)]
struct StrParts { ptr: *const u8, len: usize }
impl Copy for StrParts {}
union StrWide { s: &'static str, parts: StrParts }

fn str_eq(a: &'static str, b: &'static str) -> bool {
    let pa = unsafe { StrWide { s: a }.parts };
    let pb = unsafe { StrWide { s: b }.parts };
    if pa.len != pb.len { return false; }
    let mut i: usize = 0;
    while i < pa.len {
        let ba = unsafe { *((pa.ptr as usize + i) as *const u8) };
        let bb = unsafe { *((pb.ptr as usize + i) as *const u8) };
        if ba != bb { return false; }
        i = i + 1;
    }
    true
}

mod bstd {
    pub mod reflect {
        pub struct FieldsOf<T: ?Sized>(*const T);
        impl<T: ?Sized> Copy for FieldsOf<T> {}
        pub const fn fields_of<T: ?Sized>() -> FieldsOf<T> {
            FieldsOf(0usize as *const T)
        }
    }
}
use bstd::reflect::fields_of;

#[blaze::reflect]
#[repr(C)]
struct Particle {
    pub x: u32,
    pub y: u32,
    pub active: bool,
    pub id: u64,
}

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let mut score: u32 = 0;

    // 1. `#[blaze::reflect]` struct iterated strictly via `inline for f in fields_of::<Particle>()`
    //    verifying exact deterministic offsets (C layout: 0, 4, 8, 16), sizes (4, 4, 1, 8),
    //    alignments (4, 4, 1, 8), ty_name, and type_tag!
    let mut offset_sum: usize = 0;
    let mut size_sum: usize = 0;
    let mut align_sum: usize = 0;
    inline for f in fields_of::<Particle>() {
        offset_sum = offset_sum + f.offset;
        size_sum = size_sum + f.size;
        align_sum = align_sum + f.align;
        if f.index == 0
            && str_eq(a: f.name, b: \"x\")
            && f.offset == builtin # offset_of(Particle, x)
            && f.size == 4
            && f.align == 4
            && str_eq(a: f.ty_name, b: \"u32\")
            && str_eq(a: f.type_tag, b: \"u32\")
        {
            score = score + 1;
        }
        if f.index == 1
            && str_eq(a: f.name, b: \"y\")
            && f.offset == builtin # offset_of(Particle, y)
            && f.size == 4
            && f.align == 4
            && str_eq(a: f.type_tag, b: \"u32\")
        {
            score = score + 2;
        }
        if f.index == 2
            && str_eq(a: f.name, b: \"active\")
            && f.offset == builtin # offset_of(Particle, active)
            && f.size == 1
            && f.align == 1
            && str_eq(a: f.type_tag, b: \"bool\")
        {
            score = score + 4;
        }
        if f.index == 3
            && str_eq(a: f.name, b: \"id\")
            && f.offset == builtin # offset_of(Particle, id)
            && f.size == 8
            && f.align == 8
            && str_eq(a: f.type_tag, b: \"u64\")
        {
            score = score + 8;
        }
    }
    // offsets = 0 + 4 + 8 + 16 = 28; sizes = 4 + 4 + 1 + 8 = 17; aligns = 4 + 4 + 1 + 8 = 17
    if offset_sum == 28 && size_sum == 17 && align_sum == 17 {
        score = score + 16;
    }

    // 2. Destructuring `{ name, offset, size, align, type_tag }` directly via `inline for`
    let mut rec_bytes: usize = 0;
    inline for { name, offset, size, align, type_tag } in fields_of::<{ a: u16, b: u64, c: bool }>() {
        let _ = (name, offset, align);
        rec_bytes = rec_bytes + size;
        if str_eq(a: type_tag, b: \"u64\") && size == 8 && align == 8 {
            score = score + 32;
        }
    }
    if rec_bytes == 11 {
        score = score + 64;
    }

    // Total: 1 + 2 + 4 + 8 + 16 + 32 + 64 = 127
    score as i32
}
",
        );
        assert!(matches!(got, Ok(127)), "unexpected result: {got:?}");
    }

    #[test]
    fn synth_spec_key_distinguishes_fn_ptr_headers_and_fails_closed_on_walk_cap() {
        let alloc = Alloc::global();
        let mut tys = tc::PortableTys::new_in(alloc);
        let u8_ty = crate::must_ok(tys.intern(PNode::Uint(tc::UintTy::U8)), "u8");
        let bool_ty = crate::must_ok(tys.intern(PNode::Bool), "bool");
        let unit_list = crate::must_ok(tys.intern_list(&[]), "unit list");
        let unit_ty = crate::must_ok(tys.intern(PNode::Tuple(unit_list)), "unit");
        let io = crate::must_ok(tys.intern_list(&[u8_ty, unit_ty]), "io");

        let safe_rust = crate::must_ok(
            tys.intern(PNode::FnPtr(io, tc::FnPtrHeader { abi: tc::Abi::Rust, safety: tc::Safety::Safe, c_variadic: false })),
            "fn(u8)",
        );
        let unsafe_rust = crate::must_ok(
            tys.intern(PNode::FnPtr(io, tc::FnPtrHeader { abi: tc::Abi::Rust, safety: tc::Safety::Unsafe, c_variadic: false })),
            "unsafe fn(u8)",
        );
        let safe_c = crate::must_ok(
            tys.intern(PNode::FnPtr(io, tc::FnPtrHeader { abi: tc::Abi::C, safety: tc::Safety::Safe, c_variadic: false })),
            "extern C fn(u8)",
        );
        let variadic_c = crate::must_ok(
            tys.intern(PNode::FnPtr(io, tc::FnPtrHeader { abi: tc::Abi::C, safety: tc::Safety::Safe, c_variadic: true })),
            "extern C fn(u8, ...)",
        );

        let orig = ItemKey(0x5555);
        let k_safe_rust = crate::must_ok(synth_spec_key(orig, &[safe_rust], tys.view(), alloc), "safe rust key");
        let k_unsafe_rust = crate::must_ok(synth_spec_key(orig, &[unsafe_rust], tys.view(), alloc), "unsafe rust key");
        let k_safe_c = crate::must_ok(synth_spec_key(orig, &[safe_c], tys.view(), alloc), "safe C key");
        let k_variadic_c = crate::must_ok(synth_spec_key(orig, &[variadic_c], tys.view(), alloc), "variadic C key");

        assert_ne!(k_safe_rust, k_unsafe_rust);
        assert_ne!(k_safe_rust, k_safe_c);
        assert_ne!(k_unsafe_rust, k_safe_c);
        assert_ne!(k_safe_c, k_variadic_c);

        // Two 2047-element tuples consume 2048 visits each = 4096 = MAX_TY_WALK; adding a 3rd arg
        // exceeds MAX_TY_WALK and MUST refuse rather than colliding on a truncated hash.
        let elems = std::vec![u8_ty; 2047];
        let big_list = crate::must_ok(tys.intern_list(&elems), "big tuple list");
        let big_tuple = crate::must_ok(tys.intern(PNode::Tuple(big_list)), "big tuple");
        assert!(synth_spec_key(orig, &[big_tuple, big_tuple], tys.view(), alloc).is_ok());
        assert!(
            synth_spec_key(orig, &[big_tuple, big_tuple, u8_ty], tys.view(), alloc).is_err(),
            "exceeding MAX_TY_WALK must fail closed instead of dropping trailing arguments"
        );
        assert!(
            synth_spec_key(orig, &[big_tuple, big_tuple, bool_ty], tys.view(), alloc).is_err(),
            "exceeding MAX_TY_WALK must fail closed instead of colliding with distinct trailing arguments"
        );
    }
}
