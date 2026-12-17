//! Item paths printed by `core::any::type_name` and the validity assertions: the ONE home for
//! both front2's constant evaluator (`ConstsWorld`) and the build seam (`Front2Program`,
//! `LazyProgram` -> `FrontAdts` -> `code_reads::Recorded`), rule 30.
//!
//! Matches rustc's def-path formatting:
//! - Module-level items by declaring module path from crate name (`core::option::Option`).
//! - Trait members as `crate::mod::Trait::member`.
//! - Inherent impl members on ADTs as `crate::mod::Type::member` (with `_` for generic
//!   parameters: `crate::mod::Gen<_>::member`), and on non-ADTs as `<SelfTy>::member`.
//! - Trait impl members as `<SelfTy as crate::mod::Trait<Args>>::member`.
//! - Body-local items (`fn`, `const`, `static`, `impl`) as `<enclosing>::name`, to any nesting
//!   depth (`crate::mod::outer::inner::deep`, `crate::Collider::spike::_f`,
//!   `<crate::Collider as crate::Tr>::tr_m::_tf`).
//! - Block-module items (`struct`, `enum`, `union`, `trait` declared in a body) under their
//!   owning body (`crate::mod::outer::LocalStruct`, `crate::Collider::spike::InSpike`), never
//!   leaking internal `__blaze_block_*` module names.
//!
//! Deterministic, non-recursive (one bounded work stack), and atomic: `out` is called once on
//! success and never called when returning `false`.

use core::fmt;

use blaze_build::type_name::MAX_TEXT;
use blaze_zir::body::{form as lf, head};
use blaze_own::{Alloc, cap::{String, Vec}};
use blaze_surface::ItemKind;
use blaze_typeck::{FloatTy, IntTy, ItemKey, Mutbl, Name, PNode, PTy, PTys, UintTy};

use super::heads::Store;
use super::item_shown::{shown_segments, write_impl_shown};
use super::keys::{Keys, MemberKind, Origin, checker_of};
use super::locals::LocalKind;
use super::source::{MemberWant, NamesSource};
use crate::guarded::{format_into, guard};

struct ImplWriter<'s, 'a>(&'s mut String, Alloc<'a>);

impl fmt::Write for ImplWriter<'_, '_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        with alloc = self.1 {
            self.0.push_str(text);
        }
        Ok(())
    }
}

/// The most work-stack pops one item path may perform (rule 18: bounded, never recursive).
const MAX_STEPS: usize = 4096;

/// One piece on the iterative work stack.
#[derive(Clone, Copy)]
enum Piece<'a> {
    Path(ItemKey),
    Ty(PTy),
    Text(&'a str),
    /// A module path with anonymous scopes omitted.
    ModPath { module: blaze_id::ItemKey, trailing_sep: bool },
    /// Fallback impl header text formatted as a single-line `<...>` segment.
    ImplHeader(&'a str),
}

/// Writes the display name of variant `variant` (0-based declaration index, with leading `r#`
/// stripped for raw identifiers) of enum `adt` into `out` and returns `true`; returns `false`
/// when `adt` has no variant table or `variant` is out of range.
pub(crate) fn variant_name<'n, S: NamesSource<'n>>(
    names: S,
    keys: &Keys,
    adt: ItemKey,
    variant: u32,
    out: &mut dyn FnMut(&str),
) -> bool {
    let Some(lib) = keys.library_in(names, adt) else {
        return false;
    };
    let Some(vs) = names.variants(lib) else {
        return false;
    };
    let Ok(idx) = usize::try_from(variant) else {
        return false;
    };
    let Some(v) = vs.get(idx) else {
        return false;
    };
    let text = v.name.strip_prefix("r#").unwrap_or(v.name);
    out(text);
    true
}

/// Writes the identifier of field `field` of variant `variant` (a struct's or union's one
/// variant is 0) of `adt` into `out` (leading `r#` stripped for braced fields; `"0"`, `"1"`, ...
/// for tuple fields) and returns `true`; returns `false` without calling `out` when `adt` has no
/// text or an index is out of range. The ADT's own written text, lowered (the rows `heads.rs`
/// `adt` reads): typeck's `Field::name` is a hash, which holds no text.
pub(crate) fn field_name<'n, S: NamesSource<'n>>(
    names: S,
    keys: &Keys,
    adt: ItemKey,
    variant: u32,
    field: u32,
    out: &mut dyn FnMut(&str),
) -> bool {
    let Some(lib) = keys.library_in(names, adt) else {
        return false;
    };
    let Some(it) = names.signature_text_of(lib) else {
        return false;
    };
    let is_enum = names.variants(lib).is_some();
    let found = super::heads::with_lowered(names, lib, it.text, |v| -> Option<()> {
        let rows = if is_enum {
            let row = *v.rows(v.list(head::FIELDS)).ok()?.get(usize::try_from(variant).ok()?)?;
            lf::Variant::decode(row).ok()?.fields
        } else {
            if variant != 0 {
                return None;
            }
            v.list(head::FIELDS)
        };
        let row = *v.rows(rows).ok()?.get(usize::try_from(field).ok()?)?;
        let f = lf::Field::decode(row).ok()?;
        match f.name {
            Some(nm) => {
                let text = v.name_text(nm).ok()?;
                out(text.strip_prefix("r#").unwrap_or(text));
            }
            None => {
                let mut buf = [0u8; 10];
                let mut n = field;
                let mut pos = buf.len();
                loop {
                    pos = pos.checked_sub(1)?;
                    *buf.get_mut(pos)? = b'0' + u8::try_from(n % 10).ok()?;
                    n /= 10;
                    if n == 0 {
                        break;
                    }
                }
                let s = core::str::from_utf8(buf.get(pos..)?).ok()?;
                out(s);
            }
        }
        Some(())
    });
    matches!(found, Ok(Some(())))
}

/// Writes `item`'s full path into `out` and returns `true`; returns `false` without calling
/// `out` when no path is known or the bound is exceeded.
pub(crate) fn item_path<'a, 'n: 'a, S: NamesSource<'n>>(
    names: S,
    keys: &'a Keys,
    store: &'a Store<'n>,
    item: ItemKey,
    out: &mut dyn FnMut(&str),
) -> bool {
    with alloc = store.work_alloc() {
        write_item_path(names, keys, store, item, out)
    }
}

fn write_item_path<'a, 'n: 'a, S: NamesSource<'n>>(
    names: S,
    keys: &'a Keys,
    store: &'a Store<'n>,
    item: ItemKey,
    out: &mut dyn FnMut(&str),
) -> bool using alloc: Alloc<'_> {
    let tys = store.tys.view();
    let mut buf = guard(String::new(), alloc);
    let mut stack = guard(Vec::new(), alloc);
    let mut seq = guard(Vec::new(), alloc);
    let buf = &mut buf.0;
    let stack = &mut stack.0;
    let seq = &mut seq.0;
    stack.push(Piece::Path(item));

    let mut steps = 0usize;
    while let Some(piece) = stack.pop() {
        steps += 1;
        if steps > MAX_STEPS {
            return false;
        }
        match piece {
            Piece::Text(t) => buf.push_str(t),
            Piece::ModPath { module, trailing_sep } => {
                let Some(segments) = shown_segments(names, module, alloc) else { return false };
                for (i, seg) in segments.iter().enumerate() {
                    if i != 0 {
                        buf.push_str("::");
                    }
                    buf.push_str(seg);
                }
                if trailing_sep {
                    buf.push_str("::");
                }
            }
            Piece::ImplHeader(header) => write_impl_shown(header, &mut ImplWriter(buf, alloc)),
            Piece::Path(at) => {
                if !expand_path(names, keys, store, tys, at, stack) {
                    return false;
                }
            }
            Piece::Ty(t) => {
                seq.clear();
                if !expand_ty(names, keys, tys, t, buf, seq) {
                    return false;
                }
                for &p in seq.iter().rev() {
                    stack.push(p);
                }
            }
        }
        if buf.len() > MAX_TEXT {
            return false;
        }
    }
    if buf.is_empty() {
        return false;
    }
    out(buf.as_str());
    true
}

/// Pushes the pieces for `at` in reverse reading order onto `stack`.
fn expand_path<'a, 'n: 'a, S: NamesSource<'n>>(
    names: S,
    keys: &'a Keys,
    store: &'a Store<'n>,
    tys: PTys<'_>,
    at: ItemKey,
    stack: &mut Vec<Piece<'a>>,
) -> bool using alloc: Alloc<'_> {
    // 1. A member filed in `keys` (associated fn/const/type, struct ctor, anonymous const).
    if let Some(Origin::Member { container, kind, name }) = keys.origin(at) {
        match kind {
            MemberKind::Fn | MemberKind::Const | MemberKind::Type => {
                stack.push(Piece::Text(name));
                stack.push(Piece::Text("::"));
                stack.push(Piece::Path(*container));
                return true;
            }
            MemberKind::Ctor => {
                stack.push(Piece::Text("::{{constructor}}"));
                if !name.is_empty() {
                    stack.push(Piece::Text(name));
                    stack.push(Piece::Text("::"));
                }
                stack.push(Piece::Path(*container));
                return true;
            }
            MemberKind::Anon => {
                stack.push(Piece::Text("::{{constant}}"));
                stack.push(Piece::Path(*container));
                return true;
            }
        }
    }

    // 2. An impl whose resolved header is in `store.impls`. Checked before `store.locals` so a
    //    local impl formats from its resolved self type (which already carries the enclosing
    //    body path) rather than duplicating the enclosing body prefix.
    if let Some(imp) = store.impls.get(&at) {
        if let Some(trait_) = imp.trait_ {
            let Ok(trait_args) = tys.list(imp.trait_args.list()) else {
                return false;
            };
            stack.push(Piece::Text(">"));
            push_ty_args_rev(stack, trait_args);
            stack.push(Piece::Path(trait_));
            stack.push(Piece::Text(" as "));
            stack.push(Piece::Ty(imp.self_ty));
            stack.push(Piece::Text("<"));
        } else {
            let is_adt = matches!(tys.get(imp.self_ty), Some(PNode::Adt(..)));
            if !is_adt {
                stack.push(Piece::Text(">"));
            }
            stack.push(Piece::Ty(imp.self_ty));
            if !is_adt {
                stack.push(Piece::Text("<"));
            }
        }
        return true;
    }

    // 3. A body-local item (`fn`, `const`, `static`, or unfiled `impl` declared in a block).
    if let Some(local) = store.locals.head(at) {
        let declared = store.locals.body(local.enclosing).and_then(|b| b.rows.iter().find(|r| r.key == local.lib).map(|r| r.name));
        match declared {
            Some(name) if !name.is_empty() => {
                stack.push(Piece::Text(name));
                stack.push(Piece::Text("::"));
                stack.push(Piece::Path(local.enclosing));
            }
            Some(_) | None if local.kind == LocalKind::Impl => {
                let Some(header) = local_impl_header(local.text) else {
                    return false;
                };
                stack.push(Piece::ImplHeader(header));
                stack.push(Piece::Text("::"));
                stack.push(Piece::Path(local.enclosing));
            }
            Some(_) | None => {
                stack.push(Piece::Text("_"));
                stack.push(Piece::Text("::"));
                stack.push(Piece::Path(local.enclosing));
            }
        }
        return true;
    }

    // 4. A library item (module-level item, block-module item, unfiled member, variant, module).
    let Some(lib) = keys.library_in(names, at) else {
        return false;
    };
    if let Some((owner, name)) = names.member_owner(lib) {
        stack.push(Piece::Text(name));
        stack.push(Piece::Text("::"));
        stack.push(Piece::Path(checker_of(owner)));
        return true;
    }
    if let Some((enum_, index)) = names.variant_of(lib) {
        let Some(variant) = names.variants(enum_).and_then(|vs| usize::try_from(index).ok().and_then(|i| vs.get(i))) else {
            return false;
        };
        stack.push(Piece::Text("::{{constructor}}"));
        stack.push(Piece::Text(variant.name));
        stack.push(Piece::Text("::"));
        stack.push(Piece::Path(checker_of(enum_)));
        return true;
    }
    if let Some(home) = names.home_of(lib) {
        let leaf = if let Some(name) = names.name_of(lib) {
            Piece::Text(name)
        } else if let Some(header) = names.signature_text_of(lib).and_then(|t| t.impl_header) {
            Piece::ImplHeader(header)
        } else if names.kind_of_item(lib) == Some(ItemKind::Const) {
            Piece::Text("_")
        } else {
            return false;
        };
        stack.push(leaf);
        if let Some(owner) = store.locals.block_owner(home).filter(|owner| *owner != at) {
            stack.push(Piece::Text("::"));
            stack.push(Piece::Path(owner));
        } else {
            stack.push(Piece::ModPath { module: home, trailing_sep: true });
        }
        return true;
    }
    if let Some(owner) = store.locals.block_owner(lib).filter(|owner| *owner != at) {
        stack.push(Piece::Path(owner));
    } else if matches!(names.written_module(lib, 0), Ok(named) if named == lib) {
        stack.push(Piece::ModPath { module: lib, trailing_sep: false });
    } else {
        return false;
    }
    true
}

/// Pushes `<a, b>` onto `stack` in reverse reading order (nothing when `list` is empty).
fn push_ty_args_rev<'a>(stack: &mut Vec<Piece<'a>>, list: &[PTy]) using alloc: Alloc<'_> {
    if list.is_empty() {
        return;
    }
    stack.push(Piece::Text(">"));
    for (k, &p) in list.iter().enumerate().rev() {
        stack.push(Piece::Ty(p));
        if k > 0 {
            stack.push(Piece::Text(", "));
        }
    }
    stack.push(Piece::Text("<"));
}

/// Pushes `<a, b>` in reading order onto `seq` (nothing when `list` is empty).
fn push_ty_args_seq<'a>(seq: &mut Vec<Piece<'a>>, list: &[PTy]) using alloc: Alloc<'_> {
    if list.is_empty() {
        return;
    }
    seq.push(Piece::Text("<"));
    for (k, &p) in list.iter().enumerate() {
        if k > 0 {
            seq.push(Piece::Text(", "));
        }
        seq.push(Piece::Ty(p));
    }
    seq.push(Piece::Text(">"));
}

/// Formats one type node from `store.tys` (an impl's self type or trait argument). Generic
/// parameters and other non-ground placeholders print as `_`, matching rustc's `type_name`.
fn expand_ty<'a, 'n: 'a, S: NamesSource<'n>>(
    names: S,
    keys: &'a Keys,
    tys: PTys<'_>,
    t: PTy,
    out: &mut String,
    seq: &mut Vec<Piece<'a>>,
) -> bool using alloc: Alloc<'_> {
    let Some(&node) = tys.get(t) else {
        return false;
    };
    match node {
        PNode::Bool => out.push_str("bool"),
        PNode::Char => out.push_str("char"),
        PNode::Str => out.push_str("str"),
        PNode::Never => out.push_str("!"),
        PNode::Int(i) => push_int_name(out, i),
        PNode::Uint(u) => push_uint_name(out, u),
        PNode::Float(f) => out.push_str(float_name(f)),
        PNode::Tuple(l) => {
            let Ok(parts) = tys.list(l) else { return false };
            seq.push(Piece::Text("("));
            for (k, &p) in parts.iter().enumerate() {
                if k > 0 {
                    seq.push(Piece::Text(", "));
                }
                seq.push(Piece::Ty(p));
            }
            seq.push(Piece::Text(if parts.len() == 1 { ",)" } else { ")" }));
        }
        PNode::Record(_, l) => {
            let Ok(parts) = tys.list(l) else { return false };
            seq.push(Piece::Text("record("));
            for (k, &p) in parts.iter().enumerate() {
                if k > 0 {
                    seq.push(Piece::Text(", "));
                }
                seq.push(Piece::Ty(p));
            }
            seq.push(Piece::Text(")"));
        }
        PNode::Union(l) => {
            let Ok(parts) = tys.list(l) else { return false };
            seq.push(Piece::Text("union("));
            for (k, &p) in parts.iter().enumerate() {
                if k > 0 {
                    seq.push(Piece::Text(" | "));
                }
                seq.push(Piece::Ty(p));
            }
            seq.push(Piece::Text(")"));
        }
        PNode::Ref(m, p) => {
            seq.push(Piece::Text(if m == Mutbl::Mut { "&mut " } else { "&" }));
            seq.push(Piece::Ty(p));
        }
        PNode::OutRef(p) => {
            seq.push(Piece::Text("&out "));
            seq.push(Piece::Ty(p));
        }
        PNode::Ptr(m, p) => {
            seq.push(Piece::Text(if m == Mutbl::Mut { "*mut " } else { "*const " }));
            seq.push(Piece::Ty(p));
        }
        PNode::Array(e, n) => {
            seq.push(Piece::Text("["));
            seq.push(Piece::Ty(e));
            seq.push(Piece::Text("; "));
            seq.push(Piece::Ty(n));
            seq.push(Piece::Text("]"));
        }
        PNode::Slice(e) => {
            seq.push(Piece::Text("["));
            seq.push(Piece::Ty(e));
            seq.push(Piece::Text("]"));
        }
        PNode::Adt(item, l) | PNode::FnDef(item, l) => {
            let Ok(parts) = tys.list(l) else { return false };
            seq.push(Piece::Path(item));
            push_ty_args_seq(seq, parts);
        }
        PNode::Closure { owner, .. } | PNode::Coroutine { owner, .. } => {
            seq.push(Piece::Path(owner));
            seq.push(Piece::Text("::{{closure}}"));
        }
        PNode::FnPtr(l, header) => {
            let Ok(parts) = tys.list(l) else { return false };
            let Some((&output, inputs)) = parts.split_last() else { return false };
            let bits = header.bits();
            if bits & 0x80 != 0 {
                seq.push(Piece::Text("unsafe "));
            }
            match bits & 0x3f {
                0 => {}
                1 => seq.push(Piece::Text("extern \"C\" ")),
                2 => seq.push(Piece::Text("extern \"C-unwind\" ")),
                3 => seq.push(Piece::Text("extern \"system\" ")),
                4 => seq.push(Piece::Text("extern \"system-unwind\" ")),
                5 => seq.push(Piece::Text("extern \"rust-call\" ")),
                _ => return false,
            }
            seq.push(Piece::Text("fn("));
            for (k, &p) in inputs.iter().enumerate() {
                if k > 0 {
                    seq.push(Piece::Text(", "));
                }
                seq.push(Piece::Ty(p));
            }
            if header.c_variadic {
                seq.push(Piece::Text(if inputs.is_empty() { "..." } else { ", ..." }));
            }
            seq.push(Piece::Text(")"));
            let unit = matches!(tys.get(output), Some(PNode::Tuple(u)) if tys.list(*u).is_ok_and(|x| x.is_empty()));
            if !unit {
                seq.push(Piece::Text(" -> "));
                seq.push(Piece::Ty(output));
            }
        }
        PNode::Dynamic(l) => {
            let Ok(preds) = tys.list(l) else { return false };
            seq.push(Piece::Text("dyn "));
            let mut first = true;
            for &p in preds {
                let Some(&pred) = tys.get(p) else { return false };
                match pred {
                    PNode::ExTrait(item, al) => {
                        let Ok(a) = tys.list(al) else { return false };
                        seq.push(Piece::Path(item));
                        let binds = preds.iter().skip(1).any(|&q| matches!(tys.get(q), Some(PNode::ExProj { .. })));
                        if !a.is_empty() || binds {
                            seq.push(Piece::Text("<"));
                            for (k, &x) in a.iter().enumerate() {
                                if k > 0 {
                                    seq.push(Piece::Text(", "));
                                }
                                seq.push(Piece::Ty(x));
                            }
                            let mut k = a.len();
                            for &q in preds.iter().skip(1) {
                                if let Some(PNode::ExProj { trait_, name, term, .. }) = tys.get(q) {
                                    if k > 0 {
                                        seq.push(Piece::Text(", "));
                                    }
                                    let Some(assoc) = assoc_type_name_str(names, keys, *trait_, *name) else {
                                        return false;
                                    };
                                    seq.push(Piece::Text(assoc));
                                    seq.push(Piece::Text(" = "));
                                    seq.push(Piece::Ty(*term));
                                    k += 1;
                                }
                            }
                            seq.push(Piece::Text(">"));
                        }
                        first = false;
                    }
                    PNode::ExProj { .. } => {
                        if first {
                            return false;
                        }
                    }
                    PNode::ExAuto(item) => {
                        if !first {
                            seq.push(Piece::Text(" + "));
                        }
                        seq.push(Piece::Path(item));
                        first = false;
                    }
                    PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                    | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..)
                    | PNode::Ref(..) | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..)
                    | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
                    | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
                    | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer
                    | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..)
                    | PNode::Foreign(..) => return false,
                }
            }
        }
        PNode::ConstValue { ty, bits } => match tys.get(ty) {
            Some(PNode::Bool) => out.push_str(if bits != 0 { "true" } else { "false" }),
            Some(PNode::Uint(_)) => {
                format_into(out, format_args!("{bits}"));
            }
            Some(PNode::Int(i)) => {
                let b = bits.to_le_bytes();
                let [b0, b1, b2, b3, b4, b5, b6, b7, ..] = b;
                match i {
                    IntTy::I8 => {
                        format_into(out, format_args!("{}", i8::from_le_bytes([b0])));
                    }
                    IntTy::I16 => {
                        format_into(out, format_args!("{}", i16::from_le_bytes([b0, b1])));
                    }
                    IntTy::I32 => {
                        format_into(out, format_args!("{}", i32::from_le_bytes([b0, b1, b2, b3])));
                    }
                    IntTy::Isize | IntTy::I64 => {
                        format_into(out, format_args!("{}", i64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7])));
                    }
                    IntTy::I128 => {
                        format_into(out, format_args!("{}", i128::from_le_bytes(b)));
                    }
                    IntTy::Bits(w) => {
                        let shift = 128 - u32::from(w.get());
                        let v = i128::from_le_bytes((bits << shift).to_le_bytes()) >> shift;
                        format_into(out, format_args!("{v}"));
                    }
                }
            }
            Some(PNode::Char) => match u32::try_from(bits).ok().and_then(char::from_u32) {
                Some(c) => {
                    format_into(out, format_args!("'{}'", c.escape_debug()));
                }
                None => out.push_str("_"),
            },
            None | Some(
                PNode::Float(..) | PNode::Str | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..)
                | PNode::Ref(..) | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..)
                | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. }
                | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. }
                | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
                | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. }
                | PNode::ExAuto(..) | PNode::Foreign(..)
            ) => out.push_str("_"),
        },
        PNode::Foreign(item) => seq.push(Piece::Path(item)),
        PNode::Pat(base, _) => seq.push(Piece::Ty(base)),
        PNode::Param(_)
        | PNode::ConstParam(_)
        | PNode::Infer
        | PNode::Alias { .. }
        | PNode::Opaque(..)
        | PNode::Future(..)
        | PNode::Error
        | PNode::ExTrait(..)
        | PNode::ExProj { .. }
        | PNode::ExAuto(_) => out.push_str("_"),
    }
    true
}

/// Writes the written name of associated type `name` declared by `trait_` into `out` and
/// returns `true`; returns `false` without calling `out` when `trait_` has no matching
/// associated type member.
pub(crate) fn assoc_type_name<'n, S: NamesSource<'n>>(
    names: S,
    keys: &Keys,
    trait_: ItemKey,
    name: Name,
    out: &mut dyn FnMut(&str),
) -> bool {
    let Some(text) = assoc_type_name_str(names, keys, trait_, name) else {
        return false;
    };
    out(text);
    true
}

/// Finds the written name of associated type `name` declared by `trait_` without opening any
/// member text (records `NameCell::Members { owner }` over records).
fn assoc_type_name_str<'n, S: NamesSource<'n>>(names: S, keys: &Keys, trait_: ItemKey, name: Name) -> Option<&'n str> {
    let lib = keys.library_in(names, trait_)?;
    let mut found = None;
    names.each_member_matching(
        lib,
        &mut |kind, m_name| {
            if found.is_none()
                && kind == ItemKind::TypeAlias
                && m_name.is_some_and(|n| Name::of(n) == name)
            {
                found = m_name;
            }
            MemberWant::Skip
        },
        &mut |_| {},
    );
    found
}

/// Extracts the `impl ...` header before `{` from a body-local `impl`'s text.
pub(crate) fn local_impl_header(text: &str) -> Option<&str> {
    let head = text.split('{').next()?;
    let at = head.match_indices("impl").map(|(i, _)| i).find(|&i| {
        let before = head.get(..i).and_then(|s| s.chars().next_back());
        let after = head.get(i + 4..).and_then(|s| s.chars().next());
        before.map_or(true, |c| !(c.is_alphanumeric() || c == '_')) && after.map_or(true, |c| !(c.is_alphanumeric() || c == '_'))
    })?;
    head.get(at..)
}

fn push_int_name(out: &mut String, i: IntTy) using alloc: Alloc<'_> {
    match i {
        IntTy::Isize => out.push_str("isize"),
        IntTy::I8 => out.push_str("i8"),
        IntTy::I16 => out.push_str("i16"),
        IntTy::I32 => out.push_str("i32"),
        IntTy::I64 => out.push_str("i64"),
        IntTy::I128 => out.push_str("i128"),
        IntTy::Bits(w) => format_into(out, format_args!("i{}", w.get())),
    }
}

fn push_uint_name(out: &mut String, u: UintTy) using alloc: Alloc<'_> {
    match u {
        UintTy::Usize => out.push_str("usize"),
        UintTy::U8 => out.push_str("u8"),
        UintTy::U16 => out.push_str("u16"),
        UintTy::U32 => out.push_str("u32"),
        UintTy::U64 => out.push_str("u64"),
        UintTy::U128 => out.push_str("u128"),
        UintTy::Bits(w) => format_into(out, format_args!("u{}", w.get())),
    }
}

const fn float_name(f: FloatTy) -> &'static str {
    match f {
        FloatTy::F16 => "f16",
        FloatTy::F32 => "f32",
        FloatTy::F64 => "f64",
        FloatTy::F128 => "f128",
    }
}
