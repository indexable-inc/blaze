//! An impl's member fn's signature as its own want ([`Want::MemberFn`]): work at item grain,
//! one head a task. An impl's head ([`Store::impl_`](super::Store)) lists its fns by name and
//! key, with whether each takes `self` read from its text ([`takes_self`]), and keeps the frame
//! its members are made in ([`MemberFrame`]); it makes no fn's signature. A fn's signature is
//! made when that fn is used: the checker's `FnSig` of it ([`super::super::fill::want_of_key`]),
//! a body lowered for it (body.rs `lower_member`), a census asking for it.
//!
//! Why (census 13, brief 14): crypto_bigint writes `const BYTES` in one `impl Limb` and `fn
//! from_be_bytes(bytes: [u8; Self::BYTES])` in another. When the impl's head made every member
//! fn's signature, finding `Limb::LOG2_BITS` by name (in `nlimbs(64)`, a type alias's length)
//! made the second impl, whose fn's signature needed `Self::BYTES`, whose evaluation asked
//! `Limb`'s inherent items again: a cycle by construction (`ConstFail::Nested`), and the
//! aliases `U64`, `U128`, `U256` were refused across tempo. The Reference, "Implementations":
//! "A type can also have multiple inherent implementations", and "Associated Items": "The path
//! to an associated item is any path to the implementing type, followed by the associated
//! item's identifier as the final path component": finding a member by name reads the impls'
//! names, never their members' signatures. A signature that really needs itself (a length
//! whose constant names that fn) still meets its own want inside its evaluation and is
//! refused by name: the Reference, "Constant evaluation", "Paths to functions and constants.
//! Recursively defining constants is not allowed."

use blaze_id::ItemKey as LibKey;
use crate::guarded::OwnedVec;
use blaze_own::cap;
use blaze_zir::body::{ZirBodyView, form as lf, head};
use blaze_surface::{Edition, ItemDetail, Range};
use blaze_typeck::{ItemKey, Name, PTy};
use parser::SyntaxKind::{
    self, ASYNC_KW, COLON, COMMA, CONST_KW, FN_KW, IDENT, L_ANGLE, L_BRACK, L_CURLY, L_PAREN,
    LIFETIME_IDENT, MINUS, R_ANGLE, R_BRACK, R_CURLY, R_PAREN, SEMICOLON, UNSAFE_KW,
};

use crate::guarded::{Guarded, guard};

use super::super::keys::{Keys, MemberKind, Origin, checker_of};
use super::super::source::NamesSource;
use super::super::types::{Bounds, Env, ParamBound, SelfTy, Why};
// The parent's own imports of the allocator and `format!` (no new line naming `std`:
// tools/ratchets/std-alloc.txt).
use super::{Alloc, FrameLowering, Member, Store, Want, format, members};

/// What an impl's member fns are made in, kept when the impl's head is made (its module, its
/// generic parameters, their bounds, its `Self`): a member fn's want reads it, never lowers
/// the impl's header again. Its associated types and clauses are the impl's own records
/// (`ImplHead::assoc`, `Store::preds`).
pub struct MemberFrame {
    pub module: LibKey,
    pub generics: u32,
    pub is_const: bool,
    /// `#[rustc_const_unstable(..)]` on the enclosing `const impl`, inherited by member fns
    /// unless overridden by their own const stability attribute.
    pub const_unstable: Option<super::Unstable>,
    /// Bitmask of impl generic type parameter indices (`0..64`) carrying `#[blaze::linear]`.
    pub linear_type_params: u64,
    /// Effect bounds declared on impl generic type parameters `(param_index, row)`.
    pub effect_type_params: OwnedVec<'static, (u32, blaze_effects::ItemRow)>,
    pub params: OwnedVec<'static, (Name, u32)>,
    pub consts: OwnedVec<'static, (u32, PTy)>,
    pub bounds: OwnedVec<'static, ParamBound>,
    pub self_: SelfTy,
}

/// Owned inputs to fn lowering. The store lends a container only until lowering
/// mutates it, so copy each column once and extend it in place for the fn's head.
pub(super) struct FnParent {
    pub(super) module: LibKey,
    pub(super) parent: u32,
    pub(super) linear: u64,
    pub(super) effects: OwnedVec<'static, (u32, blaze_effects::ItemRow)>,
    pub(super) params: OwnedVec<'static, (Name, u32)>,
    pub(super) consts: OwnedVec<'static, (u32, PTy)>,
    pub(super) bounds: Option<OwnedVec<'static, ParamBound>>,
    pub(super) self_: SelfTy,
    pub(super) assoc: OwnedVec<'static, (Name, PTy)>,
}

impl FnParent {
    pub(super) fn new(env: &Env<'_>, parent: u32, linear: u64, effects: &[(u32, blaze_effects::ItemRow)], alloc: Alloc<'static>) -> Self {
        Self {
            module: env.module,
            parent,
            linear,
            effects: OwnedVec::from_slice_in(effects, alloc),
            params: OwnedVec::from_slice_in(env.params, alloc),
            consts: OwnedVec::from_slice_in(env.consts, alloc),
            bounds: match env.bounds {
                Bounds::Done(bounds) => Some(OwnedVec::from_slice_in(bounds, alloc)),
                Bounds::Building(_) => None,
            },
            self_: env.self_,
            assoc: OwnedVec::from_slice_in(env.self_assoc, alloc),
        }
    }
}

/// Whether the fn whose lowered text is `v` takes `self` (its first parameter is `self`,
/// `&self`, `&mut self` or `self: T`): read from the syntax alone, so answering a name needs
/// no signature. The same test as `Store::fn_head`'s `self_param`.
pub(super) fn takes_self(v: &ZirBodyView<'_>) -> Result<bool, Why> {
    let Some(&first) = v.rows(v.list(head::PARAMS))?.first() else { return Ok(false) };
    Ok(lf::Param::decode(first)?.self_kind != lf::SelfKind::No)
}

/// The want that makes `key`'s signature when `key` is a fn of an impl ([`Want::MemberFn`]);
/// `None` for any other key (a trait's fn is made with its trait's members, a free fn by
/// `Want::Fn`).
pub fn member_fn_want<'n, S: NamesSource<'n>>(names: S, keys: &Keys, key: ItemKey) -> Option<Want> {
    let Some(Origin::Member { container, kind: MemberKind::Fn, .. }) = keys.origin(key) else { return None };
    let lib = keys.library_in(names, *container)?;
    matches!(names.detail_of(lib), Some(ItemDetail::Impl)).then_some(Want::MemberFn(lib, key))
}

/// The want that makes the head of the member `key` (a fn or a constant of a trait or an impl)
/// with its container's first: an impl's fn its own [`Want::MemberFn`] (its impl's head first,
/// `Store::step`), an impl's constant its impl's head ([`Want::Impl`]: made with it), a
/// trait's fn or constant its trait's members ([`Want::Members`]: its head first). `None`: the
/// key is no such member front2 filed (its container's head was never made, so no key was
/// derived for it), or its container is no trait or impl.
pub fn member_head_want<'n, S: NamesSource<'n>>(names: S, keys: &Keys, key: ItemKey) -> Option<Want> {
    let Some(Origin::Member { container, kind, .. }) = keys.origin(key) else { return None };
    let lib = keys.library_in(names, *container)?;
    let detail = names.detail_of(lib)?;
    match kind {
        MemberKind::Fn | MemberKind::Const if matches!(detail, ItemDetail::Trait) => Some(Want::Members(lib)),
        MemberKind::Fn => matches!(detail, ItemDetail::Impl).then_some(Want::MemberFn(lib, key)),
        MemberKind::Const => matches!(detail, ItemDetail::Impl).then_some(Want::Impl(lib)),
        MemberKind::Type | MemberKind::Ctor | MemberKind::Anon => None,
    }
}

impl<'n> Store<'n> {
    /// Makes the signature of `fn_`, a fn of impl `impl_` whose head is made: in the impl's
    /// kept frame, with its associated types and its clauses, as `Store::member_fn_head` (a
    /// refusal other than a need is the fn's own gap in `fn_gaps`, never the impl's).
    pub(super) fn member_fn<S: NamesSource<'n>>(&mut self, names: S, keys: &Keys, impl_: LibKey, fn_: ItemKey, lowered: &mut Option<FrameLowering<'n>>) -> Result<(), Why> {
        let whole = Range::new(0, 0);
        let ck = checker_of(impl_);
        let origin = keys.origin(fn_);
        let name: &str = match origin {
            Some(Origin::Member { container, kind: MemberKind::Fn, name }) if *container == ck => name,
            Some(Origin::Item(_) | Origin::Member { .. }) | None => {
                return Err(Why::Program(format!("member fn {fn_:?} is filed as {origin:?}, not as a fn of impl {ck:?}").into_boxed_str(), whole));
            }
        };
        let alloc = self.tys.alloc();
        let ms = with alloc = alloc { members(names, impl_) }
            .map_err(|e| Why::Program(format!("{e}").into_boxed_str(), whole))?;
        for m in ms.0.iter() {
            if !matches!(m.detail, ItemDetail::Fn { .. }) || m.name != name {
                continue;
            }
            names.read_member_signature(m.lib, m.written_by);
            let Some(low) = self.lower_member_frame(names, impl_, m, lowered)
                .map_err(|e| Why::Program(format!("{e}").into_boxed_str(), whole))? else { continue };
            return self.selected_member_fn(names, keys, impl_, fn_, m, &low.low.view());
        }
        // Kotlin-grade trait delegation (`impl Trait for Wrapper by self.inner { ... }` / `;`):
        // if `name` is not explicitly written in the impl body, synthesize the forwarding method
        // from the trait's declaration and register it as an inline member fn (`text_inline: true`).
        // Also checks `self.locals.head_of(impl_)` so function-local delegated impls work too.
        let header_text = names
            .signature_text_of(impl_)
            .map(|it| it.impl_header.unwrap_or(it.text))
            .or_else(|| self.locals.head_of(impl_).and_then(|res| res.ok()).map(|(_, text, _)| text));
        if let Some(header) = header_text {
            let edition = names.crate_of(impl_).and_then(|c| names.edition_of(c)).unwrap_or(Edition::E2024);
            if let Some(delegate_expr) = blaze_zir::impl_delegate_expr(header, edition) {
                let trait_lib = match self.member_frames.get(&ck).map(|f| f.self_) {
                    Some(SelfTy::Ty(_, Some((tlib, _)))) => Some(tlib),
                    Some(SelfTy::None | SelfTy::Trait(_) | SelfTy::Ty(_, None)) | None => None,
                };
                if let Some(trait_lib) = trait_lib {
                    let trait_ms = with alloc = alloc { members(names, trait_lib) }
                        .map_err(|e| Why::Program(format!("{e}").into_boxed_str(), whole))?;
                    for tm in trait_ms.0.iter() {
                        if !matches!(tm.detail, ItemDetail::Fn { .. }) || tm.name != name {
                            continue;
                        }
                        tm.record_signature_if_fn(names);
                        let synth_buf = with alloc = alloc {
                            synthesize_delegated_method(tm.text, tm.name, delegate_expr, edition)
                        }?;
                        let synth_text = match lowered.as_ref() {
                            Some(frame) if frame.scope == impl_ && frame.text == synth_buf.0.as_str() => frame.text,
                            Some(_) | None => self.locals.keep_text(synth_buf.0.as_str()),
                        };
                        let synth_member = Member {
                            lib: impl_,
                            name: tm.name,
                            detail: ItemDetail::Fn { body_holds_items: false },
                            text: synth_text,
                            written_by: None,
                            text_inline: true,
                        };
                        let Some(low) = self.lower_member_frame(names, impl_, &synth_member, lowered)
                            .map_err(|e| Why::Program(format!("{e}").into_boxed_str(), whole))? else { continue };
                        return self.selected_member_fn(names, keys, impl_, fn_, &synth_member, &low.low.view());
                    }
                }
            }
        }
        Err(Why::Program(format!("impl {ck:?} holds no fn `{name}` its crate's cfg keeps").into_boxed_str(), whole))
    }

    fn selected_member_fn<S: NamesSource<'n>>(&mut self, names: S, keys: &Keys, impl_: LibKey, fn_: ItemKey, member: &Member<'n>, v: &ZirBodyView<'_>) -> Result<(), Why> {
        let ck = checker_of(impl_);
        let whole = Range::new(0, 0);
        let alloc = self.tys.alloc();
        let frame = self.member_frames.get(&ck).ok_or_else(|| Why::Program(format!("impl {ck:?}: its head is made but its members' frame is not kept").into_boxed_str(), whole))?;
        let head = self.impls.get(&ck).ok_or_else(|| Why::Program(format!("impl {ck:?}: a member fn asked before its head").into_boxed_str(), whole))?;
        let clauses = self.preds.get(&ck).ok_or_else(|| Why::Program(format!("impl {ck:?}: its head is made but its clauses are not filed").into_boxed_str(), whole))?;
        let env = Env {
            module: frame.module,
            params: &frame.params,
            bounds: Bounds::Done(&frame.bounds),
            self_: frame.self_,
            self_assoc: &head.assoc,
            anon: &[],
            consts: &frame.consts,
            body: None,
        };
        let parent = FnParent::new(&env, frame.generics, frame.linear_type_params, &frame.effect_type_params, alloc);
        let is_const = frame.is_const;
        let unstable = frame.const_unstable.as_ref().map(super::Unstable::copy_owned);
        let inherited = OwnedVec::from_slice_in(&clauses.clauses, alloc);
        let marks = if member.text_inline {
            None
        } else {
            super::super::item_site::member_marks(names, impl_, member.written_by, member.text).map_err(super::super::item_site::MarksLost::why)?
        };
        self.member_fn_head(names, keys, impl_, fn_, Some(ck), parent, &inherited, v, member, marks, is_const, unstable.as_ref())
    }
}

/// Appends a decimal `usize` to a `cap::String` without `std::fmt`.
fn push_usize(out: &mut cap::String, mut n: usize) using alloc: Alloc<'_> {
    let mut buf = [0u8; 20];
    let mut pos = buf.len();
    for digit in buf.iter_mut().rev() {
        pos -= 1;
        *digit = b'0' + u8::try_from(n % 10).unwrap_or(0);
        n /= 10;
        if n == 0 {
            break;
        }
    }
    for &digit in buf.iter().skip(pos) {
        out.push(char::from(digit));
    }
}

/// Synthesizes a forwarding trait-impl method from a trait's method declaration `trait_fn_text`
/// and a delegation target expression `delegate_expr` (e.g. `self.inner` or `self.0`).
///
/// Preserves the receiver (`&self`, `&mut self`, `self`, ...), generic parameters, return type,
/// `using` capability clauses, `where` clauses, `unsafe`/`async`/`const`/`pure` qualifiers,
/// and forwards all non-receiver arguments cleanly to `(<delegate_expr>).<method_name>(...)`.
pub(crate) fn synthesize_delegated_method<'a>(
    trait_fn_text: &str,
    method_name: &str,
    delegate_expr: &str,
    edition: Edition,
) -> Result<Guarded<'a, cap::String>, Why>
using alloc: Alloc<'a>
{
    #[derive(Clone, Copy)]
    struct Tok {
        kind: SyntaxKind,
        start: usize,
        end: usize,
    }

    // The colon scan counts all brackets together (even the '>' of an arrow),
    // independently of the top-level comma scan. Keep '::' in unnamed 2015 types.
    fn type_start(text: &str, t: Tok, depth: &mut usize) -> Option<usize> {
        if matches!(t.kind, L_PAREN | L_BRACK | L_CURLY | L_ANGLE) {
            *depth += 1;
        } else if matches!(t.kind, R_PAREN | R_BRACK | R_CURLY | R_ANGLE) {
            *depth = (*depth).saturating_sub(1);
        } else if t.kind == COLON && *depth == 0
            && text.as_bytes().get(t.end) != Some(&b':')
            && t.start.checked_sub(1).and_then(|i| text.as_bytes().get(i)) != Some(&b':')
        {
            return Some(t.end);
        }
        None
    }

    fn script_type(parser_ed: parser::Edition, trimmed: &str) -> &str {
        // A standalone lexer can consume a script prefix even on
        // malformed input. Preserve that exceptional tokenization.
        let param = parser::LexedStr::new(parser_ed, trimmed);
        let mut depth = 0;
        let mut end = 0;
        let start = (0..param.len()).find_map(|j| {
            let start = end;
            end += param.text_len(j);
            type_start(trimmed, Tok { kind: param.kind(j), start, end }, &mut depth)
        });
        trimmed.get(start.unwrap_or(0)..).unwrap_or(trimmed).trim()
    }

    let whole = Range::new(0, 0);
    let parser_ed = match edition {
        Edition::E2015 => parser::Edition::Edition2015,
        Edition::E2018 => parser::Edition::Edition2018,
        Edition::E2021 => parser::Edition::Edition2021,
        Edition::E2024 => parser::Edition::Edition2024,
    };
    let lexed = parser::LexedStr::new(parser_ed, trait_fn_text);
    if lexed.errors().next().is_some() {
        return Err(Why::Program(format!("delegated trait method `{method_name}` failed to lex").into_boxed_str(), whole));
    }
    let mut toks = guard(cap::Vec::with_capacity(lexed.len().min(1024)), alloc);
    let mut offset = 0usize;
    for i in 0..lexed.len() {
        let start = offset;
        offset += lexed.text_len(i);
        let kind = lexed.kind(i);
        if !kind.is_trivia() {
            toks.0.push(Tok { kind, start, end: offset });
        }
    }
    let word = |t: Tok| trait_fn_text.get(t.start..t.end).unwrap_or("");
    let is_arrow = |i: usize, t: Tok| {
        i.checked_sub(1).and_then(|j| toks.0.get(j))
            .is_some_and(|prev| prev.kind == MINUS && prev.end == t.start)
    };

    // Locate the `fn` keyword at bracket depth 0 (skipping outer attributes `#[...]`).
    let mut depth = 0usize;
    let mut fn_idx = None;
    let mut is_unsafe = false;
    let mut is_async = false;
    for (i, &t) in toks.0.iter().enumerate() {
        if depth == 0 {
            is_unsafe |= t.kind == UNSAFE_KW;
            is_async |= t.kind == ASYNC_KW;
            if t.kind == FN_KW {
                fn_idx = Some(i);
                break;
            }
        }
        if matches!(t.kind, L_PAREN | L_BRACK | L_CURLY) {
            depth += 1;
        } else if matches!(t.kind, R_PAREN | R_BRACK | R_CURLY) {
            depth = depth.saturating_sub(1);
        }
    }
    let Some(fn_idx) = fn_idx else {
        return Err(Why::Program(format!("delegated trait method `{method_name}` has no `fn` keyword").into_boxed_str(), whole));
    };

    // Scan optional `<generics>` right after `fn <name>` and collect type/const parameter names
    // (skipping lifetimes so we never emit invalid late-bound lifetime turbofish).
    let mut at = fn_idx + 2;
    let mut generic_args = guard(cap::Vec::<&str>::new(), alloc);
    if toks.0.get(at).is_some_and(|t| t.kind == L_ANGLE) {
        let mut angle_depth = 0usize;
        let mut paren_depth = 0usize;
        let mut expect_param = true;
        let mut i = at;
        while let Some(&t) = toks.0.get(i) {
            if t.kind == L_ANGLE {
                angle_depth += 1;
                if angle_depth == 1 {
                    expect_param = true;
                }
            } else if t.kind == R_ANGLE && !is_arrow(i, t) {
                angle_depth = angle_depth.saturating_sub(1);
                if angle_depth == 0 {
                    at = i + 1;
                    break;
                }
            } else if matches!(t.kind, L_PAREN | L_BRACK | L_CURLY) {
                paren_depth += 1;
            } else if matches!(t.kind, R_PAREN | R_BRACK | R_CURLY) {
                paren_depth = paren_depth.saturating_sub(1);
            } else if angle_depth == 1 && paren_depth == 0 {
                if t.kind == COMMA {
                    expect_param = true;
                } else if expect_param && matches!(t.kind, LIFETIME_IDENT | CONST_KW | IDENT) {
                    if t.kind == IDENT {
                        generic_args.0.push(word(t));
                    } else if t.kind == CONST_KW {
                        if let Some(&nt) = toks.0.get(i + 1) {
                            if nt.kind == IDENT {
                                generic_args.0.push(word(nt));
                                i += 1;
                            }
                        }
                    }
                    expect_param = false;
                }
            }
            i += 1;
        }
    }

    // Locate parameter list `(...)`.
    let Some(lparen) = toks.0.get(at).filter(|t| t.kind == L_PAREN) else {
        return Err(Why::Program(format!("delegated trait method `{method_name}` has no parameter list").into_boxed_str(), whole));
    };
    let lparen_idx = at;
    let mut p_depth = 0usize;
    let mut rparen_idx = None;
    for (i, &t) in toks.0.iter().enumerate().skip(lparen_idx) {
        if t.kind == L_PAREN {
            p_depth += 1;
        } else if t.kind == R_PAREN {
            p_depth = p_depth.saturating_sub(1);
            if p_depth == 0 {
                rparen_idx = Some((i, t));
                break;
            }
        }
    }
    let Some((rparen_idx, rparen)) = rparen_idx else {
        return Err(Why::Program(format!("delegated trait method `{method_name}` has unclosed `(`").into_boxed_str(), whole));
    };

    // Save the whole receiver and only the type of each forwarded argument.
    let mut param_spans = guard(cap::Vec::<&str>::new(), alloc);
    {
        let mut p_start = lparen_idx + 1;
        let mut br_depth = 0usize;
        let mut ang_depth = 0usize;
        let mut colon_depth = 0usize;
        let mut ty_start = None;
        for (i, &t) in toks.0.iter().enumerate().take(rparen_idx + 1).skip(lparen_idx + 1) {
            let at_end = i == rparen_idx;
            let is_comma = !at_end && br_depth == 0 && ang_depth == 0 && t.kind == COMMA;
            if at_end || is_comma {
                if p_start < i {
                    let (Some(first), Some(last)) = (toks.0.get(p_start), toks.0.get(i - 1)) else {
                        return Err(Why::Program(format!("delegated trait method `{method_name}` has an invalid parameter span").into_boxed_str(), whole));
                    };
                    let s = first.start;
                    let e = last.end;
                    if let Some(slice) = trait_fn_text.get(s..e) {
                        let trimmed = slice.trim();
                        if !trimmed.is_empty() {
                            let forwarded = if param_spans.0.is_empty() {
                                trimmed
                            } else if trimmed.starts_with("#!") || trimmed.starts_with("---") {
                                script_type(parser_ed, trimmed)
                            } else {
                                trait_fn_text.get(ty_start.unwrap_or(s)..e).unwrap_or(trimmed).trim()
                            };
                            param_spans.0.push(forwarded);
                        }
                    }
                }
                p_start = i + 1;
                colon_depth = 0;
                ty_start = None;
                continue;
            }
            if !param_spans.0.is_empty() && ty_start.is_none() {
                ty_start = type_start(trait_fn_text, t, &mut colon_depth);
            }
            if matches!(t.kind, L_PAREN | L_BRACK | L_CURLY) {
                br_depth += 1;
            } else if matches!(t.kind, R_PAREN | R_BRACK | R_CURLY) {
                br_depth = br_depth.saturating_sub(1);
            } else if br_depth == 0 && t.kind == L_ANGLE {
                ang_depth += 1;
            } else if br_depth == 0 && t.kind == R_ANGLE && !is_arrow(i, t) {
                ang_depth = ang_depth.saturating_sub(1);
            }
        }
    }
    let Some(&self_param) = param_spans.0.first() else {
        return Err(Why::Program(format!("delegated trait method `{method_name}` has no receiver").into_boxed_str(), whole));
    };

    // Find end of signature after `)`: stop at `;` or body `{`, skipping `using {}` and `where const { ... }`.
    let mut sig_end_byte = trait_fn_text.len();
    let mut tail_depth = 0usize;
    let mut skip_brace_depth: Option<usize> = None;
    for (i, &t) in toks.0.iter().enumerate().skip(rparen_idx + 1) {
        if let Some(target_d) = skip_brace_depth {
            if matches!(t.kind, L_CURLY | L_PAREN | L_BRACK) {
                tail_depth += 1;
            } else if matches!(t.kind, R_CURLY | R_PAREN | R_BRACK) {
                tail_depth = tail_depth.saturating_sub(1);
                if tail_depth == target_d {
                    skip_brace_depth = None;
                }
            }
            continue;
        }
        if tail_depth == 0 {
            if t.kind == SEMICOLON {
                sig_end_byte = t.start;
                break;
            }
            if t.kind == L_CURLY {
                let is_using_or_const = i > rparen_idx + 1
                    && toks.0.get(i - 1).is_some_and(|&prev| {
                        prev.kind == CONST_KW || (prev.kind == IDENT && word(prev) == "using")
                    });
                if is_using_or_const {
                    skip_brace_depth = Some(tail_depth);
                    tail_depth += 1;
                    continue;
                }
                sig_end_byte = t.start;
                break;
            }
        }
        if matches!(t.kind, L_PAREN | L_BRACK | L_CURLY) {
            tail_depth += 1;
        } else if matches!(t.kind, R_PAREN | R_BRACK | R_CURLY) {
            tail_depth = tail_depth.saturating_sub(1);
        }
    }

    let prefix = trait_fn_text.get(..lparen.end).ok_or_else(|| {
        Why::Program(format!("delegated trait method `{method_name}` has an invalid prefix span").into_boxed_str(), whole)
    })?;
    let suffix = trait_fn_text.get(rparen.start..sig_end_byte).ok_or_else(|| {
        Why::Program(format!("delegated trait method `{method_name}` has an invalid suffix span").into_boxed_str(), whole)
    })?.trim_end();
    let mut out = guard(
        cap::String::with_capacity(trait_fn_text.len().saturating_add(delegate_expr.len()).saturating_add(64).min(4096)),
        alloc,
    );
    out.0.push_str(prefix);
    out.0.push_str(self_param);
    let arg_count = param_spans.0.len().saturating_sub(1);
    for (idx_arg, &ty_slice) in param_spans.0.iter().skip(1).enumerate() {
        out.0.push_str(", __blaze_del_arg");
        push_usize(&mut out.0, idx_arg);
        out.0.push_str(": ");
        out.0.push_str(ty_slice);
    }
    out.0.push_str(suffix);
    out.0.push_str(" { ");
    if is_unsafe {
        out.0.push_str("unsafe { ");
    }
    out.0.push_str("(");
    out.0.push_str(delegate_expr);
    out.0.push_str(").");
    out.0.push_str(method_name);
    if !generic_args.0.is_empty() {
        out.0.push_str("::<");
        for (i, g) in generic_args.0.iter().enumerate() {
            if i > 0 {
                out.0.push_str(", ");
            }
            out.0.push_str(g);
        }
        out.0.push_str(">");
    }
    out.0.push_str("(");
    for i in 0..arg_count {
        if i > 0 {
            out.0.push_str(", ");
        }
        out.0.push_str("__blaze_del_arg");
        push_usize(&mut out.0, i);
    }
    out.0.push_str(")");
    if is_async {
        out.0.push_str(".await");
    }
    if is_unsafe {
        out.0.push_str(" }");
    }
    out.0.push_str(" }");
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::{Edition, synthesize_delegated_method};

    fn assert_synth(trait_fn: &str, name: &str, delegate: &str, expected: &str) {
        let alloc = blaze_own::testing::heap().alloc();
        let out = with alloc = alloc {
            synthesize_delegated_method(trait_fn, name, delegate, Edition::E2024)
        }
        .unwrap_or_else(|e| panic!("synthesis failed for `{trait_fn}`: {e:?}"));
        assert_eq!(out.0.as_str(), expected);
    }

    #[test]
    fn synthesizes_delegated_methods_across_receivers_generics_and_using() {
        // Shared receiver `&self` with arguments.
        assert_synth(
            "fn greet(&self, prefix: &str, n: usize) -> i32;",
            "greet",
            "self.inner",
            "fn greet(&self, __blaze_del_arg0: &str, __blaze_del_arg1: usize) -> i32 { (self.inner).greet(__blaze_del_arg0, __blaze_del_arg1) }",
        );
        assert_synth(
            "fn send(&self, Pair { left: a, right: b }: crate::Pair, item: /* keep */ fn(i32, i32) -> u8);",
            "send",
            "self.inner",
            "fn send(&self, __blaze_del_arg0: crate::Pair, __blaze_del_arg1: /* keep */ fn(i32, i32) -> u8) { (self.inner).send(__blaze_del_arg0, __blaze_del_arg1) }",
        );
        // Mutable receiver `&mut self` + destructuring pattern + provided default body replaced.
        assert_synth(
            "fn update(&mut self, (a, b): (i32, i32)) -> i32 { a + b }",
            "update",
            "self.0",
            "fn update(&mut self, __blaze_del_arg0: (i32, i32)) -> i32 { (self.0).update(__blaze_del_arg0) }",
        );
        // Owned receiver `self` + lifetime + type + const generics + `where` clause.
        assert_synth(
            "fn map<'a, U: Clone, const N: usize>(self, x: &'a U) -> [U; N] where U: Copy;",
            "map",
            "self.inner",
            "fn map<'a, U: Clone, const N: usize>(self, __blaze_del_arg0: &'a U) -> [U; N] where U: Copy { (self.inner).map::<U, N>(__blaze_del_arg0) }",
        );
        // Blaze `using` capability clause & empty `using {}`.
        assert_synth(
            "fn alloc_work(&self, n: usize) -> usize using alloc: Alloc<'_>;",
            "alloc_work",
            "self.inner",
            "fn alloc_work(&self, __blaze_del_arg0: usize) -> usize using alloc: Alloc<'_> { (self.inner).alloc_work(__blaze_del_arg0) }",
        );
        assert_synth(
            "fn pure_work(&self) -> i32 using {} { 1 }",
            "pure_work",
            "self.inner",
            "fn pure_work(&self) -> i32 using {} { (self.inner).pure_work() }",
        );
        // `unsafe` and `async` qualifiers preserved cleanly.
        assert_synth(
            "unsafe fn raw_len(&self) -> usize;",
            "raw_len",
            "self.inner",
            "unsafe fn raw_len(&self) -> usize { unsafe { (self.inner).raw_len() } }",
        );
        assert_synth(
            "async fn fetch(&self, id: u64) -> i32;",
            "fetch",
            "self.client",
            "async fn fetch(&self, __blaze_del_arg0: u64) -> i32 { (self.client).fetch(__blaze_del_arg0).await }",
        );
    }
}
