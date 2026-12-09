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
use blaze_own::cap;
use blaze_zir::body::{ZirBodyView, form as lf, head};
use blaze_surface::{Edition, ItemDetail, Range};
use blaze_typeck::{ItemKey, Name, PClause, PTy};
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
use super::{Alloc, Member, Store, Want, format, lower_alloc, members};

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
    pub effect_type_params: blaze_own::Vec<(u32, blaze_effects::ItemRow), Alloc<'static>>,
    pub params: blaze_own::Vec<(Name, u32), Alloc<'static>>,
    pub consts: blaze_own::Vec<(u32, PTy), Alloc<'static>>,
    pub bounds: blaze_own::Vec<ParamBound, Alloc<'static>>,
    pub self_: SelfTy,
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
    match names.detail_of(lib) {
        Some(ItemDetail::Impl) => Some(Want::MemberFn(lib, key)),
        _ => None,
    }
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
    match (names.detail_of(lib)?, kind) {
        (ItemDetail::Impl, MemberKind::Fn) => Some(Want::MemberFn(lib, key)),
        (ItemDetail::Impl, MemberKind::Const) => Some(Want::Impl(lib)),
        (ItemDetail::Trait, MemberKind::Fn | MemberKind::Const) => Some(Want::Members(lib)),
        _ => None,
    }
}

impl<'n> Store<'n> {
    /// Makes the signature of `fn_`, a fn of impl `impl_` whose head is made: in the impl's
    /// kept frame, with its associated types and its clauses, as `Store::member_fn_head` (a
    /// refusal other than a need is the fn's own gap in `fn_gaps`, never the impl's).
    pub(super) fn member_fn<S: NamesSource<'n>>(&mut self, names: S, keys: &Keys, impl_: LibKey, fn_: ItemKey) -> Result<(), Why> {
        let whole = Range::new(0, 0);
        let ck = checker_of(impl_);
        let name: &str = match keys.origin(fn_) {
            Some(Origin::Member { container, kind: MemberKind::Fn, name }) if *container == ck => name,
            other => return Err(Why::Program(format!("member fn {fn_:?} is filed as {other:?}, not as a fn of impl {ck:?}").into_boxed_str(), whole)),
        };
        let alloc = self.tys.alloc();
        let ms = with alloc = alloc { members(names, impl_) }
            .map_err(|e| Why::Program(format!("{e}").into_boxed_str(), whole))?;
        for m in ms.0.iter() {
            if !matches!(m.detail, ItemDetail::Fn { .. }) || m.name != name {
                continue;
            }
            names.read_member_signature(m.lib, m.written_by);
            let low = lower_alloc(names, impl_, m.text, alloc).map_err(|e| Why::Program(format!("{e}").into_boxed_str(), whole))?;
            let v = low.view();
            if v.cfg_out() {
                continue;
            }
            let frame = self.member_frames.get(&ck).ok_or_else(|| Why::Program(format!("impl {ck:?}: its head is made but its members' frame is not kept").into_boxed_str(), whole))?;
            let (module, generics, is_const, self_, parent_linear) = (frame.module, frame.generics, frame.is_const, frame.self_, frame.linear_type_params);
            let container_const_unstable = frame.const_unstable.as_ref().map(super::Unstable::copy_owned);
            let mut parent_effects = blaze_own::Vec::with_capacity_in(frame.effect_type_params.len(), alloc);
            parent_effects.extend_from_slice(&frame.effect_type_params);
            let mut params = blaze_own::Vec::with_capacity_in(frame.params.len(), alloc);
            params.extend_from_slice(&frame.params);
            let mut consts = blaze_own::Vec::with_capacity_in(frame.consts.len(), alloc);
            consts.extend_from_slice(&frame.consts);
            let mut bounds = blaze_own::Vec::with_capacity_in(frame.bounds.len(), alloc);
            bounds.extend_from_slice(&frame.bounds);
            let head = self.impls.get(&ck).ok_or_else(|| Why::Program(format!("impl {ck:?}: a member fn asked before its head").into_boxed_str(), whole))?;
            let mut self_assoc = blaze_own::Vec::with_capacity_in(head.assoc.len(), alloc);
            self_assoc.extend_from_slice(&head.assoc);
            let clauses = self.preds.get(&ck).ok_or_else(|| Why::Program(format!("impl {ck:?}: its head is made but its clauses are not filed").into_boxed_str(), whole))?;
            let mut inherited: blaze_own::Vec<PClause, Alloc<'static>> = blaze_own::Vec::with_capacity_in(clauses.clauses.len(), alloc);
            inherited.extend_from_slice(&clauses.clauses);
            let env = Env { module, params: &params, bounds: Bounds::Done(&bounds), self_, self_assoc: &self_assoc, anon: &[], consts: &consts, body: None };
            let marks = super::super::item_site::member_marks(names, impl_, m.written_by, m.text).map_err(super::super::item_site::MarksLost::why)?;
            return self.member_fn_head(names, keys, impl_, fn_, Some(ck), &env, generics, parent_linear, &parent_effects, &inherited, &v, m, marks, is_const, container_const_unstable.as_ref());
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
                    _ => None,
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
                        let synth_text: &'n str = self.locals.keep_text(synth_buf.0.as_str());
                        let low = lower_alloc(names, impl_, synth_text, alloc)
                            .map_err(|e| Why::Program(format!("{e}").into_boxed_str(), whole))?;
                        let v = low.view();
                        if v.cfg_out() {
                            continue;
                        }
                        let frame = self.member_frames.get(&ck).ok_or_else(|| {
                            Why::Program(format!("impl {ck:?}: its head is made but its members' frame is not kept").into_boxed_str(), whole)
                        })?;
                        let (module, generics, is_const, self_, parent_linear) = (frame.module, frame.generics, frame.is_const, frame.self_, frame.linear_type_params);
                        let container_const_unstable = frame.const_unstable.as_ref().map(super::Unstable::copy_owned);
                        let mut parent_effects = blaze_own::Vec::with_capacity_in(frame.effect_type_params.len(), alloc);
                        parent_effects.extend_from_slice(&frame.effect_type_params);
                        let mut params = blaze_own::Vec::with_capacity_in(frame.params.len(), alloc);
                        params.extend_from_slice(&frame.params);
                        let mut consts = blaze_own::Vec::with_capacity_in(frame.consts.len(), alloc);
                        consts.extend_from_slice(&frame.consts);
                        let mut bounds = blaze_own::Vec::with_capacity_in(frame.bounds.len(), alloc);
                        bounds.extend_from_slice(&frame.bounds);
                        let head = self.impls.get(&ck).ok_or_else(|| {
                            Why::Program(format!("impl {ck:?}: a member fn asked before its head").into_boxed_str(), whole)
                        })?;
                        let mut self_assoc = blaze_own::Vec::with_capacity_in(head.assoc.len(), alloc);
                        self_assoc.extend_from_slice(&head.assoc);
                        let clauses = self.preds.get(&ck).ok_or_else(|| {
                            Why::Program(format!("impl {ck:?}: its head is made but its clauses are not filed").into_boxed_str(), whole)
                        })?;
                        let mut inherited: blaze_own::Vec<PClause, Alloc<'static>> = blaze_own::Vec::with_capacity_in(clauses.clauses.len(), alloc);
                        inherited.extend_from_slice(&clauses.clauses);
                        let env = Env { module, params: &params, bounds: Bounds::Done(&bounds), self_, self_assoc: &self_assoc, anon: &[], consts: &consts, body: None };
                        let synth_member = Member {
                            lib: impl_,
                            name: tm.name,
                            detail: ItemDetail::Fn { body_holds_items: false },
                            text: synth_text,
                            written_by: None,
                            text_inline: true,
                        };
                        return self.member_fn_head(
                            names,
                            keys,
                            impl_,
                            fn_,
                            Some(ck),
                            &env,
                            generics,
                            parent_linear,
                            &parent_effects,
                            &inherited,
                            &v,
                            &synth_member,
                            None,
                            is_const,
                            container_const_unstable.as_ref(),
                        );
                    }
                }
            }
        }
        Err(Why::Program(format!("impl {ck:?} holds no fn `{name}` its crate's cfg keeps").into_boxed_str(), whole))
    }
}

/// Appends a decimal `usize` to a `cap::String` without `std::fmt`.
fn push_usize(out: &mut cap::String, mut n: usize) using alloc: Alloc<'_> {
    let mut buf = [0u8; 20];
    let mut pos = buf.len();
    loop {
        pos -= 1;
        buf[pos] = b'0' + u8::try_from(n % 10).unwrap_or(0);
        n /= 10;
        if n == 0 {
            break;
        }
    }
    if let Ok(s) = core::str::from_utf8(&buf[pos..]) {
        out.push_str(s);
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
    let mut toks = guard(cap::Vec::with_capacity(lexed.len()), alloc);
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

    // Locate the `fn` keyword at bracket depth 0 (skipping outer attributes `#[...]`).
    let mut depth = 0usize;
    let mut fn_idx = None;
    let mut is_unsafe = false;
    let mut is_async = false;
    for (i, &t) in toks.0.iter().enumerate() {
        if depth == 0 {
            match t.kind {
                UNSAFE_KW => is_unsafe = true,
                ASYNC_KW => is_async = true,
                FN_KW => {
                    fn_idx = Some(i);
                    break;
                }
                _ => {}
            }
        }
        match t.kind {
            L_PAREN | L_BRACK | L_CURLY => depth += 1,
            R_PAREN | R_BRACK | R_CURLY => depth = depth.saturating_sub(1),
            _ => {}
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
        while i < toks.0.len() {
            let t = toks.0[i];
            match t.kind {
                L_ANGLE => {
                    angle_depth += 1;
                    if angle_depth == 1 {
                        expect_param = true;
                    }
                }
                R_ANGLE => {
                    let is_arrow = i > 0
                        && toks.0[i - 1].kind == MINUS
                        && toks.0[i - 1].end == t.start;
                    if !is_arrow {
                        angle_depth = angle_depth.saturating_sub(1);
                        if angle_depth == 0 {
                            at = i + 1;
                            break;
                        }
                    }
                }
                L_PAREN | L_BRACK | L_CURLY => paren_depth += 1,
                R_PAREN | R_BRACK | R_CURLY => paren_depth = paren_depth.saturating_sub(1),
                COMMA if angle_depth == 1 && paren_depth == 0 => {
                    expect_param = true;
                }
                LIFETIME_IDENT if angle_depth == 1 && paren_depth == 0 && expect_param => {
                    expect_param = false;
                }
                CONST_KW if angle_depth == 1 && paren_depth == 0 && expect_param => {
                    if let Some(&nt) = toks.0.get(i + 1)
                        && nt.kind == IDENT
                    {
                        generic_args.0.push(word(nt));
                        i += 1;
                    }
                    expect_param = false;
                }
                IDENT if angle_depth == 1 && paren_depth == 0 && expect_param => {
                    generic_args.0.push(word(t));
                    expect_param = false;
                }
                _ => {}
            }
            i += 1;
        }
    }

    // Locate parameter list `(...)`.
    if !toks.0.get(at).is_some_and(|t| t.kind == L_PAREN) {
        return Err(Why::Program(format!("delegated trait method `{method_name}` has no parameter list").into_boxed_str(), whole));
    }
    let lparen_idx = at;
    let mut p_depth = 0usize;
    let mut rparen_idx = None;
    for (i, &t) in toks.0.iter().enumerate().skip(lparen_idx) {
        match t.kind {
            L_PAREN => p_depth += 1,
            R_PAREN => {
                p_depth = p_depth.saturating_sub(1);
                if p_depth == 0 {
                    rparen_idx = Some(i);
                    break;
                }
            }
            _ => {}
        }
    }
    let Some(rparen_idx) = rparen_idx else {
        return Err(Why::Program(format!("delegated trait method `{method_name}` has unclosed `(`").into_boxed_str(), whole));
    };

    // Split parameter ranges at top-level commas inside `(...)`.
    let mut param_spans = guard(cap::Vec::<&str>::new(), alloc);
    {
        let mut p_start = lparen_idx + 1;
        let mut br_depth = 0usize;
        let mut ang_depth = 0usize;
        for i in lparen_idx + 1..=rparen_idx {
            let at_end = i == rparen_idx;
            let is_comma = !at_end && br_depth == 0 && ang_depth == 0 && toks.0[i].kind == COMMA;
            if at_end || is_comma {
                if p_start < i {
                    let s = toks.0[p_start].start;
                    let e = toks.0[i - 1].end;
                    if let Some(slice) = trait_fn_text.get(s..e) {
                        let trimmed = slice.trim();
                        if !trimmed.is_empty() {
                            param_spans.0.push(trimmed);
                        }
                    }
                }
                p_start = i + 1;
                continue;
            }
            let t = toks.0[i];
            match t.kind {
                L_PAREN | L_BRACK | L_CURLY => br_depth += 1,
                R_PAREN | R_BRACK | R_CURLY => br_depth = br_depth.saturating_sub(1),
                L_ANGLE if br_depth == 0 => ang_depth += 1,
                R_ANGLE if br_depth == 0 => {
                    let is_arrow = i > 0 && toks.0[i - 1].kind == MINUS && toks.0[i - 1].end == t.start;
                    if !is_arrow {
                        ang_depth = ang_depth.saturating_sub(1);
                    }
                }
                _ => {}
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
    for i in rparen_idx + 1..toks.0.len() {
        let t = toks.0[i];
        if let Some(target_d) = skip_brace_depth {
            match t.kind {
                L_CURLY | L_PAREN | L_BRACK => tail_depth += 1,
                R_CURLY | R_PAREN | R_BRACK => {
                    tail_depth = tail_depth.saturating_sub(1);
                    if tail_depth == target_d {
                        skip_brace_depth = None;
                    }
                }
                _ => {}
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
                    && (toks.0[i - 1].kind == CONST_KW
                        || (toks.0[i - 1].kind == IDENT && word(toks.0[i - 1]) == "using"));
                if is_using_or_const {
                    skip_brace_depth = Some(tail_depth);
                    tail_depth += 1;
                    continue;
                }
                sig_end_byte = t.start;
                break;
            }
        }
        match t.kind {
            L_PAREN | L_BRACK | L_CURLY => tail_depth += 1,
            R_PAREN | R_BRACK | R_CURLY => tail_depth = tail_depth.saturating_sub(1),
            _ => {}
        }
    }

    let mut out = guard(
        cap::String::with_capacity(trait_fn_text.len() + delegate_expr.len() + 64),
        alloc,
    );
    let prefix = trait_fn_text.get(..toks.0[lparen_idx].end).unwrap_or("");
    out.0.push_str(prefix);
    out.0.push_str(self_param);
    let arg_count = param_spans.0.len().saturating_sub(1);
    for (idx_arg, &param_text) in param_spans.0.iter().skip(1).enumerate() {
        out.0.push_str(", __blaze_del_arg");
        push_usize(&mut out.0, idx_arg);
        out.0.push_str(": ");
        // Extract the type after the first top-level `:` (not `::`), falling back to whole slice
        // for 2015-edition unnamed trait parameters (`fn f(&self, i32)`).
        let p_lex = parser::LexedStr::new(parser_ed, param_text);
        let mut p_off = 0usize;
        let mut p_d = 0usize;
        let mut ty_slice = param_text;
        for j in 0..p_lex.len() {
            let s = p_off;
            p_off += p_lex.text_len(j);
            let k = p_lex.kind(j);
            match k {
                L_PAREN | L_BRACK | L_CURLY | L_ANGLE => p_d += 1,
                R_PAREN | R_BRACK | R_CURLY | R_ANGLE => p_d = p_d.saturating_sub(1),
                COLON if p_d == 0 => {
                    let next_byte = param_text.as_bytes().get(p_off).copied();
                    let prev_byte = s.checked_sub(1).and_then(|b| param_text.as_bytes().get(b).copied());
                    if next_byte != Some(b':') && prev_byte != Some(b':') {
                        ty_slice = param_text.get(p_off..).unwrap_or(param_text).trim();
                        break;
                    }
                }
                _ => {}
            }
        }
        out.0.push_str(ty_slice);
    }
    let suffix = trait_fn_text.get(toks.0[rparen_idx].start..sig_end_byte).unwrap_or(")").trim_end();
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
    use super::*;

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
