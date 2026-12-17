//! Range copies for the transcriber: a fragment's tokens written as one run, and `$($x)*` over
//! a run of token trees as one run of fragments, instead of one stack entry per iteration and one
//! context lookup per token.
//!
//! The strategy is a type parameter at one seam ([`Copying`]): over the linear matcher's
//! [`Flat`] the transcriber copies runs; over the position-set matcher's [`Bindings`] (the exact
//! mode, and the oracle's other side) it writes token by token as before. The two write equal
//! tokens, spacings, contexts and origins; the oracle (`super::rules_oracle`) compares them on
//! every arm, and [`CopyPlant::DropLastToken`] is the planted bug it must report.
//!
//! What a run does per token, and why it equals the token-by-token writer
//! (`transcribe::push`):
//! - its context: looked up (the transcriber's memo, else made) only when the token's source
//!   context differs from the token before's in the run; the token-by-token writer finds the
//!   same context in its memo then, so the same contexts are made in the same order;
//! - its kind: [`written`] (an identifier or literal `Alone`); the token before, when an
//!   identifier or literal, is made `JointHidden` exactly when [`joint`] says so, which is
//!   `transcribe::join_prev`'s decision (the run's first token is joined by the caller);
//! - after each fragment, [`set_last_alone`], as the token-by-token writer does after each.

use crate::atoms::wide;
use core::sync::atomic::{AtomicBool, Ordering};

use super::{
    input::View,
    linear::{Flat, Values},
    matcher::{Bindings, Toks},
};
use crate::{
    error::ExpandError,
    expand::Out,
    expansion::TokenOrigin,
    tokens::{Ctx, Spacing, TokenKind},
};

/// How the transcriber writes a match's fragments: the seam between the two matchers' values
/// (`strategy-is-a-type-parameter`).
pub(crate) trait Copying: Values {
    /// Fragments are copied as runs ([`copy_frags`]); else token by token.
    const RANGES: bool;
    /// A whole top-level repetition captured without individual bindings.
    fn direct_run(&self, binder: u32) -> Option<(Toks, u32)>;
}

impl Copying for Flat<'_> {
    const RANGES: bool = true;

    fn direct_run(&self, binder: u32) -> Option<(Toks, u32)> {
        self.run(binder)
    }
}

impl Copying for Bindings {
    const RANGES: bool = false;

    fn direct_run(&self, _binder: u32) -> Option<(Toks, u32)> {
        None
    }
}

/// A bug planted in the range copy, for the oracle's control: with one planted, the oracle
/// must count arms different.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum CopyPlant {
    Off = 0,
    /// Each range copy leaves out its last token.
    DropLastToken = 1,
}

static DROP_LAST: AtomicBool = AtomicBool::new(false);

/// Plants `plant` in the range copy for the process (the oracle's control; a test binary of
/// its own sets it, as no other expansion of that process may see it).
#[doc(hidden)]
pub fn rules_copy_plant(plant: CopyPlant) {
    let drop_last = match plant {
        CopyPlant::Off => false,
        CopyPlant::DropLastToken => true,
    };
    DROP_LAST.store(drop_last, Ordering::Relaxed);
}

/// What a token's context is looked up by: its stream's role and its context there, as the
/// transcriber's memo keys it.
pub(super) fn source_key(out: &Out<'_, '_>, origin: TokenOrigin) -> Result<(u8, u32), ExpandError> {
    let foreign = ExpandError::ForeignOrigin { origin };
    let (role, stream, at) = match origin {
        TokenOrigin::Input(at) => (0, out.call.input(), at),
        TokenOrigin::AttrArgs(at) => (1, out.call.attr_args().ok_or(foreign)?, at),
        TokenOrigin::Def(at) => (2, out.def.body(), at),
        TokenOrigin::Params(at) => (3, out.def.params().ok_or(foreign)?, at),
        TokenOrigin::Made(transparency) => return Ok((4 + transparency.byte(), 0)),
    };
    let token = stream.tokens().get(wide(at)).ok_or(foreign)?;
    Ok((role, token.ctx.raw()))
}

/// A token's `JointHidden` is cleared to `Alone` when written, and restored only when the next
/// token written comes right after it in the same call-input stream ([`joint`]). A punctuation's
/// `Joint` (glued to another punctuation, e.g. `::`, `..=`) is preserved.
pub(super) fn written(kind: TokenKind) -> TokenKind {
    match kind {
        TokenKind::Ident { .. } | TokenKind::Literal { .. } => kind.with_spacing(Spacing::Alone),
        TokenKind::Punct { char, spacing: Spacing::JointHidden } => {
            TokenKind::Punct { char, spacing: Spacing::Alone }
        }
        TokenKind::Punct { spacing: Spacing::Joint | Spacing::Alone, .. }
        | TokenKind::Open(_) | TokenKind::Close(_) => kind,
    }
}

/// A call-input token written by a declarative macro: like [`written`], and strips doc-comment
/// provenance (`DocStrRaw(n)` -> `StrRaw(n)`, `DocStr` -> `Str`), matching rustc's
/// `desugar_doc_comments` at the declarative-macro input boundary.
pub(super) fn written_input(kind: TokenKind) -> TokenKind {
    match written(kind) {
        TokenKind::Literal { kind, suffix_len, spacing } => {
            TokenKind::Literal { kind: kind.without_doc_provenance(), suffix_len, spacing }
        }
        other @ (TokenKind::Ident { .. } | TokenKind::Punct { .. }
        | TokenKind::Open(_) | TokenKind::Close(_)) => other,
    }
}

/// Whether a written token from `a` is `JointHidden` with the token from `b` written after it:
/// both from the call's input (`Input` or `AttrArgs`), `b` right after `a` there, `a` not `Alone`
/// in it, and both of one edition. Tokens from a macro definition's RHS template (`Def` / `Params`)
/// never carry `JointHidden`, matching rustc's `mbe/quoted.rs` (which keeps only `Spacing::Joint`
/// on glued punctuation). A fragment's last token, joint with the `,` after it in the call
/// (`[u8, u16]`), is not joint with the `as` the template writes after it (`$Src as`).
pub(super) fn joint(out: &Out<'_, '_>, a: TokenOrigin, b: TokenOrigin) -> bool {
    let (stream, i, j) = match (a, b) {
        (TokenOrigin::Input(i), TokenOrigin::Input(j)) => (out.call.input(), i, j),
        (TokenOrigin::AttrArgs(i), TokenOrigin::AttrArgs(j)) => match out.call.attr_args() {
            Some(args) => (args, i, j),
            None => return false,
        },
        (TokenOrigin::Input(_), TokenOrigin::AttrArgs(_))
        | (TokenOrigin::AttrArgs(_), TokenOrigin::Input(_))
        | (TokenOrigin::Def(_) | TokenOrigin::Params(_) | TokenOrigin::Made(_), _)
        | (_, TokenOrigin::Def(_) | TokenOrigin::Params(_) | TokenOrigin::Made(_)) => return false,
    };
    if i.checked_add(1) != Some(j) {
        return false;
    }
    let tokens = stream.tokens();
    let (Some(ti), Some(tj)) = (tokens.get(wide(i)), tokens.get(wide(j))) else {
        return false;
    };
    ti.kind.spacing() != Spacing::Alone
        && (ti.ctx == tj.ctx || stream.edition_of(ti.ctx) == stream.edition_of(tj.ctx))
}

/// tt's `extend_with_tt_alone`: the last token written that is not a close, if punctuation,
/// made `Alone`.
pub(super) fn set_last_alone(out: &mut Out<'_, '_>) {
    let tokens = out.exp.tokens.tokens();
    let last = tokens.iter().enumerate().rev().find(|(_, t)| !matches!(t.kind, TokenKind::Close(_)));
    if let Some((at, _)) = last.filter(|(_, t)| matches!(t.kind, TokenKind::Punct { .. })) {
        out.exp.tokens.set_spacing(at, Spacing::Alone);
    }
}

/// Writes the fragments `frag(0)..frag(count)` of `view`, each a non-empty range, one after
/// another as one run; with `alone`, [`set_last_alone`] after each. The caller has joined the
/// first token to what was written before (`transcribe::join_prev`). `ctx_of` is the
/// transcriber's memo: the context for a token of `origin`, whose [`source_key`] is given.
pub(super) fn copy_frags(
    out: &mut Out<'_, '_>,
    view: &View<'_, '_>,
    count: u32,
    frag: impl Fn(u32) -> Option<Toks>,
    alone: bool,
    mut ctx_of: impl FnMut(&mut Out<'_, '_>, TokenOrigin, (u8, u32)) -> Result<Ctx, ExpandError>,
) -> Result<(), ExpandError> {
    let plant = DROP_LAST.load(Ordering::Relaxed);
    // The context of the run so far: its source key, and the context made for it.
    let mut cur: Option<((u8, u32), Ctx)> = None;
    // The origin of the token written last in this run, when an identifier or literal.
    let mut prev: Option<TokenOrigin> = None;
    for f in 0..count {
        let toks = frag(f).ok_or(ExpandError::ForeignOrigin { origin: super::SITE })?;
        let end = match plant && f + 1 == count {
            true => toks.end.saturating_sub(1),
            false => toks.end,
        };
        let n = wide(end.saturating_sub(toks.at));
        out.exp.tokens.try_reserve(n, 0)?;
        out.exp.origins.try_reserve(n, crate::error::Table::Tokens)?;
        for at in toks.at..end {
            let origin = view.origin(at);
            if matches!(prev, Some(before) if joint(out, before, origin)) {
                let last = out.exp.tokens.len().checked_sub(1).ok_or(ExpandError::ForeignOrigin { origin })?;
                out.exp.tokens.set_spacing(last, Spacing::JointHidden);
            }
            let this = source_key(out, origin)?;
            let ctx = match cur {
                Some((key, ctx)) if key == this => ctx,
                Some(_) | None => {
                    let ctx = ctx_of(out, origin, this)?;
                    cur = Some((this, ctx));
                    ctx
                }
            };
            let kind = written_input(view.kind(at));
            out.push_whole_ctx(kind, view.whole(at), origin, ctx)?;
            prev = match kind {
                TokenKind::Ident { .. }
                | TokenKind::Literal { .. }
                | TokenKind::Punct { spacing: Spacing::Alone, .. } => Some(origin),
                TokenKind::Punct { spacing: Spacing::Joint | Spacing::JointHidden, .. }
                | TokenKind::Open(_) | TokenKind::Close(_) => None,
            };
        }
        if alone {
            set_last_alone(out);
            if out.exp.tokens.tokens().last().map_or(false, |last| {
                matches!(last.kind, TokenKind::Punct { spacing: Spacing::Alone, .. })
            }) {
                prev = Some(*out.exp.origins.last().ok_or(ExpandError::ForeignOrigin { origin: super::SITE })?);
            }
        }
    }
    Ok(())
}
