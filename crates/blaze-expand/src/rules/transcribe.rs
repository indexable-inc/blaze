//! The transcriber: an arm's template operations run on an explicit stack, each token written
//! straight into the expansion with its origin, its context made once per source context.

use crate::atoms::wide;
use crate::frame::Frame;
use blaze_own::Alloc;
use blaze_own::cap::Vec as CapVec;
use parser::SyntaxKind;

use super::{
    Arm, Bound, CallError, ConcatElem, DEPTH_BOUND, DefTok, Engine, Frag, Msg, NONE, Op, REP_LIMIT, RepKind,
    SITE, Sep, push_match,
    copy::{self, Copying, set_last_alone, written, written_input},
    input::View,
    linear::{NodeKind, Values},
    matcher::{Fragment, Origin, Toks},
};
use crate::{
    error::{ExpandError, StreamError, Table},
    expand::Out,
    guarded::{Guarded, guard},
    literal::Buf,
    expansion::TokenOrigin,
    tokens::{Ctx, Delim, Ident, LitKind, Raw, Spacing, StreamMark, TokenKind, WholeText, index, probe_row, row_slot},
};

/// One repetition's place: rustc's `NestingState`.
#[derive(Clone, Copy, Debug)]
struct Nesting {
    idx: u32,
    len: u32,
}

/// A metavariable's value as the transcriber puts it.
#[derive(Clone, Copy, Debug)]
enum Value {
    Fragment(Fragment),
    /// What a failed match bound, as its placeholder.
    Missing(Frag),
}

/// What a sequence of operations on the stack is.
#[derive(Clone, Copy, Debug)]
enum Seq {
    Top,
    Group { delim: Delim, close: DefTok },
    Repeat { body: u32, sep: u32 },
}

#[derive(Clone, Copy, Debug)]
struct Entry {
    at: u32,
    end: u32,
    seq: Seq,
}

#[derive(Clone, Copy)]
struct Memo {
    key: (u8, u32),
    ctx: Ctx,
    /// Output position when this mapping was first needed, for suffix rollback.
    at: usize,
}

fn memo_hash((role, raw): (u8, u32)) -> u64 {
    let key = u64::from(raw) | (u64::from(role) << 32);
    let mixed = key.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    mixed ^ (mixed >> 32)
}

/// The transcriber's lists, kept across the arms of a call.
pub(crate) struct Scratch<'f> {
    stack: Guarded<'f, CapVec<Entry>>,
    nesting: Guarded<'f, CapVec<Nesting>>,
    memo: Guarded<'f, CapVec<Memo>>,
    slots: Guarded<'f, CapVec<u32>>,
    /// The memo's entry the last token took.
    last: usize,
    text: Buf<'f>,
}

impl<'f> Scratch<'f> {
    pub(crate) fn new_in(frame: &'f Frame) -> Self {
        let alloc = Alloc::of(frame);
        Scratch {
            stack: guard(CapVec::new(), alloc),
            nesting: guard(CapVec::new(), alloc),
            memo: guard(CapVec::new(), alloc),
            slots: guard(CapVec::new(), alloc),
            last: 0,
            text: Buf::new_in(alloc),
        }
    }

    fn push_stack(&mut self, entry: Entry) -> Result<(), Bound> {
        with alloc = self.stack.1 {
            push_match(&mut self.stack.0, entry)
        }
    }

    /// The expansion back to `mark`, and the contexts made since forgotten.
    pub(crate) fn truncate(&mut self, out: &mut Out<'_, '_>, mark: StreamMark) {
        if mark.tokens >= out.exp.tokens.len() {
            return;
        }
        out.exp.tokens.truncate(mark);
        out.exp.origins.truncate(mark.tokens);
        // First uses are ordered by output position. As with the stream's context
        // index, no earlier insertion can have probed through a later one.
        while let Some(&entry) = self.memo.0.last() {
            if entry.at < mark.tokens {
                break;
            }
            let row = self.memo.0.len() - 1;
            if row == 0 || self.slots.0.is_empty() {
                self.slots.0.clear();
            } else {
                let slot = row_slot(&self.slots.0, memo_hash(entry.key), |at| at == row);
                if let Some(cell) = self.slots.0.get_mut(slot) {
                    *cell = 0;
                } else {
                    // Rebuild from the retained memo rows on the next probe.
                    self.slots.0.clear();
                }
            }
            self.memo.0.truncate(row);
        }
        self.last = 0;
        // The token now last was joined to one let go of: it is last, so `Alone`.
        if let Some(last) = mark.tokens.checked_sub(1) {
            if matches!(out.exp.tokens.tokens().last(), Some(t) if t.kind.spacing() == Spacing::JointHidden) {
                out.exp.tokens.set_spacing(last, Spacing::Alone);
            }
        }
    }
}

/// Writes a token from `origin`, its context made once per source context.
fn push(
    scratch: &mut Scratch<'_>,
    out: &mut Out<'_, '_>,
    kind: TokenKind,
    text: WholeText<'_>,
    origin: TokenOrigin,
) -> Result<(), ExpandError> {
    join_prev(out, origin);
    let key = copy::source_key(out, origin)?;
    let ctx = memo_ctx(scratch, out, origin, key)?;
    out.push_whole_ctx(kind, text, origin, ctx)
}

/// The context of this expansion for a token of `origin`, whose source key is `key`
/// ([`copy::source_key`]): made once per source context, then found in the memo.
fn memo_ctx(
    scratch: &mut Scratch<'_>,
    out: &mut Out<'_, '_>,
    origin: TokenOrigin,
    key: (u8, u32),
) -> Result<Ctx, ExpandError> {
    let alloc = scratch.memo.1;
    let memo = &mut scratch.memo.0;
    if memo.is_empty() {
        let ctx = out.ctx_for(origin)?;
        with alloc = alloc {
            memo.try_push(Memo { key, ctx, at: out.exp.tokens.len() })
                .map_err(|_| StreamError::TooLarge { table: Table::Contexts })?;
        }
        return Ok(ctx);
    }
    if let Some(entry) = memo.get(scratch.last) {
        if entry.key == key {
            return Ok(entry.ctx);
        }
    }
    let slot = probe_row(
        &mut scratch.slots.0, memo.len(), memo_hash(key),
        |at| memo.get(at).map_or(0, |entry| memo_hash(entry.key)),
        |at| matches!(memo.get(at), Some(entry) if entry.key == key), alloc,
    );
    let invalid = ExpandError::ForeignOrigin { origin };
    let cell = scratch.slots.0.get_mut(slot).ok_or(StreamError::TooLarge { table: Table::Contexts })?;
    if let Some(row) = cell.checked_sub(1) {
        scratch.last = wide(row);
        return Ok(memo.get(scratch.last).ok_or(invalid)?.ctx);
    }
    let ctx = out.ctx_for(origin)?;
    scratch.last = memo.len();
    with alloc = alloc {
        crate::limit::check_table::<Memo>(memo.len(), 1, Table::Contexts)?;
        memo.try_push(Memo { key, ctx, at: out.exp.tokens.len() })
            .map_err(|_| StreamError::TooLarge { table: Table::Contexts })?;
    }
    *cell = index(memo.len());
    Ok(ctx)
}

fn push_def(
    scratch: &mut Scratch<'_>,
    out: &mut Out<'_, '_>,
    engine: &Engine<'_, '_, '_>,
    tok: DefTok,
) -> Result<(), ExpandError> {
    let def = engine.def;
    push(scratch, out, written(def.kind(tok)), def.whole(tok), tok.origin())
}

/// Copies `toks` of the view; with `alone`, a last punctuation is made `Alone`. With `range`
/// (the linear matcher's values: [`Copying::RANGES`]) as one run ([`copy::copy_frags`]), else
/// token by token: the oracle's other side. Both write equal tokens, contexts and origins.
fn push_view(
    scratch: &mut Scratch<'_>,
    out: &mut Out<'_, '_>,
    view: &View<'_, '_>,
    toks: Toks,
    alone: bool,
    range: bool,
) -> Result<(), ExpandError> {
    if range && !toks.is_empty() {
        join_prev(out, view.origin(toks.at));
        return copy::copy_frags(out, view, 1, |_| Some(toks), alone, |out, origin, key| {
            memo_ctx(scratch, out, origin, key)
        });
    }
    for at in toks.at..toks.end {
        push(scratch, out, written_input(view.kind(at)), view.whole(at), view.origin(at))?;
    }
    if alone && !toks.is_empty() {
        set_last_alone(out);
    }
    Ok(())
}

/// `toks` without the one invisible group that is all of it.
fn strip_invisible(view: &View<'_, '_>, toks: Toks) -> Toks {
    if !toks.is_empty()
        && view.kind(toks.at) == TokenKind::Open(Delim::Invisible)
        && view.close_of(toks.at) + 1 == toks.end
    {
        return Toks { at: toks.at + 1, end: toks.end - 1 };
    }
    toks
}

/// Splits leading outer attributes (`#[...]`) off `toks`, returning `(attrs, body)` with
/// `attrs.end == body.at`. Keeping outer attributes outside the synthetic parentheses of a
/// `Fragment::Expr` ensures `#[cfg(...)]` attaches to the parenthesized expression itself (e.g.
/// inside `vec![#[cfg(windows)] "a".to_owned(), ...]`) rather than leaving an empty
/// `PAREN_EXPR` (`Expr::Missing`) when the `cfg` is false.
fn split_leading_outer_attrs(view: &View<'_, '_>, toks: Toks) -> (Toks, Toks) {
    let mut at = toks.at;
    while toks.end - at >= 2
        && view.char(at) == Some('#')
        && view.kind(at + 1) == TokenKind::Open(Delim::Bracket)
    {
        let next = view.after_tree(at + 1);
        if next > toks.end {
            break;
        }
        at = next;
    }
    (Toks { at: toks.at, end: at }, Toks { at, end: toks.end })
}

/// The top-level trees of `toks`, as their first tokens.
fn trees(view: &View<'_, '_>, toks: Toks) -> impl Iterator<Item = u32> {
    let mut at = toks.at;
    core::iter::from_fn(move || {
        (at < toks.end).then(|| {
            let tree = at;
            at = view.after_tree(at);
            tree
        })
    })
}

/// Whether `toks` is one tree that is a group.
fn is_group(view: &View<'_, '_>, toks: Toks) -> bool {
    !toks.is_empty()
        && matches!(view.kind(toks.at), TokenKind::Open(_))
        && view.close_of(toks.at) + 1 == toks.end
}

/// mbe's `is_macro_call`: a path of identifiers and `:` before one `!`, then a group last.
fn is_macro_call(view: &View<'_, '_>, toks: Toks) -> bool {
    let mut bang = false;
    let mut iter = trees(view, toks).peekable();
    while let Some(at) = iter.next() {
        let last = iter.peek().is_none();
        match view.kind(at) {
            TokenKind::Open(_) => return bang && last,
            TokenKind::Punct { char: '!', .. } if !bang => bang = true,
            TokenKind::Punct { char: ':', .. } if !bang => {}
            TokenKind::Ident { .. } if !bang => {}
            TokenKind::Punct { .. } | TokenKind::Ident { .. } | TokenKind::Close(_)
            | TokenKind::Literal { .. } => return false,
        }
    }
    false
}

/// Which token follows a metavariable in its template, which says how an expression or a type
/// is put back.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Follower {
    Angle,
    Postfix,
    Other,
}

fn follower(engine: &Engine<'_, '_, '_>, next: Option<Op>) -> Follower {
    let Some(Op::Puncts { at, len }) = next else { return Follower::Other };
    let def = engine.def;
    match (def.char(at), len) {
        // astlog-ignore: expand-hand-extent (the token after a transcribed fragment, for its spacing)
        ('<', _) => Follower::Angle,
        ('.' | '?', 1) => Follower::Postfix,
        _ => Follower::Other,
    }
}

/// Transcribes `arm`'s template with `bindings` into `out`: `Ok(None)` when it is written,
/// `Ok(Some(error))` for the template's first error (what was written is the caller's to
/// truncate).
pub(crate) fn transcribe<'f, B: Copying>(
    engine: &mut Engine<'_, '_, 'f>,
    arm: &Arm,
    view: &View<'_, 'f>,
    bindings: &B,
    out: &mut Out<'_, '_>,
    scratch: &mut Scratch<'f>,
) -> Result<Result<Option<CallError>, ExpandError>, Bound> {
    scratch.stack.0.clear();
    scratch.nesting.0.clear();
    scratch.push_stack(Entry { at: arm.ops, end: arm.ops_end, seq: Seq::Top })?;
    let program = engine.program;
    loop {
        engine.budget.step()?;
        let top = scratch.stack.0.last_mut().ok_or(Bound::Invalid)?;
        let (at, end) = (top.at, top.end);
        if at < end {
            let op = *program.ops.get(wide(at)).ok_or(Bound::Invalid)?;
            top.at += 1;
            let e = match op {
                Op::Tok(tok) => {
                    let is_dollar_crate = matches!(engine.def.kind(tok), TokenKind::Ident { raw: Raw::No, .. })
                        && engine.def.text(tok) == "$crate";
                    let res = if is_dollar_crate {
                        match out.dollar_crate_ctx(tok.origin()) {
                            Ok(Some(ctx)) => {
                                join_prev(out, tok.origin());
                                out.push_whole_ctx(written(engine.def.kind(tok)), WholeText::of("$crate"), tok.origin(), ctx)
                            }
                            Ok(None) => push_def(scratch, out, engine, tok),
                            Err(error) => Err(error),
                        }
                    } else {
                        push_def(scratch, out, engine, tok)
                    };
                    match res {
                        Ok(()) => None,
                        Err(error) => return Ok(Err(error)),
                    }
                }
                Op::Crate(tok) => {
                    let kind = TokenKind::Ident { raw: Raw::No, spacing: Spacing::Alone };
                    let res = match out.dollar_crate_ctx(tok.origin()) {
                        Ok(Some(ctx)) => {
                            join_prev(out, tok.origin());
                            out.push_whole_ctx(kind, WholeText::of("$crate"), tok.origin(), ctx)
                        }
                        Ok(None) => push(scratch, out, kind, WholeText::of("$crate"), tok.origin()),
                        Err(error) => Err(error),
                    };
                    if let Err(error) = res {
                        return Ok(Err(error));
                    }
                    None
                }
                Op::Puncts { at, len } => {
                    for i in 0..u32::from(len) {
                        if let Err(error) = push_def(scratch, out, engine, DefTok(at.0 + i)) {
                            return Ok(Err(error));
                        }
                    }
                    None
                }
                Op::Group { delim, open, close, end } => {
                    if let Err(error) = push(scratch, out, TokenKind::Open(delim), WholeText::of(""), open.origin()) {
                        return Ok(Err(error));
                    }
                    scratch.stack.0.last_mut().ok_or(Bound::Invalid)?.at = end;
                    let seq = Seq::Group { delim, close };
                    push_entry(scratch, Entry { at: at + 1, end, seq })?;
                    continue;
                }
                Op::Repeat { end, sep, kind } => {
                    // `$($x)*` over the linear matcher's values, every iteration a token run:
                    // one copy ([`tt_run`], [`repeat_run`]); every other repetition runs on the
                    // stack below. Not past the stack's bound: there the stack refuses it.
                    if B::RANGES
                        && sep == NONE
                        && Some(end) == at.checked_add(2)
                        && scratch.stack.0.len() < DEPTH_BOUND
                    {
                        if let Some(&Op::Var { binder, .. }) = program.ops.get(wide(at + 1)) {
                            if let Some((run, len)) = tt_run(bindings, &scratch.nesting.0, binder) {
                                if kind == RepKind::ZeroOrOne && len > 1 {
                                    return Ok(Ok(Some(too_many_optional())));
                                }
                                scratch.stack.0.last_mut().ok_or(Bound::Invalid)?.at = end;
                                if let Err(error) = repeat_run(engine, view, bindings, scratch, out, run, len)? {
                                    return Ok(Err(error));
                                }
                                continue;
                            }
                        }
                    }
                    scratch.stack.0.last_mut().ok_or(Bound::Invalid)?.at = end;
                    let ops = program.ops.get(wide(at + 1)..wide(end)).ok_or(Bound::Invalid)?;
                    engine.budget.charge(u64::from(end - at))?;
                    // Sizing visits every concat element even for a zero-length repeat.
                    for op in ops {
                        if let Op::Concat { len, .. } = op {
                            engine.budget.charge(u64::from(*len))?;
                        }
                    }
                    let len = match repeat_len(bindings, &scratch.nesting.0, ops, &program.concat) {
                        Ok(n) => n,
                        Err(e) => return Ok(Ok(Some(e))),
                    };
                    if len == 0 {
                        if kind == RepKind::OneOrMore {
                            return Ok(Ok(Some(CallError::UnexpectedToken(SITE))));
                        }
                        continue;
                    }
                    if kind == RepKind::ZeroOrOne && len > 1 {
                        return Ok(Ok(Some(too_many_optional())));
                    }
                    if len >= REP_LIMIT {
                        return Ok(Ok(Some(CallError::LimitExceeded)));
                    }
                    with alloc = scratch.nesting.1 {
                        push_match(&mut scratch.nesting.0, Nesting { idx: 0, len })?;
                    }
                    let seq = Seq::Repeat { body: at + 1, sep };
                    push_entry(scratch, Entry { at: at + 1, end, seq })?;
                    continue;
                }
                Op::Var { binder, name, .. } => {
                    let next = if at + 1 < end {
                        Some(*program.ops.get(wide(at + 1)).ok_or(Bound::Invalid)?)
                    } else {
                        None
                    };
                    let follower = follower(engine, next);
                    match var(engine, view, bindings, scratch, out, binder, name, follower) {
                        Ok(e) => e,
                        Err(error) => return Ok(Err(error)),
                    }
                }
                Op::Ignore { binder, name } => {
                    get_fragment(bindings, &scratch.nesting.0, binder, name).err()
                }
                Op::Index { depth } => {
                    let nesting = &scratch.nesting.0;
                    // The definition reader maps oversized depths to u32::MAX.
                    let index = nesting.iter().rev().nth(wide(depth)).map_or(0, |state| state.idx);
                    if let Err(error) = integer(scratch, out, index) {
                        return Ok(Err(error));
                    }
                    None
                }
                Op::Len { depth } => {
                    let Some(state) = scratch.nesting.0.iter().rev().nth(wide(depth)) else {
                        return Ok(Ok(Some(CallError::Binding(SITE, Msg::Static(
                            "metavariable expression `${len}` depth exceeds repetition nesting",
                        )))));
                    };
                    let len = state.len;
                    if let Err(error) = integer(scratch, out, len) {
                        return Ok(Err(error));
                    }
                    None
                }
                Op::Count { binder, name, depth } => {
                    let binding = match binding_at(bindings, &scratch.nesting.0, binder, name) {
                        Ok(binding) => binding,
                        Err(e) => return Ok(Ok(Some(e))),
                    };
                    // Empty captures carry no children from which to infer the remaining
                    // depth. Check the matcher even when no iteration was taken.
                    let levels = program.nests.binder_depth(arm, binder);
                    if depth >= levels.saturating_sub(index(scratch.nesting.0.len())) {
                        return Ok(Ok(Some(CallError::Binding(name.origin(), Msg::Static(
                            "metavariable expression `${count}` depth exceeds repetition nesting",
                        )))));
                    }
                    let alloc = scratch.stack.1;
                    let value = with alloc = alloc {
                        count(bindings, binding, depth, &mut engine.budget)?
                    };
                    if let Err(error) = integer(scratch, out, value) {
                        return Ok(Err(error));
                    }
                    None
                }
                Op::Concat { start, len, func } => {
                    engine.budget.charge(u64::from(len))?;
                    match concat(engine, view, bindings, scratch, out, start, len, func)? {
                        Ok(e) => e,
                        Err(error) => return Ok(Err(error)),
                    }
                }
            };
            if e.is_some() {
                return Ok(Ok(e));
            }
            continue;
        }
        // The sequence on top is done.
        let done = scratch.stack.0.pop().ok_or(Bound::Invalid)?;
        match done.seq {
            Seq::Top => return Ok(Ok(None)),
            Seq::Group { delim, close } => {
                if let Err(error) = push(scratch, out, TokenKind::Close(delim), WholeText::of(""), close.origin()) {
                    return Ok(Err(error));
                }
            }
            Seq::Repeat { body, sep } => {
                let state = scratch.nesting.0.last_mut().ok_or(Bound::Invalid)?;
                state.idx += 1;
                if state.idx < state.len {
                    if sep != NONE {
                        let sep = *program.seps.get(wide(sep)).ok_or(Bound::Invalid)?;
                        if let Err(error) = separator(engine, scratch, out, sep) {
                            return Ok(Err(error));
                        }
                    }
                    scratch.push_stack(Entry { at: body, end: done.end, seq: done.seq })?;
                } else {
                    scratch.nesting.0.pop();
                }
            }
        }
    }
}

fn push_entry(scratch: &mut Scratch<'_>, entry: Entry) -> Result<(), Bound> {
    if scratch.stack.0.len() >= DEPTH_BOUND {
        return Err(Bound::Limit(crate::error::RulesLimit::Depth));
    }
    scratch.push_stack(entry)
}

enum Run<N> {
    Direct(Toks),
    Fragments(N),
}

/// A `$($x)*` (one metavariable, no separator) whose iterations the copy writes as one run:
/// `$x`'s node at the repetition and its `len` iterations, when `$x` is repeated at every
/// repetition around it and at this one, `1 <= len < 65536`, and each iteration's value is a
/// non-empty token run written as it is (`Fragment::Tokens` of `Raw` or `Ast` origin: what `tt`,
/// `ident`, `lifetime`, `meta` bind). Reads only: `None` leaves every other case
/// (no iteration, the iteration limit, a value put in a group or parenthesized, a binder not
/// repeated here, a name no binder declares) to the stack machine, which decides it as before.
fn tt_run<B: Copying>(bindings: &B, nesting: &[Nesting], binder: u32) -> Option<(Run<B::Node>, u32)> {
    if nesting.is_empty() {
        if let Some((toks, len)) = bindings.direct_run(binder) {
            return Some((Run::Direct(toks), len));
        }
    }
    let mut node = bindings.root(binder)?;
    for state in nesting {
        match bindings.kind(node) {
            NodeKind::Nested(len) if state.idx < len => node = bindings.child(node, state.idx),
            NodeKind::Nested(_) | NodeKind::Empty | NodeKind::Fragment(_) | NodeKind::Missing(_) => return None,
        }
    }
    let NodeKind::Nested(len) = bindings.kind(node) else { return None };
    if len == 0 || len >= REP_LIMIT {
        return None;
    }
    for idx in 0..len {
        match bindings.kind(bindings.child(node, idx)) {
            NodeKind::Fragment(Fragment::Tokens { toks, origin: Origin::Raw | Origin::Ast })
                if !toks.is_empty() => {}
            NodeKind::Nested(_) | NodeKind::Empty | NodeKind::Fragment(_) | NodeKind::Missing(_) => return None,
        }
    }
    Some((Run::Fragments(node), len))
}

/// [`tt_run`]'s repetition written as the stack machine writes it: its steps charged (per
/// iteration one for `$x` and one for the iteration's end, plus two for sizing the body),
/// then every iteration's fragment copied in one run, each made `Alone` at its end.
fn repeat_run<B: Values>(
    engine: &mut Engine<'_, '_, '_>,
    view: &View<'_, '_>,
    bindings: &B,
    scratch: &mut Scratch<'_>,
    out: &mut Out<'_, '_>,
    run: Run<B::Node>,
    len: u32,
) -> Result<Result<(), ExpandError>, Bound> {
    engine.budget.charge(2 * (u64::from(len) + 1))?;
    let node = match run {
        Run::Fragments(node) => node,
        Run::Direct(toks) => {
            // The matcher proved internal boundaries need no spacing corrections.
            return Ok(push_view(scratch, out, view, toks, true, true));
        }
    };
    let frag = |idx: u32| match bindings.kind(bindings.child(node, idx)) {
        NodeKind::Fragment(Fragment::Tokens { toks, .. }) => Some(toks),
        NodeKind::Empty | NodeKind::Nested(_) | NodeKind::Missing(_)
        | NodeKind::Fragment(Fragment::Empty | Fragment::Expr(_) | Fragment::Path(_) | Fragment::Ty(_)) => None,
    };
    join_prev(out, view.origin(frag(0).ok_or(Bound::Invalid)?.at));
    Ok(copy::copy_frags(out, view, len, frag, true, |out, origin, key| {
        memo_ctx(scratch, out, origin, key)
    }))
}

fn separator(
    engine: &Engine<'_, '_, '_>,
    scratch: &mut Scratch<'_>,
    out: &mut Out<'_, '_>,
    sep: Sep,
) -> Result<(), ExpandError> {
    match sep {
        Sep::Ident(tok) | Sep::Literal(tok) => push_def(scratch, out, engine, tok),
        Sep::Puncts { at, len } => {
            for i in 0..u32::from(len) {
                push_def(scratch, out, engine, DefTok(at.0 + i))?;
            }
            Ok(())
        }
        Sep::Lifetime { quote, name } => {
            push_def(scratch, out, engine, quote)?;
            push_def(scratch, out, engine, name)
        }
    }
}

/// An integer literal made at the call site.
fn integer(scratch: &mut Scratch<'_>, out: &mut Out<'_, '_>, value: u32) -> Result<(), ExpandError> {
    let invalid = StreamError::TooLarge { table: Table::Text };
    let mut digits = [0u8; 10];
    let mut at = digits.len();
    let mut rest = value;
    loop {
        at = at.checked_sub(1).ok_or(invalid)?;
        *digits.get_mut(at).ok_or(invalid)? = *b"0123456789".get(wide(rest % 10)).ok_or(invalid)?;
        rest /= 10;
        if rest == 0 {
            break;
        }
    }
    let kind = TokenKind::Literal { kind: LitKind::Integer, suffix_len: 0, spacing: Spacing::Alone };
    let digits = core::str::from_utf8(digits.get(at..).ok_or(invalid)?).ok().ok_or(invalid)?;
    push(scratch, out, kind, WholeText::of(digits), SITE)
}

/// `${count(..)}` of a binding at `depth`.
fn count<B: Values>(
    bindings: &B,
    binding: B::Node,
    max: u32,
    budget: &mut super::Budget,
) -> Result<u32, Bound> using alloc: Alloc<'_> {
    let mut storage = guard(CapVec::<(B::Node, u32, u32, u32)>::new(), alloc);
    let stack = &mut storage.0;
    let mut total = 0u32;
    match bindings.kind(binding) {
        NodeKind::Nested(len) => match max == 0 {
            true => return Ok(len),
            false => push_match(stack, (binding, 0, 0, len))?,
        },
        NodeKind::Empty => return Ok(0),
        NodeKind::Fragment(_) | NodeKind::Missing(_) => return Ok(1),
    }
    while let Some((node, d, idx, len)) = stack.last_mut() {
        if *idx >= *len {
            stack.pop();
            continue;
        }
        budget.step()?;
        let cur = *idx;
        *idx = cur + 1;
        let child = bindings.child(*node, cur);
        let next_d = *d + 1;
        match bindings.kind(child) {
            NodeKind::Nested(n) => match next_d == max {
                true => total = total.checked_add(n).ok_or(Bound::Limit(crate::error::RulesLimit::Steps))?,
                false => push_match(stack, (child, next_d, 0, n))?,
            },
            NodeKind::Empty => {}
            NodeKind::Fragment(_) | NodeKind::Missing(_) => {
                total = total.checked_add(1).ok_or(Bound::Limit(crate::error::RulesLimit::Steps))?;
            }
        }
    }
    Ok(total)
}

fn too_many_optional() -> CallError {
    CallError::Binding(SITE, Msg::Static("optional repetition has more than one match"))
}

/// Descend as far as this binder repeats. Scalar captures broadcast to deeper levels.
fn binding_at<B: Values>(
    bindings: &B,
    nesting: &[Nesting],
    binder: u32,
    name: DefTok,
) -> Result<B::Node, CallError> {
    let at = name.origin();
    let mut node = bindings.root(binder).ok_or(CallError::Binding(at, Msg::Unresolved(name)))?;
    for state in nesting {
        match bindings.kind(node) {
            NodeKind::Fragment(_) | NodeKind::Missing(_) => break,
            NodeKind::Nested(len) if state.idx < len => node = bindings.child(node, state.idx),
            NodeKind::Nested(_) => return Err(CallError::Binding(at, Msg::NestedNotFound(name))),
            NodeKind::Empty => return Err(CallError::Binding(at, Msg::EmptyNotFound(name))),
        }
    }
    Ok(node)
}

/// Every reference in the flat body (including nested groups and repetitions) constrains
/// this dimension before any iteration is written. An empty capture constrains it to zero.
fn repeat_len<B: Values>(
    bindings: &B,
    nesting: &[Nesting],
    ops: &[Op],
    concat: &[ConcatElem],
) -> Result<u32, CallError> {
    let mut length: Option<(DefTok, u32)> = None;
    let mut constrain = |binder: u32, name: DefTok| -> Result<(), CallError> {
        if binder == NONE {
            return Ok(());
        }
        let node = binding_at(bindings, nesting, binder, name)?;
        let len = match bindings.kind(node) {
            NodeKind::Nested(len) => len,
            NodeKind::Empty => 0,
            NodeKind::Fragment(_) | NodeKind::Missing(_) => return Ok(()),
        };
        if let Some((first, n)) = length {
            if n != len {
                let msg = Msg::RepetitionMismatch { first, n, name, len };
                return Err(CallError::Binding(name.origin(), msg));
            }
        } else {
            length = Some((name, len));
        }
        Ok(())
    };
    for &op in ops {
        match op {
            Op::Var { binder, name, .. } | Op::Ignore { binder, name }
            | Op::Count { binder, name, .. } => constrain(binder, name)?,
            Op::Concat { start, len, .. } => {
                let end = start.checked_add(len).ok_or(CallError::LimitExceeded)?;
                let elems = concat.get(wide(start)..wide(end)).ok_or(CallError::LimitExceeded)?;
                for &elem in elems {
                    if let ConcatElem::Var { binder, name } = elem {
                        constrain(binder, name)?;
                    }
                }
            }
            Op::Tok(_) | Op::Crate(_) | Op::Puncts { .. } | Op::Group { .. }
            | Op::Repeat { .. } | Op::Index { .. } | Op::Len { .. } => {}
        }
    }
    length.map(|(_, n)| n).ok_or(CallError::Binding(
        SITE, Msg::Static("no repeating metavariable at this depth"),
    ))
}

/// A metavariable's value at the repetitions' current iterations.
fn get_fragment<B: Values>(
    bindings: &B,
    nesting: &[Nesting],
    binder: u32,
    name: DefTok,
) -> Result<Value, CallError> {
    let node = binding_at(bindings, nesting, binder, name)?;
    match bindings.kind(node) {
        NodeKind::Fragment(fragment) => Ok(Value::Fragment(fragment)),
        NodeKind::Missing(kind) => Ok(Value::Missing(kind)),
        NodeKind::Nested(_) => Err(CallError::Binding(name.origin(), Msg::FoundNested(name))),
        NodeKind::Empty => Err(CallError::Binding(name.origin(), Msg::FoundEmpty(name))),
    }
}

/// `$name`.
#[expect(clippy::too_many_arguments, reason = "the transcriber's state, passed as its parts")]
fn var<B: Copying>(
    engine: &Engine<'_, '_, '_>,
    view: &View<'_, '_>,
    bindings: &B,
    scratch: &mut Scratch<'_>,
    out: &mut Out<'_, '_>,
    binder: u32,
    name: DefTok,
    follower: Follower,
) -> Result<Option<CallError>, ExpandError> {
    let id = name.origin();
    let value = match get_fragment(bindings, &scratch.nesting.0, binder, name) {
        Ok(value) => value,
        Err(CallError::Binding(_, Msg::Unresolved(_))) => {
            // A name no binder declares is written as it is, `$` and the name.
            let dollar = TokenKind::Punct { char: '$', spacing: Spacing::Alone };
            push(scratch, out, dollar, WholeText::of(""), id)?;
            let ident = TokenKind::Ident { raw: Raw::No, spacing: Spacing::Alone };
            push(scratch, out, ident, engine.def.whole(name), id)?;
            return Ok(None);
        }
        Err(error) => return Ok(Some(error)),
    };
    let invisible = |scratch: &mut Scratch<'_>, out: &mut Out<'_, '_>, open: bool| {
        let kind = if open { TokenKind::Open(Delim::Invisible) } else { TokenKind::Close(Delim::Invisible) };
        push(scratch, out, kind, WholeText::of(""), id)
    };
    let paren = |scratch: &mut Scratch<'_>, out: &mut Out<'_, '_>, open: bool| {
        let kind = if open { TokenKind::Open(Delim::Paren) } else { TokenKind::Close(Delim::Paren) };
        push(scratch, out, kind, WholeText::of(""), id)
    };
    match value {
        Value::Missing(kind) => {
            let ident = TokenKind::Ident { raw: Raw::No, spacing: Spacing::Alone };
            match kind {
                Frag::Stmt => push(scratch, out, TokenKind::Punct { char: ';', spacing: Spacing::Alone }, WholeText::of(""), id)?,
                Frag::Block => {
                    push(scratch, out, TokenKind::Open(Delim::Brace), WholeText::of(""), id)?;
                    push(scratch, out, TokenKind::Close(Delim::Brace), WholeText::of(""), id)?;
                }
                Frag::Meta | Frag::Item | Frag::Tt | Frag::Vis => {}
                Frag::Lifetime => {
                    push(scratch, out, TokenKind::Punct { char: '\'', spacing: Spacing::Joint }, WholeText::of(""), id)?;
                    push(scratch, out, ident, WholeText::of("missing"), id)?;
                    set_last_alone(out);
                }
                Frag::Path
                | Frag::Ty
                | Frag::Pat
                | Frag::PatParam
                | Frag::Expr
                | Frag::Expr2021
                | Frag::Ident
                | Frag::Literal => push(scratch, out, ident, WholeText::of("missing"), id)?,
            }
        }
        Value::Fragment(Fragment::Tokens { toks, origin: Origin::Grouped }) => {
            invisible(scratch, out, true)?;
            push_view(scratch, out, view, strip_invisible(view, toks), true, B::RANGES)?;
            invisible(scratch, out, false)?;
        }
        Value::Fragment(Fragment::Tokens { toks, origin: Origin::Raw | Origin::Ast }) => {
            push_view(scratch, out, view, toks, true, B::RANGES)?;
        }
        // `&$t` of `A + B` is `&(A + B)`, `&$p` of `A | B` is `&(A | B)`: one operand, as an
        // expression is below.
        Value::Fragment(Fragment::Tokens { toks, origin: Origin::Parenthesized }) => {
            invisible(scratch, out, true)?;
            paren(scratch, out, true)?;
            push_view(scratch, out, view, strip_invisible(view, toks), true, B::RANGES)?;
            paren(scratch, out, false)?;
            invisible(scratch, out, false)?;
        }
        Value::Fragment(Fragment::Expr(toks)) => {
            let sub = strip_invisible(view, toks);
            let (attrs, body) = split_leading_outer_attrs(view, sub);
            let len = body.end - body.at;
            let negative_literal = len >= 2 && view.char(body.at) == Some('-') && {
                let operand = strip_invisible(view, Toks { at: body.at + 1, end: body.end });
                operand.end - operand.at == 1
                    && matches!(view.kind(operand.at), TokenKind::Literal { .. })
            };
            let is_leaf = len == 1 && !matches!(view.kind(body.at), TokenKind::Open(_));
            let whole = attrs.is_empty() && negative_literal && follower != Follower::Postfix;
            let parenthesized = !body.is_empty()
                && !(is_leaf || is_group(view, body) || is_macro_call(view, body) || whole);
            // Even when a negative literal needs no parentheses, it is one opaque tree.
            invisible(scratch, out, true)?;
            if !attrs.is_empty() {
                push_view(scratch, out, view, attrs, true, B::RANGES)?;
            }
            if parenthesized {
                paren(scratch, out, true)?;
            }
            push_view(scratch, out, view, body, true, B::RANGES)?;
            if parenthesized {
                paren(scratch, out, false)?;
            }
            invisible(scratch, out, false)?;
        }
        Value::Fragment(Fragment::Path(toks)) => {
            invisible(scratch, out, true)?;
            // `Vec<T>` put where a path is needs its turbofish (`Vec::<T>`).
            let mut prev_ident = false;
            for tree in trees(view, toks) {
                let end = view.after_tree(tree);
                // astlog-ignore: expand-hand-extent (a `::` the transcription writes before a `<`)
                if prev_ident && end == tree + 1 && view.char(tree) == Some('<') {
                    push(scratch, out, TokenKind::Punct { char: ':', spacing: Spacing::Joint }, WholeText::of(""), SITE)?;
                    push(scratch, out, TokenKind::Punct { char: ':', spacing: Spacing::Alone }, WholeText::of(""), SITE)?;
                }
                prev_ident = end == tree + 1 && matches!(view.kind(tree), TokenKind::Ident { .. });
                push_view(scratch, out, view, Toks { at: tree, end }, false, B::RANGES)?;
            }
            invisible(scratch, out, false)?;
        }
        Value::Fragment(Fragment::Ty(toks)) if follower == Follower::Angle => {
            paren(scratch, out, true)?;
            push_view(scratch, out, view, toks, true, B::RANGES)?;
            paren(scratch, out, false)?;
        }
        Value::Fragment(Fragment::Ty(toks)) => {
            invisible(scratch, out, true)?;
            push_view(scratch, out, view, toks, true, B::RANGES)?;
            invisible(scratch, out, false)?;
        }
        Value::Fragment(Fragment::Empty) => {}
    }
    Ok(None)
}

/// `${concat(..)}`: one identifier made at the expression.
#[expect(clippy::too_many_arguments, reason = "the transcriber's state, passed as its parts")]
fn concat<'f, B: Values>(
    engine: &mut Engine<'_, '_, 'f>,
    view: &View<'_, '_>,
    bindings: &B,
    scratch: &mut Scratch<'f>,
    out: &mut Out<'_, '_>,
    start: u32,
    len: u32,
    func: DefTok,
) -> Result<Result<Option<CallError>, ExpandError>, Bound> {
    let def = engine.def;
    let mut err = None;
    let mut text = blaze_own::replace_linear(&mut scratch.text, Buf::new_in(Alloc::of(engine.frame)));
    text.clear();
    let end = start.checked_add(len).ok_or(Bound::Invalid)?;
    let elems = engine.program.concat.get(wide(start)..wide(end)).ok_or(Bound::Invalid)?;
    for &elem in elems {
        let piece = match elem {
            ConcatElem::Ident(tok) => def.text(tok),
            ConcatElem::Literal(tok) => unsuffixed(def.kind(tok), def.text(tok))?,
            ConcatElem::Var { binder, name } => {
                let value = match get_fragment(bindings, &scratch.nesting.0, binder, name) {
                    Ok(value) => value,
                    Err(e) => {
                        err = err.or(Some(e));
                        continue;
                    }
                };
                // The value's first tree, if it is its only one.
                let single = match value {
                    Value::Fragment(Fragment::Tokens { toks, .. }) => {
                        let mut it = trees(view, toks);
                        match (it.next(), it.next()) {
                            (Some(at), None) => Some((view.kind(at), view.text(at))),
                            (Some(_), Some(_)) | (None, _) => None,
                        }
                    }
                    Value::Missing(kind) => match kind {
                        Frag::Path
                        | Frag::Ty
                        | Frag::Pat
                        | Frag::PatParam
                        | Frag::Expr
                        | Frag::Expr2021
                        | Frag::Ident
                        | Frag::Literal => Some((TokenKind::Ident { raw: Raw::No, spacing: Spacing::Alone }, "missing")),
                        Frag::Stmt | Frag::Block | Frag::Meta | Frag::Item | Frag::Vis
                        | Frag::Tt | Frag::Lifetime => None,
                    },
                    Value::Fragment(_) => None,
                };
                match single {
                    Some((TokenKind::Ident { .. }, s)) => s,
                    Some((kind @ TokenKind::Literal { .. }, s)) => unsuffixed(kind, s)?,
                    Some((TokenKind::Open(_) | TokenKind::Close(_) | TokenKind::Punct { .. }, _))
                    | None => {
                        let msg = Msg::Static(
                            "metavariables of `${concat(..)}` must be of type `ident`, `literal` or `tt`",
                        );
                        err = err.or(Some(CallError::Binding(name.origin(), msg)));
                        continue;
                    }
                }
            }
        };
        // One reference can append a large captured token on every iteration.
        engine.budget.charge(u64::try_from(piece.len()).unwrap_or(u64::MAX))?;
        text.push_output(piece).map_err(Bound::Stream)?;
    }
    // Composition can cross element boundaries (e.g. two Hangul jamo).
    let mut normalized = Buf::new_in(Alloc::of(engine.frame));
    let mut s = Ident(text.as_str()).nfc(&mut normalized).map_err(Bound::Stream)?;
    if !rustc_lexer::is_ident(s) {
        let msg = Msg::Static("`${concat(..)}` is not generating a valid identifier");
        err = err.or(Some(CallError::Binding(func.origin(), msg)));
        s = "__ra_concat_dummy";
    }
    let raw = match SyntaxKind::from_keyword(s, parser::Edition::LATEST).is_some() {
        true => Raw::Yes,
        false => Raw::No,
    };
    let kind = TokenKind::Ident { raw, spacing: Spacing::Alone };
    let result = push(scratch, out, kind, WholeText::of(s), func.origin());
    scratch.text = text;
    Ok(result.map(|()| err))
}

/// A literal's text without its suffix.
fn unsuffixed(kind: TokenKind, text: &str) -> Result<&str, Bound> {
    match kind {
        TokenKind::Literal { suffix_len, .. } => {
            let end = text.len().checked_sub(wide(suffix_len)).ok_or(Bound::Invalid)?;
            text.get(..end).ok_or(Bound::Invalid)
        }
        TokenKind::Ident { .. } | TokenKind::Punct { .. } | TokenKind::Open(_)
        | TokenKind::Close(_) => Ok(text),
    }
}

/// Before a token from `next` is written: the last token written (if not a delimiter or a
/// `Spacing::Joint` punctuation) is made `JointHidden` where [`copy::joint`] says the call's
/// input had them joint, else `Alone`. Decided at each write, so a token written again after a
/// truncation ([`Scratch::truncate`]) decides it again.
fn join_prev(out: &mut Out<'_, '_>, next: TokenOrigin) {
    let Some(prev) = out.exp.tokens.len().checked_sub(1) else { return };
    let Some(token) = out.exp.tokens.tokens().last() else { return };
    let kind = token.kind;
    if matches!(
        kind,
        TokenKind::Open(_)
            | TokenKind::Close(_)
            | TokenKind::Punct { spacing: Spacing::Joint, .. }
    ) {
        return;
    }
    let Some(&a) = out.exp.origins.get(prev) else { return };
    let spacing = match copy::joint(out, a, next) {
        true => Spacing::JointHidden,
        false => Spacing::Alone,
    };
    if kind.spacing() != spacing {
        out.exp.tokens.set_spacing(prev, spacing);
    }
}
