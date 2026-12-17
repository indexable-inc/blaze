//! The matcher: an arm's locations run over the call's tokens as a set of positions advanced
//! one token at a time, as Rust's macro-by-example parser is specified (rustc's
//! `macro_parser.rs`), on explicit lists in the call's frame. A position's bindings are cons
//! cells shared with the positions it forked from, built into a tree only for the match kept.

use crate::atoms::wide;
use crate::error::{StreamError, Table};
use crate::frame::Frame;
use blaze_own::{Alloc, DropWith, cap::Vec};
use crate::guarded::{Guarded, guard};
use parser::PrefixEntryPoint;

use super::{
    Arm, At, Bound, CallError, DEPTH_BOUND, Engine, Frag, Loc, Msg, NONE, RepKind, SITE, Sep,
    failure::Tracker, push_match,
    linear::{Outcome, ambiguous},
    input::{Joins, Level, View, same_puncts},
};
use crate::tokens::{Delim, Ident, Raw, TokenKind};

/// What a fragment was taken as, which says how the transcriber puts it back.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Origin {
    /// Copied as it is.
    Raw,
    /// A whole syntax node: copied as it is.
    Ast,
    /// Put back in an invisible group (`stmt`, `block`, patterns and single-token literals).
    Grouped,
    /// Put back in an invisible group and parentheses: a list that would join with the tokens
    /// around it ([`super::input::Joins`]: an or-pattern, a type of bounds).
    Parenthesized,
}

/// Tokens `at..end` of the view.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Toks {
    pub(crate) at: u32,
    pub(crate) end: u32,
}

impl Toks {
    pub(crate) fn is_empty(self) -> bool {
        self.at >= self.end
    }
}

/// A metavariable's value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Fragment {
    Empty,
    Tokens { toks: Toks, origin: Origin },
    Expr(Toks),
    Path(Toks),
    Ty(Toks),
}

impl Fragment {
    pub(super) fn is_empty(self) -> bool {
        match self {
            Fragment::Empty => true,
            Fragment::Tokens { toks, .. }
            | Fragment::Expr(toks)
            | Fragment::Path(toks)
            | Fragment::Ty(toks) => toks.is_empty(),
        }
    }
}

/// A node of a match's bindings.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Binding {
    /// A repetition matched no time.
    Empty,
    Fragment(u32),
    /// What a failed match bound: put back as a placeholder of the kind.
    Missing(Frag),
    /// A repetition's iterations: `Bindings::children[start..start + len]`.
    Nested { start: u32, len: u32 },
}

/// The bindings of one match: each binder's root node, or [`NONE`].
#[blaze::linear]
pub(crate) struct Bindings {
    pub(crate) roots: Vec<u32>,
    pub(crate) nodes: Vec<Binding>,
    pub(crate) fragments: Vec<Fragment>,
    pub(crate) children: Vec<u32>,
}

impl<'a> DropWith<Alloc<'a>> for Bindings {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let _children = guard(self.children, alloc);
        let _fragments = guard(self.fragments, alloc);
        let _nodes = guard(self.nodes, alloc);
        let _roots = guard(self.roots, alloc);
    }
}

impl Bindings {
    fn new() -> Self {
        Bindings {
            roots: Vec::new(),
            nodes: Vec::new(),
            fragments: Vec::new(),
            children: Vec::new(),
        }
    }

    fn clear(&mut self) {
        self.roots.clear();
        self.nodes.clear();
        self.fragments.clear();
        self.children.clear();
    }

    fn push_node(&mut self, binding: Binding) -> Result<u32, Bound> using alloc: Alloc<'_> {
        push_match(&mut self.nodes, binding)?;
        Ok(crate::tokens::index(self.nodes.len() - 1))
    }

    fn push_fragment(&mut self, fragment: Fragment) -> Result<u32, Bound> using alloc: Alloc<'_> {
        push_match(&mut self.fragments, fragment)?;
        Ok(crate::tokens::index(self.fragments.len() - 1))
    }

    pub(crate) fn root(&self, binder: u32) -> Option<Binding> {
        match self.roots.get(wide(binder)).copied() {
            None | Some(NONE) => None,
            Some(node) => self.nodes.get(wide(node)).copied(),
        }
    }

    pub(crate) fn child(&self, start: u32, idx: u32) -> Binding {
        // The builder validates every child link before publishing the tree.
        // Asking for an absent iteration denotes an empty binding.
        start.checked_add(idx)
            .and_then(|at| self.children.get(wide(at)))
            .and_then(|&node| self.nodes.get(wide(node)))
            .copied()
            .unwrap_or(Binding::Empty)
    }

    /// How many values a node binds.
    fn bound(&self, binding: Binding) -> Result<usize, Bound> using alloc: Alloc<'_> {
        let Binding::Nested { start, len } = binding else { return Ok(1) };
        let mut storage = guard(Vec::<(u32, u32, u32)>::new(), alloc);
        let stack = &mut storage.0;
        push_match(stack, (start, 0, len))?;
        let mut total = 0usize;
        while let Some((s, idx, n)) = stack.last_mut() {
            if *idx >= *n {
                stack.pop();
                continue;
            }
            let cur = *idx;
            *idx = cur + 1;
            match self.child(*s, cur) {
                Binding::Nested { start, len } => push_match(stack, (start, 0, len))?,
                Binding::Empty | Binding::Fragment(_) | Binding::Missing(_) => total += 1,
            }
        }
        Ok(total)
    }
}

impl super::linear::Values for Bindings {
    type Node = Binding;

    fn root(&self, binder: u32) -> Option<Binding> {
        Bindings::root(self, binder)
    }

    fn kind(&self, node: Binding) -> super::linear::NodeKind {
        use super::linear::NodeKind;
        match node {
            Binding::Empty => NodeKind::Empty,
            Binding::Fragment(fragment) => match self.fragments.get(wide(fragment)) {
                Some(&value) => NodeKind::Fragment(value),
                None => NodeKind::Empty,
            },
            Binding::Missing(kind) => NodeKind::Missing(kind),
            Binding::Nested { len, .. } => NodeKind::Nested(len),
        }
    }

    fn child(&self, node: Binding, idx: u32) -> Binding {
        match node {
            Binding::Nested { start, len } if idx < len => Bindings::child(self, start, idx),
            Binding::Nested { .. } | Binding::Empty | Binding::Fragment(_) | Binding::Missing(_) => Binding::Empty,
        }
    }
}

/// A match's first error, as what makes it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum MatchError {
    Built(CallError),
    /// A fragment's error, `what` the fragment expected.
    Expected { at: At, what: &'static str },
    /// A fragment whose parse took tokens and then failed.
    Fragment(CallError),
}

impl MatchError {
    /// A later syntax error cannot resolve a choice at the first token. Recovery
    /// can consume a bad first token too, so use the first error's position.
    pub(super) fn started(self, kind: Frag, view: &View<'_, '_>, src: Level) -> bool {
        if src.is_empty() {
            return false;
        }
        if kind == Frag::Literal && view.char(src.at) == Some('-') {
            return true;
        }
        matches!(self, Self::Fragment(CallError::Binding(at, Msg::Parser { .. })) if at != view.origin(src.at))
    }

    pub(crate) fn build(self) -> CallError {
        match self {
            MatchError::Built(error) | MatchError::Fragment(error) => error,
            MatchError::Expected { at, what } => CallError::Binding(at, Msg::Static(what)),
        }
    }
}

/// One match of an arm.
pub(crate) struct Match<'f> {
    pub(crate) bindings: Guarded<'f, Bindings>,
    /// The first error.
    pub(crate) err: Option<MatchError>,
    /// How many tokens were left to match.
    pub(crate) unmatched: usize,
    /// How many values were bound.
    pub(crate) bound: usize,
}

impl<'f> Match<'f> {
    pub(crate) fn new_in(frame: &'f Frame) -> Self {
        Match { bindings: guard(Bindings::new(), Alloc::of(frame)), err: None, unmatched: 0, bound: 0 }
    }

    fn clear(&mut self) {
        self.bindings.0.clear();
        self.err = None;
        self.unmatched = 0;
        self.bound = 0;
    }

    fn add_err(&mut self, err: MatchError) {
        if self.err.is_none() {
            self.err = Some(err);
        }
    }
}

/// A position in an arm's matcher.
#[derive(Clone, Copy, Debug)]
struct Pos {
    dot: u32,
    /// The position of the repetition this one is inside: `Buffers::ups[_]`.
    up: u32,
    /// Its bindings so far: `Buffers::entries[_]`.
    cur: u32,
    /// The finished iterations of its repetition: `Buffers::iterations[_]`.
    iterations: u32,
    /// Where the input goes on once the token this position waits on is taken.
    meta: u32,
    sep_matched: bool,
    is_error: bool,
}

impl Pos {
    fn start(dot: u32) -> Pos {
        Pos {
            dot,
            up: NONE,
            cur: NONE,
            iterations: NONE,
            meta: NONE,
            sep_matched: false,
            is_error: false,
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum EntryKind {
    Empty,
    Optional,
    Fragment(u32),
    Missing(Frag),
    Nested { iterations: u32, last: u32 },
}

/// A binding a position made, over the ones it made before.
#[derive(Clone, Copy, Debug)]
struct Entry {
    prev: u32,
    binder: u32,
    kind: EntryKind,
}

#[derive(Clone, Copy, Debug)]
struct Iteration {
    prev: u32,
    head: u32,
}

/// The input after a token or fragment, and the fragment.
#[derive(Clone, Copy, Debug)]
struct Meta {
    at: u32,
    fragment: u32,
}

#[derive(Clone, Copy, Debug)]
struct List {
    head: u32,
    tail: u32,
    len: u32,
}

#[derive(Clone, Copy, Debug)]
struct Link {
    node: u32,
    next: u32,
}

/// Pending binding work. A repetition schedules its iterations newest first,
/// then the stack runs each child level before appending it to its parent.
#[derive(Clone, Copy)]
enum Build {
    Level(u32),
    Entry(u32),
    Iteration(u32),
    Append(usize),
}

/// The matcher's lists, kept across the arms of a call.
#[blaze::linear]
pub(crate) struct Buffers {
    cur_items: Vec<Pos>,
    next_items: Vec<Pos>,
    bb_items: Vec<Pos>,
    eof_items: Vec<Pos>,
    error_items: Vec<Pos>,
    ups: Vec<Pos>,
    entries: Vec<Entry>,
    iterations: Vec<Iteration>,
    fragments: Vec<Fragment>,
    metas: Vec<Meta>,
    stack: Vec<Level>,
    order: Vec<Build>,
    slots: Vec<u32>,
    touched: Vec<Vec<u32>>,
    lists: Vec<List>,
    links: Vec<Link>,
}

impl<'a> DropWith<Alloc<'a>> for Buffers {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let _links = guard(self.links, alloc);
        let _lists = guard(self.lists, alloc);
        let _touched = super::Elements(self.touched, alloc);
        let _slots = guard(self.slots, alloc);
        let _order = guard(self.order, alloc);
        let _stack = guard(self.stack, alloc);
        let _metas = guard(self.metas, alloc);
        let _fragments = guard(self.fragments, alloc);
        let _iterations = guard(self.iterations, alloc);
        let _entries = guard(self.entries, alloc);
        let _ups = guard(self.ups, alloc);
        let _error_items = guard(self.error_items, alloc);
        let _eof_items = guard(self.eof_items, alloc);
        let _bb_items = guard(self.bb_items, alloc);
        let _next_items = guard(self.next_items, alloc);
        let _cur_items = guard(self.cur_items, alloc);
    }
}

impl Buffers {
    pub(crate) fn new_in(frame: &Frame) -> Guarded<'_, Self> {
        guard(Buffers {
            cur_items: Vec::new(),
            next_items: Vec::new(),
            bb_items: Vec::new(),
            eof_items: Vec::new(),
            error_items: Vec::new(),
            ups: Vec::new(),
            entries: Vec::new(),
            iterations: Vec::new(),
            fragments: Vec::new(),
            metas: Vec::new(),
            stack: Vec::new(),
            order: Vec::new(),
            slots: Vec::new(),
            touched: Vec::new(),
            lists: Vec::new(),
            links: Vec::new(),
        }, Alloc::of(frame))
    }

    fn clear(&mut self) {
        self.cur_items.clear();
        self.next_items.clear();
        self.bb_items.clear();
        self.eof_items.clear();
        self.error_items.clear();
        self.ups.clear();
        self.entries.clear();
        self.iterations.clear();
        self.fragments.clear();
        self.metas.clear();
        self.stack.clear();
    }

    fn push(&mut self, head: &mut u32, binder: u32, kind: EntryKind) -> Result<(), Bound> using alloc: Alloc<'_> {
        push_match(&mut self.entries, Entry { prev: *head, binder, kind })?;
        *head = crate::tokens::index(self.entries.len() - 1);
        Ok(())
    }

    fn push_iteration(&mut self, item: &mut Pos) -> Result<(), Bound> using alloc: Alloc<'_> {
        push_match(&mut self.iterations, Iteration { prev: item.iterations, head: item.cur })?;
        item.iterations = crate::tokens::index(self.iterations.len() - 1);
        item.cur = NONE;
        Ok(())
    }

    fn push_fragment(&mut self, fragment: Fragment) -> Result<u32, Bound> using alloc: Alloc<'_> {
        push_match(&mut self.fragments, fragment)?;
        Ok(crate::tokens::index(self.fragments.len() - 1))
    }

    fn push_meta(&mut self, at: u32, fragment: u32) -> Result<u32, Bound> using alloc: Alloc<'_> {
        push_match(&mut self.metas, Meta { at, fragment })?;
        Ok(crate::tokens::index(self.metas.len() - 1))
    }

    /// The bindings of the position whose entries end at `head`.
    fn build(
        &mut self, binders: u32, head: u32, out: &mut Bindings, budget: &mut super::Budget,
    ) -> Result<(), Bound> using alloc: Alloc<'_> {
        let binders = wide(binders);
        out.clear();
        self.build_levels(head, binders, out, budget)?;
        out.roots.try_resize(binders, NONE)
            .map_err(|_| Bound::Stream(StreamError::TooLarge { table: Table::Tokens }))?;
        let touched = self.touched.first_mut().ok_or(Bound::Invalid)?;
        for &binder in touched.iter() {
            let root = out.roots.get_mut(wide(binder)).ok_or(Bound::Invalid)?;
            let slot = self.slots.get_mut(wide(binder)).ok_or(Bound::Invalid)?;
            *root = core::mem::replace(slot, NONE);
        }
        touched.clear();
        let node_count = out.nodes.len();
        for node in out.nodes.iter_mut() {
            if let Binding::Nested { start: list, .. } = *node {
                let List { head, len, .. } = *self.lists.get(wide(list)).ok_or(Bound::Invalid)?;
                let start = crate::tokens::index(out.children.len());
                let mut at = head;
                while at != NONE {
                    let link = self.links.get(wide(at)).copied().ok_or(Bound::Invalid)?;
                    if wide(link.node) >= node_count {
                        return Err(Bound::Invalid);
                    }
                    push_match(&mut out.children, link.node)?;
                    at = link.next;
                }
                *node = Binding::Nested { start, len };
            }
        }
        self.lists.clear();
        self.links.clear();
        Ok(())
    }

    /// Process entries oldest first, replacing any earlier binding of the same name.
    fn build_levels(
        &mut self, head: u32, binders: usize, out: &mut Bindings, budget: &mut super::Budget,
    ) -> Result<(), Bound> using alloc: Alloc<'_> {
        let mut level = 0usize;
        let mut idx = 0usize;
        push_match(&mut self.order, Build::Level(head))?;
        while let Some(work) = self.order.pop() {
            let entry = match work {
                Build::Level(mut at) => {
                    while self.touched.len() <= level {
                        self.touched.try_reserve(1)
                            .map_err(|_| Bound::Stream(StreamError::TooLarge { table: Table::Tokens }))?;
                        self.touched.push(Vec::new());
                    }
                    let slots = (level + 1).checked_mul(binders)
                        .ok_or(Bound::Limit(crate::error::RulesLimit::Steps))?;
                    if self.slots.len() < slots {
                        crate::limit::check_table::<u32>(0, slots, Table::Tokens).map_err(Bound::Stream)?;
                        budget.charge(u64::try_from(slots - self.slots.len()).unwrap_or(u64::MAX))?;
                        self.slots.try_resize(slots, NONE)
                            .map_err(|_| Bound::Stream(StreamError::TooLarge { table: Table::Tokens }))?;
                    }
                    while at != NONE {
                        push_match(&mut self.order, Build::Entry(at))?;
                        at = self.entries.get(wide(at)).copied().ok_or(Bound::Invalid)?.prev;
                    }
                    continue;
                }
                Build::Iteration(head) => {
                    if level >= DEPTH_BOUND {
                        return Err(Bound::Limit(crate::error::RulesLimit::Depth));
                    }
                    level += 1;
                    push_match(&mut self.order, Build::Append(idx))?;
                    push_match(&mut self.order, Build::Level(head))?;
                    continue;
                }
                Build::Append(iteration) => {
                    level -= 1;
                    self.append_iteration(level, iteration, binders, out, budget)?;
                    idx = iteration + 1;
                    continue;
                }
                Build::Entry(at) => self.entries.get(wide(at)).copied().ok_or(Bound::Invalid)?,
            };
            let node = match entry.kind {
                EntryKind::Empty => out.push_node(Binding::Empty)?,
                EntryKind::Optional => {
                    let fragment = out.push_fragment(Fragment::Empty)?;
                    out.push_node(Binding::Fragment(fragment))?
                }
                EntryKind::Fragment(fragment) => {
                    let fragment = out.push_fragment(self.fragments.get(wide(fragment)).copied().ok_or(Bound::Invalid)?)?;
                    out.push_node(Binding::Fragment(fragment))?
                }
                EntryKind::Missing(kind) => out.push_node(Binding::Missing(kind))?,
                EntryKind::Nested { iterations, last } => {
                    idx = 0;
                    push_match(&mut self.order, Build::Iteration(last))?;
                    let mut at = iterations;
                    while at != NONE {
                        let iteration = self.iterations.get(wide(at)).copied().ok_or(Bound::Invalid)?;
                        push_match(&mut self.order, Build::Iteration(iteration.head))?;
                        at = iteration.prev;
                    }
                    continue;
                }
            };
            if wide(entry.binder) >= binders {
                return Err(Bound::Invalid);
            }
            let slot = self.slots.get_mut(level * binders + wide(entry.binder)).ok_or(Bound::Invalid)?;
            if *slot == NONE {
                push_match(self.touched.get_mut(level).ok_or(Bound::Invalid)?, entry.binder)?;
            }
            *slot = node;
        }
        Ok(())
    }

    /// Pad a binder first seen in a later iteration with empty lists for the missed ones.
    fn append_iteration(
        &mut self, level: usize, idx: usize, binders: usize, out: &mut Bindings, budget: &mut super::Budget,
    ) -> Result<(), Bound> using alloc: Alloc<'_> {
        let inner = (level + 1) * binders;
        let count = self.touched.get(level + 1).ok_or(Bound::Invalid)?.len();
        for at in 0..count {
            let binder = *self.touched.get(level + 1).and_then(|row| row.get(at)).ok_or(Bound::Invalid)?;
            budget.step()?;
            let value = core::mem::replace(self.slots.get_mut(inner + wide(binder)).ok_or(Bound::Invalid)?, NONE);
            let slot = level * binders + wide(binder);
            let mut target = *self.slots.get(slot).ok_or(Bound::Invalid)?;
            if target == NONE {
                let list = self.new_list()?;
                target = out.push_node(Binding::Nested { start: list, len: 0 })?;
                *self.slots.get_mut(slot).ok_or(Bound::Invalid)? = target;
                push_match(self.touched.get_mut(level).ok_or(Bound::Invalid)?, binder)?;
            }
            if let Binding::Nested { start: list, .. } = out.nodes.get(wide(target)).copied().ok_or(Bound::Invalid)? {
                while wide(self.lists.get(wide(list)).copied().ok_or(Bound::Invalid)?.len) < idx {
                    budget.step()?;
                    let empty = self.new_list()?;
                    let empty = out.push_node(Binding::Nested { start: empty, len: 0 })?;
                    self.append(list, empty)?;
                }
                self.append(list, value)?;
            }
        }
        self.touched.get_mut(level + 1).ok_or(Bound::Invalid)?.clear();
        Ok(())
    }

    fn new_list(&mut self) -> Result<u32, Bound> using alloc: Alloc<'_> {
        push_match(&mut self.lists, List { head: NONE, tail: NONE, len: 0 })?;
        Ok(crate::tokens::index(self.lists.len() - 1))
    }

    fn append(&mut self, list: u32, node: u32) -> Result<(), Bound> using alloc: Alloc<'_> {
        let link = crate::tokens::index(self.links.len());
        push_match(&mut self.links, Link { node, next: NONE })?;
        let list = self.lists.get_mut(wide(list)).ok_or(Bound::Invalid)?;
        if list.len == 0 {
            list.head = link;
        } else {
            self.links.get_mut(wide(list.tail)).ok_or(Bound::Invalid)?.next = link;
        }
        list.tail = link;
        list.len += 1;
        Ok(())
    }
}

/// Matches `arm` against the call's tokens into `res`.
pub(crate) fn match_<'f>(
    engine: &mut Engine<'_, '_, 'f>,
    arm: &Arm,
    view: &mut View<'_, 'f>,
    a: &mut Buffers,
    res: &mut Match<'f>,
    track: Option<&mut Tracker>,
) -> Result<Outcome, Bound> {
    with alloc = res.bindings.1 {
        let outcome = match_loop(engine, arm, view, a, res, track)?;
        let bindings = &res.bindings.0;
        let mut total = 0;
        for &node in bindings.roots.iter().filter(|&&node| node != NONE) {
            let binding = *bindings.nodes.get(wide(node)).ok_or(Bound::Invalid)?;
            total += bindings.bound(binding)?;
        }
        res.bound = total;
        Ok(outcome)
    }
}

/// The origin of the tree at the start of `level`, or the call site.
pub(super) fn token_at(view: &View<'_, '_>, src: Level) -> At {
    match src.is_empty() {
        true => SITE,
        false => view.origin(src.at),
    }
}

/// An inherited visibility can consume zero tokens, but still competes with
/// another position before a comma, identifier or type. Commit it first,
/// then match its successor against the same token in the next step.
pub(super) fn pending_vis(kind: Frag, view: &View<'_, '_>, src: Level) -> bool {
    if kind != Frag::Vis || src.is_empty() {
        return false;
    }
    match view.kind(src.at) {
        TokenKind::Ident { .. }
        | TokenKind::Open(Delim::Paren | Delim::Bracket | Delim::Invisible)
        | TokenKind::Punct { char: ',' | '!' | '&' | '*' | '<', .. } => true,
        TokenKind::Punct { char: ':', .. } => view.glued(src.at, src.end) == 2,
        TokenKind::Open(Delim::Brace) | TokenKind::Close(_)
        | TokenKind::Punct { .. } | TokenKind::Literal { .. } => false,
    }
}

fn push_position(items: &mut Vec<Pos>, errors: &mut Vec<Pos>, item: Pos) -> Result<(), Bound> using alloc: Alloc<'_> {
    if item.is_error {
        push_match(errors, item)
    } else {
        push_match(items, item)
    }
}

/// Advances every position by the token at `src` without taking it: the matcher's epsilon
/// moves, and each position that waits on the token, a fragment or the end put in its list.
#[expect(clippy::too_many_arguments, reason = "the matcher's state, passed as its parts")]
fn match_loop_inner<'f>(
    engine: &mut Engine<'_, '_, 'f>,
    _arm: &Arm,
    view: &mut View<'_, 'f>,
    src: Level,
    res: &mut Match<'f>,
    a: &mut Buffers,
    mut track: Option<&mut Tracker>,
) -> Result<usize, Bound> using alloc: Alloc<'_> {
    let mut failed_starts = 0;
    let program = engine.program;
    let def = engine.def;
    let is_delim_closed = src.is_empty() && !a.stack.is_empty();
    let token = (!src.is_empty()).then_some(src.at);
    // The punctuation glued at the token, once a step: its length (0 if it is no punctuation).
    let mut glued: Option<u8> = None;
    let mut glued_meta = NONE;

    while let Some(mut item) = a.cur_items.pop() {
        engine.budget.step()?;
        if let Some(track) = track.as_deref_mut() {
            track.before_loc(program, item.dot, item.sep_matched, a.cur_items.is_empty());
        }
        let loc = *program.locs.get(wide(item.dot)).ok_or(Bound::Invalid)?;
        match loc {
            Loc::Eof => push_position(&mut a.eof_items, &mut a.error_items, item)?,
            Loc::RepEnd(rep) => {
                let rep = program.reps.get(wide(rep)).copied().ok_or(Bound::Invalid)?;
                if !item.sep_matched {
                    let mut new_pos = a.ups.get(wide(item.up)).copied().ok_or(Bound::Invalid)?;
                    a.push(
                        &mut new_pos.cur,
                        NONE,
                        EntryKind::Nested { iterations: item.iterations, last: item.cur },
                    )?;
                    new_pos.dot = rep.after;
                    new_pos.is_error = new_pos.is_error || item.is_error;
                    push_match(&mut a.cur_items, new_pos)?;
                }
                if rep.sep != NONE && !item.sep_matched {
                    let sep = program.seps.get(wide(rep.sep)).copied().ok_or(Bound::Invalid)?;
                    if let Some(after) = expect_separator(view, def, src, sep) {
                        item.meta = a.push_meta(after, NONE)?;
                        item.sep_matched = true;
                        push_position(&mut a.next_items, &mut a.error_items, item)?;
                    }
                } else if rep.kind != RepKind::ZeroOrOne {
                    item.dot = rep.body;
                    item.sep_matched = false;
                    a.push_iteration(&mut item)?;
                    push_match(&mut a.cur_items, item)?;
                }
            }
            Loc::RepStart(rep) => {
                let rep = program.reps.get(wide(rep)).copied().ok_or(Bound::Invalid)?;
                if matches!(rep.kind, RepKind::ZeroOrMore | RepKind::ZeroOrOne) {
                    let mut new_item = item;
                    new_item.dot = rep.after;
                    let end = rep.vars.checked_add(rep.vars_len).ok_or(Bound::Invalid)?;
                    let vars = program.rep_vars.get(wide(rep.vars)..wide(end)).ok_or(Bound::Invalid)?;
                    engine.budget.charge(u64::from(rep.vars_len))?;
                    for &binder in vars {
                        a.push(&mut new_item.cur, binder, EntryKind::Empty)?;
                    }
                    push_match(&mut a.cur_items, new_item)?;
                }
                let up = crate::tokens::index(a.ups.len());
                push_match(&mut a.ups, item)?;
                push_match(&mut a.cur_items, Pos { up, ..Pos::start(rep.body) })?;
            }
            Loc::Subtree(delim) => {
                if token.map_or(false, |at| view.kind(at) == TokenKind::Open(delim)) {
                    item.dot += 1;
                    push_match(&mut a.cur_items, item)?;
                }
            }
            Loc::Var { binder, kind, .. } => {
                if let Some(kind) = kind {
                    let mut fork = src;
                    let (value, err) = match_meta_var(engine, view, kind, &mut fork)?;
                    match err {
                        None => {
                            if !value.is_empty() {
                                let fragment = a.push_fragment(value)?;
                                item.meta = a.push_meta(fork.at, fragment)?;
                                push_position(&mut a.bb_items, &mut a.error_items, item)?;
                            } else if pending_vis(kind, view, src) {
                                item.meta = a.push_meta(src.at, NONE)?;
                                push_position(&mut a.bb_items, &mut a.error_items, item)?;
                            } else {
                                a.push(&mut item.cur, binder, EntryKind::Optional)?;
                                item.dot += 1;
                                push_match(&mut a.cur_items, item)?;
                            }
                        }
                        Some(err) => {
                            failed_starts += usize::from(err.started(kind, view, src));
                            res.add_err(err);
                            let entry = match value.is_empty() {
                                false => EntryKind::Fragment(a.push_fragment(value)?),
                                true => EntryKind::Missing(kind),
                            };
                            a.push(&mut item.cur, binder, entry)?;
                            item.is_error = true;
                            push_match(&mut a.error_items, item)?;
                        }
                    }
                }
            }
            Loc::Literal(lhs) => {
                match token.map(|at| view.kind(at)) {
                    Some(TokenKind::Literal { .. }) if same_literal(view, src.at, def, lhs) => {
                        item.dot += 1;
                    }
                    Some(TokenKind::Literal { .. } | TokenKind::Ident { .. } | TokenKind::Punct { .. }) => {
                        res.add_err(MatchError::Built(CallError::UnexpectedToken(view.origin(src.at))));
                        item.is_error = true;
                    }
                    Some(TokenKind::Open(_) | TokenKind::Close(_)) | None => {
                        let at = token_at(view, src);
                        res.add_err(MatchError::Built(CallError::Binding(at, Msg::ExpectedLiteral(lhs))));
                        item.is_error = true;
                    }
                }
                push_position(&mut a.next_items, &mut a.error_items, item)?;
            }
            Loc::Ident(lhs) | Loc::Crate(lhs) => {
                let is_crate = matches!(loc, Loc::Crate(_));
                let (want_text, want_raw) = match is_crate {
                    true => ("$crate", Raw::No),
                    false => match def.kind(lhs) {
                        TokenKind::Ident { raw, .. } => (def.text(lhs), raw),
                        TokenKind::Punct { .. } | TokenKind::Literal { .. }
                        | TokenKind::Open(_) | TokenKind::Close(_) => return Err(Bound::Invalid),
                    },
                };
                match token.map(|at| view.kind(at)) {
                    Some(TokenKind::Ident { raw, .. })
                        if raw == want_raw && Ident(view.text(src.at)) == Ident(want_text) =>
                    {
                        item.dot += 1;
                    }
                    Some(TokenKind::Literal { .. } | TokenKind::Ident { .. } | TokenKind::Punct { .. }) => {
                        res.add_err(MatchError::Built(CallError::UnexpectedToken(view.origin(src.at))));
                        item.is_error = true;
                    }
                    Some(TokenKind::Open(_) | TokenKind::Close(_)) | None => {
                        let at = token_at(view, src);
                        let msg = match is_crate {
                            true => Msg::ExpectedCrate,
                            false => Msg::ExpectedIdent(lhs),
                        };
                        res.add_err(MatchError::Built(CallError::Binding(at, msg)));
                        item.is_error = true;
                    }
                }
                push_position(&mut a.next_items, &mut a.error_items, item)?;
            }
            Loc::Punct { at: lhs, len: lhs_len } => {
                let len = *glued.get_or_insert_with(|| match token {
                    Some(at) => view.glued(at, src.end),
                    None => 0,
                });
                if len > 0 {
                    let at = src.at;
                    if same_puncts(view, at, len, def, lhs, lhs_len) {
                        if glued_meta == NONE {
                            glued_meta = a.push_meta(at + u32::from(len), NONE)?;
                        }
                        item.meta = glued_meta;
                        item.dot += 1;
                        push_match(&mut a.next_items, item)?;
                        continue;
                    }
                    let error = match view.char(at) == Some('\'') {
                        true => {
                            let second = if len > 1 { at + 1 } else { at };
                            CallError::UnexpectedToken(view.origin(second))
                        }
                        false => CallError::Binding(
                            view.origin(at),
                            Msg::ExpectedPunct { at: lhs, len: lhs_len },
                        ),
                    };
                    res.add_err(MatchError::Built(error));
                } else {
                    res.add_err(MatchError::Built(CallError::UnexpectedToken(token_at(view, src))));
                }
                item.is_error = true;
                push_match(&mut a.error_items, item)?;
            }
            Loc::Open(_) => {
                if token.map_or(false, |at| matches!(view.kind(at), TokenKind::Open(_))) {
                    item.dot += 1;
                    push_position(&mut a.next_items, &mut a.error_items, item)?;
                }
            }
            Loc::Close(_) => {
                if is_delim_closed {
                    item.dot += 1;
                    push_position(&mut a.next_items, &mut a.error_items, item)?;
                }
            }
        }
    }
    Ok(failed_starts)
}

/// The matcher's loop: one token of the input a step, until every position has ended or
/// failed.
fn match_loop<'f>(
    engine: &mut Engine<'_, '_, 'f>,
    arm: &Arm,
    view: &mut View<'_, 'f>,
    a: &mut Buffers,
    res: &mut Match<'f>,
    mut track: Option<&mut Tracker>,
) -> Result<Outcome, Bound> using alloc: Alloc<'_> {
    let mut src = view.top();
    a.clear();
    res.clear();
    let mut error_recover_item = None;
    if let Some(track) = track.as_deref_mut() {
        track.start();
    }
    push_match(&mut a.cur_items, Pos::start(arm.locs))?;
    loop {
        a.bb_items.clear();
        a.eof_items.clear();
        a.error_items.clear();
        let failed_starts = match_loop_inner(engine, arm, view, src, res, a, track.as_deref_mut())?;
        if let Some(item) = a.error_items.pop() {
            error_recover_item = Some(item.cur);
        } else if let Some(state) = a.eof_items.first() {
            error_recover_item = Some(state.cur);
        }
        if src.is_empty() && a.stack.is_empty() {
            if let &[state] = a.eof_items.as_slice() {
                res.clear();
                a.build(arm.binders, state.cur, &mut res.bindings.0, &mut engine.budget)?;
                return Ok(Outcome::Matched);
            }
            if !a.eof_items.is_empty() {
                return Ok(Outcome::Ambiguous(SITE));
            }
            if let Some(item) = error_recover_item {
                a.build(arm.binders, item, &mut res.bindings.0, &mut engine.budget)?;
            }
            res.add_err(MatchError::Built(CallError::UnexpectedToken(SITE)));
            if let Some(track) = track {
                track.fail(view, None);
            }
            return Ok(Outcome::Failed);
        }
        if ambiguous(a.bb_items.len() + failed_starts, a.next_items.len()) {
            return Ok(Outcome::Ambiguous(token_at(view, src)));
        }
        if a.bb_items.is_empty() && a.next_items.is_empty() {
            res.unmatched += view.remaining(src);
            res.add_err(MatchError::Built(CallError::LeftoverTokens(SITE)));
            if let Some(track) = track {
                track.fail(view, Some(src));
            }
            if let Some(item) = error_recover_item {
                a.build(arm.binders, item, &mut res.bindings.0, &mut engine.budget)?;
            }
            return Ok(Outcome::Failed);
        } else if !a.next_items.is_empty() {
            let meta = a.next_items.first().ok_or(Bound::Invalid)?.meta;
            if meta != NONE {
                src.at = a.metas.get(wide(meta)).copied().ok_or(Bound::Invalid)?.at;
                for item in a.next_items.iter_mut() {
                    item.meta = NONE;
                }
            } else {
                let next = (!src.is_empty()).then_some(src.at);
                match next {
                    Some(at) => match view.kind(at) {
                        TokenKind::Open(_) => {
                            let close = view.close_of(at);
                            push_match(&mut a.stack, Level { at: close + 1, end: src.end })?;
                            if a.stack.len() > DEPTH_BOUND {
                                return Err(Bound::Limit(crate::error::RulesLimit::Depth));
                            }
                            src = view.inside(at);
                        }
                        TokenKind::Literal { .. } | TokenKind::Punct { .. }
                        | TokenKind::Ident { .. } | TokenKind::Close(_) => src.at += 1,
                    },
                    None => {
                        if let Some(level) = a.stack.pop() {
                            src = level;
                        }
                    }
                }
            }
            if let Some(track) = track.as_deref_mut() {
                track.bump(1);
            }
            // match_loop_inner drains the current positions before advancing.
            blaze_own::swap_linear(&mut a.cur_items, &mut a.next_items);
        } else {
            let mut item = a.bb_items.pop().ok_or(Bound::Invalid)?;
            let Loc::Var { binder, .. } = engine.program.locs.get(wide(item.dot)).copied().ok_or(Bound::Invalid)? else {
                return Err(Bound::Invalid);
            };
            let meta = core::mem::replace(&mut item.meta, NONE);
            let Meta { at, fragment } = a.metas.get(wide(meta)).copied().ok_or(Bound::Invalid)?;
            let entry = match fragment != NONE {
                true => EntryKind::Fragment(fragment),
                false => EntryKind::Optional,
            };
            a.push(&mut item.cur, binder, entry)?;
            if let Some(track) = track.as_deref_mut() {
                track.bump(super::failure::tokens(view, src.at, at));
            }
            src.at = at;
            item.dot += 1;
            push_match(&mut a.cur_items, item)?;
        }
    }
}

/// Takes a fragment of `kind` at `src`: its value and the first error.
pub(super) fn match_meta_var<'f>(
    engine: &mut Engine<'_, '_, 'f>,
    view: &mut View<'_, 'f>,
    kind: Frag,
    src: &mut Level,
) -> Result<(Fragment, Option<MatchError>), Bound> {
    let parsed = |engine: &mut Engine<'_, '_, 'f>, view: &mut View<'_, 'f>, src: &mut Level, entry| {
        let start = src.at;
        let (end, error, joins) = view.try_parse_fragment(engine, entry, *src)?;
        src.at = end;
        let toks = Toks { at: start, end };
        let error = error.map(|error| match toks.is_empty() {
            false => MatchError::Fragment(error),
            true => MatchError::Built(error),
        });
        Ok::<_, Bound>((toks, error, joins))
    };
    let (entry, origin) = match kind {
        Frag::Path => {
            let (toks, error, _) = parsed(engine, view, src, PrefixEntryPoint::Path)?;
            return Ok((Fragment::Path(toks), error));
        }
        Frag::Ty => {
            let (toks, error, joins) = parsed(engine, view, src, PrefixEntryPoint::Ty)?;
            return Ok(match joins {
                Joins::Yes => (Fragment::Tokens { toks, origin: Origin::Parenthesized }, error),
                Joins::No => (Fragment::Ty(toks), error),
            });
        }
        Frag::Expr | Frag::Expr2021 => {
            if !src.is_empty() && matches!(view.kind(src.at), TokenKind::Ident { raw: Raw::No, .. }) {
                let text = view.bytes(src.at);
                if text == b"let" || (kind == Frag::Expr2021 && matches!(text, b"_" | b"const")) {
                    let error = CallError::NoMatchingRule(view.origin(src.at));
                    return Ok((Fragment::Empty, Some(MatchError::Built(error))));
                }
            }
            let (toks, error, _) = parsed(engine, view, src, PrefixEntryPoint::Expr)?;
            return Ok((Fragment::Expr(toks), error));
        }
        Frag::Literal => {
            let at = token_at(view, *src);
            let Some(fragment) = expect_literal_fragment(view, src) else {
                return Ok((Fragment::Empty, Some(MatchError::Expected { at, what: "expected literal" })));
            };
            return Ok((fragment, None));
        }
        Frag::Ident | Frag::Tt | Frag::Lifetime => {
            let at = token_at(view, *src);
            let start = src.at;
            let (found, what) = if kind == Frag::Ident {
                (expect_ident(view, src, false).is_some(), "expected ident")
            } else if kind == Frag::Lifetime {
                (expect_lifetime(view, src).is_some(), "expected lifetime")
            } else {
                (expect_tt(view, src), "expected token tree")
            };
            let toks = Toks { at: start, end: src.at };
            return Ok(match found {
                false => (Fragment::Empty, Some(MatchError::Expected { at, what })),
                true => {
                    let fragment = kind == Frag::Tt
                        && view.kind(toks.at) == TokenKind::Open(Delim::Invisible)
                        && view.close_of(toks.at) + 1 == toks.end;
                    let origin = if fragment { Origin::Ast } else { Origin::Raw };
                    (Fragment::Tokens { toks, origin }, None)
                }
            });
        }
        Frag::Pat => (PrefixEntryPoint::PatTop, Origin::Grouped),
        Frag::PatParam => (PrefixEntryPoint::Pat, Origin::Grouped),
        Frag::Stmt => (PrefixEntryPoint::Stmt, Origin::Grouped),
        Frag::Block => (PrefixEntryPoint::Block, Origin::Grouped),
        Frag::Meta => (PrefixEntryPoint::MetaItem, Origin::Ast),
        Frag::Item => (PrefixEntryPoint::Item, Origin::Ast),
        Frag::Vis => (PrefixEntryPoint::Vis, Origin::Ast),
    };
    let (toks, error, joins) = parsed(engine, view, src, entry)?;
    let origin = match joins {
        Joins::Yes => Origin::Parenthesized,
        Joins::No => origin,
    };
    Ok((Fragment::Tokens { toks, origin }, error))
}

/// Takes the next tree of `src`, which must be a leaf.
fn expect_leaf(view: &View<'_, '_>, src: &mut Level) -> Option<u32> {
    if src.is_empty() {
        return None;
    }
    let at = src.at;
    src.at = view.after_tree(at);
    match view.kind(at) {
        TokenKind::Open(_) | TokenKind::Close(_) => None,
        TokenKind::Ident { .. } | TokenKind::Literal { .. } | TokenKind::Punct { .. } => Some(at),
    }
}

/// An identifier (not `_`, unless `underscore`).
pub(crate) fn expect_ident(view: &View<'_, '_>, src: &mut Level, underscore: bool) -> Option<u32> {
    let at = expect_leaf(view, src)?;
    match view.kind(at) {
        TokenKind::Ident { .. } if underscore || view.bytes(at) != b"_" => Some(at),
        TokenKind::Ident { .. } | TokenKind::Literal { .. } | TokenKind::Punct { .. }
        | TokenKind::Open(_) | TokenKind::Close(_) => None,
    }
}

/// A literal leaf, or `true` or `false`.
fn expect_literal(view: &View<'_, '_>, src: &mut Level) -> Option<u32> {
    let at = expect_leaf(view, src)?;
    match view.kind(at) {
        TokenKind::Literal { .. } => Some(at),
        TokenKind::Ident { raw: Raw::No, .. } if matches!(view.bytes(at), b"true" | b"false") => Some(at),
        TokenKind::Ident { .. } | TokenKind::Punct { .. } | TokenKind::Open(_) | TokenKind::Close(_) => None,
    }
}

/// A sign can occur inside a forwarded literal or before one (`-$l`), once in all.
fn expect_literal_fragment(view: &View<'_, '_>, src: &mut Level) -> Option<Fragment> {
    let start = src.at;
    let mut inner = *src;
    let mut negative = eat_char(view, &mut inner, '-');
    if inner.is_empty() {
        return None;
    }
    let end = view.after_tree(inner.at);
    inner.end = end;
    while !inner.is_empty() && view.kind(inner.at) == TokenKind::Open(Delim::Invisible) {
        if view.after_tree(inner.at) != inner.end {
            return None;
        }
        inner = view.inside(inner.at);
        if !negative {
            negative = eat_char(view, &mut inner, '-');
        }
    }
    let leaf = expect_literal(view, &mut inner)?;
    if !inner.is_empty() {
        return None;
    }
    src.at = end;
    if negative {
        return Some(Fragment::Expr(Toks { at: start, end }));
    }
    // Keep the leaf available to `${concat}` even on a second capture.
    let toks = Toks { at: leaf, end: leaf + 1 };
    Some(Fragment::Tokens { toks, origin: Origin::Grouped })
}

/// `'name`: the name's index.
fn expect_lifetime(view: &View<'_, '_>, src: &mut Level) -> Option<u32> {
    if !view.lifetime_at(src.at, src.end) {
        return None;
    }
    src.at += 2;
    Some(src.at - 1)
}

/// One token tree: a lifetime, glued punctuation, or any other tree.
pub(super) fn expect_tt(view: &View<'_, '_>, src: &mut Level) -> bool {
    if src.is_empty() {
        return false;
    }
    match view.char(src.at) {
        Some('\'') if expect_lifetime(view, src).is_some() => true,
        Some(_) => {
            src.at += u32::from(view.glued(src.at, src.end));
            true
        }
        None => {
            src.at = view.after_tree(src.at);
            true
        }
    }
}

/// Takes the next token if it is the punctuation `c`.
fn eat_char(view: &View<'_, '_>, src: &mut Level, c: char) -> bool {
    let found = !src.is_empty() && view.char(src.at) == Some(c);
    if found {
        src.at += 1;
    }
    found
}

/// Literal bytes concatenate the body and suffix, so their boundary is significant.
pub(super) fn same_literal(
    view: &View<'_, '_>,
    at: u32,
    def: super::Def<'_>,
    lhs: super::DefTok,
) -> bool {
    let literal = |token: TokenKind| match token {
        TokenKind::Literal { kind, suffix_len, .. } => {
            Some((kind.without_doc_provenance(), suffix_len))
        }
        TokenKind::Ident { .. } | TokenKind::Punct { .. } | TokenKind::Open(_) | TokenKind::Close(_) => None,
    };
    let Some((want, a)) = literal(def.kind(lhs)) else { return false };
    let Some((got, b)) = literal(view.kind(at)) else { return false };
    want == got && Ident::literal(def.text(lhs), a) == Ident::literal(view.text(at), b)
}

/// Whether `src` starts with the separator: where the input goes on after it.
pub(super) fn expect_separator(view: &View<'_, '_>, def: super::Def<'_>, src: Level, sep: Sep) -> Option<u32> {
    let mut fork = src;
    let ok = match sep {
        Sep::Ident(lhs) => same_name(view, expect_ident(view, &mut fork, true)?, def, lhs),
        Sep::Lifetime { name, .. } => same_name(view, expect_lifetime(view, &mut fork)?, def, name),
        Sep::Literal(lhs) => same_literal(view, expect_leaf(view, &mut fork)?, def, lhs),
        Sep::Puncts { at: lhs, len } => {
            let glued = match fork.is_empty() {
                true => 0,
                false => view.glued(fork.at, fork.end),
            };
            let same = glued > 0 && same_puncts(view, fork.at, glued, def, lhs, len);
            fork.at += u32::from(glued);
            same
        }
    };
    ok.then_some(fork.at)
}

/// The spelling of an identifier excludes its raw prefix. Compare that bit separately.
pub(super) fn same_name(view: &View<'_, '_>, at: u32, def: super::Def<'_>, name: super::DefTok) -> bool {
    match (view.kind(at), def.kind(name)) {
        (TokenKind::Ident { raw, .. }, TokenKind::Ident { raw: want, .. }) => {
            raw == want && Ident(view.text(at)) == Ident(def.text(name))
        }
        (TokenKind::Literal { .. } | TokenKind::Punct { .. } | TokenKind::Open(_) | TokenKind::Close(_), _)
        | (_, TokenKind::Literal { .. } | TokenKind::Punct { .. } | TokenKind::Open(_) | TokenKind::Close(_)) => false,
    }
}

#[cfg(test)]
mod tests {
    use crate::{Ctx, Diagnostic, Edition, Spacing, TokenStream, lex};
    use super::super::oracle_tests::check;

    #[test]
    fn a_later_fragment_error_cannot_resolve_local_ambiguity() {
        let alloc = blaze_own::testing::heap().alloc();
        for (body, source) in [
            ("($($e:expr,)* $i:ident +)=>{}; (x +)=>{}", "x +"),
            ("($($e:expr,)* $($t:tt)*)=>{$($t)*}; (x +)=>{}", "x +"),
            ("($($l:literal,)* -)=>{}; (-)=>{}", "-"),
            ("($($v:vis struct $n:ident;)* $i:ident)=>{}; (x)=>{}", "x"),
        ] {
            let input = crate::ok(lex(source, Edition::E2021, alloc));
            let out = check(body, &input, None);
            let [Diagnostic::Binding { message, .. }] = &out.diagnostics[..] else {
                panic!("expected ambiguity, got {:?}", out.diagnostics)
            };
            assert!(out.note_text(*message).contains("local ambiguity"));
        }
        let input = crate::ok(lex("x +", Edition::E2021, alloc));
        check("($e:expr)=>{}; (x +)=>{}", &input, Some(1));
        check("($($l:literal,)* x +)=>{}; (x +)=>{}", &input, Some(0));
        check("($v:vis $i:ident +)=>{$v $i}", &input, Some(0));
    }

    #[test]
    fn patterns_and_literals_stay_opaque_through_tt_and_recapture() {
        let alloc = blaze_own::testing::heap().alloc();
        for (capture, source, rematch) in [
            ("($p:pat)=>{$p}", "Some(x)", "(Some(x))=>{}; ($p:pat)=>{$p}"),
            ("($p:pat_param)=>{$p}", "x", "(x)=>{}; ($p:pat_param)=>{$p}"),
            ("($l:literal)=>{$l}", "42", "(42)=>{}; ($l:literal)=>{$l}"),
            ("($l:literal)=>{$l}", "-1", "(-1)=>{}; ($l:literal)=>{$l}"),
            ("($l:literal)=>{$l}", "true", "(true)=>{}; ($l:literal)=>{$l}"),
        ] {
            let input = crate::ok(lex(source, Edition::E2021, alloc));
            let mut first = check(capture, &input, Some(0));
            first.tokens.seal(blaze_id::ContentId([1; 32]));
            let via_tt = check("($t:tt)=>{$t}", &first.tokens, Some(0));
            let mut second = check(rematch, &via_tt.tokens, Some(1));
            assert_eq!(second.tokens.len(), input.len() + 2);
            second.tokens.seal(blaze_id::ContentId([2; 32]));
            check(rematch, &second.tokens, Some(1));
        }
    }

    #[test]
    fn raw_names_are_identifiers_even_when_their_spelling_is_a_keyword() {
        let alloc = blaze_own::testing::heap().alloc();
        for (body, input, arm) in [
            ("($e:expr)=>{}; ($i:ident)=>{}", "r#let", 0),
            ("($e:expr)=>{}; ($i:ident)=>{}", "let", 1),
            ("($l:literal)=>{}; ($i:ident)=>{}", "r#true", 1),
            ("($l:literal)=>{}; ($i:ident)=>{}", "r#false", 1),
            ("($l:literal)=>{}; ($i:ident)=>{}", "true", 0),
            ("($l:literal)=>{}; ($i:ident)=>{}", "false", 0),
        ] {
            let input = crate::ok(lex(input, Edition::E2021, alloc));
            check(body, &input, Some(arm));
        }
    }

    #[test]
    fn separators_match_rawness_and_token_kind() {
        let alloc = blaze_own::testing::heap().alloc();
        let ed = Edition::E2021;
        let ctx = Ctx::root(ed);
        for (name, source, arm) in [("sep", "a 'sep b", 0), ("r#sep", "a 'r#sep b", 1)] {
            let mut input = TokenStream::new_in(alloc);
            crate::ok(input.ident("a", ctx));
            crate::ok(input.ident(name, ctx));
            crate::ok(input.ident("b", ctx));
            check("($($i:ident)sep*)=>{}; ($($i:ident)r#sep*)=>{}", &input, Some(arm));

            let mut lifetime = TokenStream::new_in(alloc);
            crate::ok(lifetime.ident("a", ctx));
            crate::ok(lifetime.punct('\'', Spacing::Joint, ctx));
            crate::ok(lifetime.ident(name, ctx));
            crate::ok(lifetime.ident("b", ctx));
            let lexed = crate::ok(lex(source, ed, alloc));
            assert_eq!(lexed, lifetime);
            check("($($i:ident)'sep*)=>{}; ($($i:ident)'r#sep*)=>{}", &lifetime, Some(arm));
        }
        let input = crate::ok(lex("a true b", ed, alloc));
        check("($($i:ident)\"true\"*)=>{}; ($($t:tt)*)=>{}", &input, Some(1));
    }

    #[test]
    fn lifetime_diagnostic_preserves_both_raw_prefixes() {
        let alloc = blaze_own::testing::heap().alloc();
        let input = crate::ok(lex("a 'r#found b", Edition::E2021, alloc));
        let out = check("($($i:ident)'r#wanted*)=>{}", &input, None);
        let [Diagnostic::NoRuleMatched { token: Some(token), expected, .. }] = &out.diagnostics[..]
        else {
            panic!("wrong failure: {:?}", out.diagnostics)
        };
        assert_eq!(out.note_text(*token), "`'r#found`");
        assert_eq!(out.note_text(*expected), "`'r#wanted`");
    }
}
