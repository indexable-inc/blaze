//! Implementation of incremental re-parsing.
//!
//! The smallest element holding the edit that can be parsed again alone is, and its new tree
//! is spliced into the old one ([`FlatTree::try_splice_all`]), the first of:
//!   - the token, when the edit keeps it one token of its kind (an identifier's letter);
//!   - in an outline, an existing lazy `fn` body that can remain lazy;
//!   - the nearest `{ ... }` block or list [`Reparser::for_node`] parses;
//!   - an item at the top level of the file.
//!
//! Each is checked to parse alone as it does in the file: its new text lexes alone as it does
//! between its neighbours, its tokens balance, the tokens the parser may look at from outside
//! it are unchanged, and its parse is one node of its kind taking all of its text. When none
//! is, [`incremental_reparse`] is `None` and the caller parses the whole text.
//!
//! Several edits made at once ([`reparse_all`]) are each parsed again so, and spliced in one
//! copy of the tree ([`FlatTree::try_splice_all`]); edits whose checks read each other's text are
//! parsed again as one.

use core::cell::Cell;

use parser::{Edition, Extensions, LexedStr, OutlineStep, Reparser, Step, VerificationEnabled};
use syntax_tree::{FlatTree, Language, Splice, Text};

use crate::{
    AstNode, SyntaxError,
    SyntaxKind::{self, *},
    SyntaxTreeBuilder, TextRange, TextSize, ast,
    parsing::{build_node, lexer_errors, reparse_node},
    syntax_node::RustLanguage,
};

/// How many tokens into a node the parser may look from outside it: the node's first ones
/// must not change for the node to be parsed again alone.
const LOOKAHEAD: usize = 4;

/// How many tokens after a top-level item its parse is given, to stop where it stops in the
/// file.
const AFTER_ITEM: usize = 16;

/// [`incremental_reparse`] of the edit that makes `tree`'s text `new_source`, whose tree shares
/// `new_source`: `delete` of the old text replaced by what is at `delete.start()` in the new.
pub(crate) fn incremental_reparse_onto(
    tree: &FlatTree,
    delete: TextRange,
    new_source: &Text,
    errors: impl IntoIterator<Item = SyntaxError>,
    edition: Edition,
    extensions: Extensions,
    verification: VerificationEnabled,
    outline: Option<Edition>,
) -> Option<(FlatTree, Vec<SyntaxError>, TextRange)> {
    if outline.map_or(false, |it| it != edition) || TextSize::try_from(new_source.len()).is_err() {
        return None;
    }
    let start = usize::from(delete.start());
    let before = tree.text().get(..start)?;
    let after = tree.text().get(usize::from(delete.end())..)?;
    let end = new_source.len().checked_sub(after.len())?;
    let insert = new_source.get(start..end)?;
    // The caller supplies the whole new file. A stale edit hint must not bind old
    // token offsets (or cached subtree hashes) to unrelated bytes.
    if !new_source.starts_with(before) || !new_source.ends_with(after) {
        return None;
    }
    incremental_reparse(
        tree, delete, insert, new_source, errors, edition, extensions, verification, outline,
    )
}

/// A script fence may acquire a closing line anywhere, even inside what
/// used to be a string or comment. Only the file lexer can decide that.
fn local_lexing(old: &str, new: &str) -> bool {
    let shebang = rustc_lexer::strip_shebang(old);
    if shebang != rustc_lexer::strip_shebang(new) {
        return false;
    }
    for text in [old, new] {
        let rest = match shebang {
            Some(_) => text.split_once('\n').map_or("", |(_, rest)| rest),
            None => text,
        };
        if rest.trim_start_matches(rustc_lexer::is_whitespace).starts_with("---") {
            return false;
        }
    }
    true
}

// Charge in u64 so the budget can cover several passes over two u32-sized files.
fn reparse_bytes(text: &str) -> Option<u64> {
    let Ok(bytes) = u64::try_from(text.len()) else { return None };
    Some(bytes)
}

/// Reparse a validated edit. The caller has already built and checked the new text.
pub(crate) fn incremental_reparse(
    tree: &FlatTree,
    delete: TextRange,
    insert: &str,
    new_source: &Text,
    errors: impl IntoIterator<Item = SyntaxError>,
    edition: Edition,
    extensions: Extensions,
    verification: VerificationEnabled,
    outline: Option<Edition>,
) -> Option<(FlatTree, Vec<SyntaxError>, TextRange)> {
    // A leading #! can look through arbitrarily many comments and newlines
    // for an attribute bracket, beyond the local lexing window.
    if !local_lexing(tree.text(), new_source) {
        return None;
    }
    let Ok(end) = TextSize::of(&**tree.source()) else { return None };
    let edit = Edit::new(
        tree, delete, insert, new_source, 0, edition, extensions, verification, outline.is_some(),
        TextRange::up_to(end),
    );
    let mut remaining = 4 * (reparse_bytes(tree.source())? + reparse_bytes(new_source)?);
    let mut unit = edit.unit(&mut remaining)?;
    let merged = merge_errors(errors, core::slice::from_mut(&mut unit))?;
    let tree = tree.try_splice_all(&[unit.splice(new_source)?], new_source.clone())?;
    Some((tree, merged, unit.range))
}

/// The tree of `tree`'s text with each of `edits` made, which is `new_source` (whose tree
/// shares it), and its errors (`errors`, those of `tree`, merged with those of what was parsed
/// again). The edits are in order and none overlaps another, `delete` of the old text replaced
/// by `insert`. Each is parsed again as [`incremental_reparse`] parses one, and the old tree is
/// copied once with every new piece in it. Edits whose checks read another's text (a token
/// next to it, the item it is in) are one edit from the first's start to the last's end. `None`
/// when one of them can not be parsed again alone: the caller parses the whole text.
pub(crate) fn reparse_all(
    tree: &FlatTree,
    edits: &[(TextRange, &str)],
    new_source: &Text,
    errors: impl IntoIterator<Item = SyntaxError>,
    edition: Edition,
    extensions: Extensions,
    verification: VerificationEnabled,
    outline: Option<Edition>,
) -> Option<(FlatTree, Vec<SyntaxError>)> {
    if edits.is_empty() || outline.map_or(false, |it| it != edition) {
        return None;
    }
    // raw::spliced has already established ordered, disjoint edits on character
    // boundaries. Both texts fit TextSize, hence every group delta fits i64.
    if TextSize::try_from(new_source.len()).is_err()
        || !local_lexing(tree.text(), new_source)
    {
        return None;
    }
    let Ok(end) = TextSize::of(&**tree.source()) else { return None };
    let grown = |&(delete, insert): &(TextRange, &str)| {
        let Ok(added) = TextSize::of(insert) else { return None };
        Some(i64::from(u32::from(added)) - i64::from(u32::from(delete.len())))
    };
    // alloc: one of each an edit, once a call
    let (mut units, mut groups): (Vec<Unit>, Vec<Group>) = (Vec::new(), Vec::new());
    let (mut next, mut shift) = (0, 0);
    // Overlapping lexical windows can grow by just one edit per attempt.
    // Switch to one full parse before repeated scans become quadratic.
    let mut remaining = 4 * (reparse_bytes(tree.source())? + reparse_bytes(new_source)?);
    while let Some(first) = edits.get(next) {
        let mut group = Group { delete: first.0, shift, grown: grown(first)? };
        next += 1;
        let unit = loop {
            // Touching edits necessarily read one another. In particular, many
            // insertions at one offset must not re-lex every prefix in turn.
            while let Some(edit) = edits.get(next).filter(|it| it.0.start() == group.delete.end()) {
                group = group.joined(Group { delete: edit.0, shift: 0, grown: grown(edit)? });
                next += 1;
            }
            let after = groups.last().map_or(TextSize::new(0), |it: &Group| it.delete.end());
            let before = edits.get(next).map_or(end, |it| it.0.start());
            let bounds = TextRange::checked_new(after, before)?;
            let attempt = group.edit(
                tree, new_source, bounds, edition, extensions, verification, outline.is_some(),
            )?;
            let unit = attempt.unit(&mut remaining);
            let reach = attempt.reach.get();
            remaining = remaining.checked_sub(
                u64::from(u32::from(reach.len())) + reparse_bytes(attempt.insert)?,
            )?;
            if units.last().map_or(false, |it: &Unit| it.reach.end() >= reach.start()) {
                units.pop();
                group = groups.pop()?.joined(group);
                continue;
            }
            let previous = next;
            while let Some(edit) = edits.get(next).filter(|it| it.0.start() <= reach.end()) {
                group = group.joined(Group { delete: edit.0, shift: 0, grown: grown(edit)? });
                next += 1;
            }
            if previous != next {
                continue;
            }
            break unit?;
        };
        shift = group.shift + group.grown;
        units.push(unit);
        groups.push(group);
    }
    let merged = merge_errors(errors, &mut units)?;
    // alloc: one an edit, as `units`
    let splices = units.iter().map(|it| it.splice(new_source)).collect::<Option<Vec<_>>>()?;
    let tree = tree.try_splice_all(&splices, new_source.clone())?;
    Some((tree, merged))
}

/// Edits of [`reparse_all`] parsed again as one: the old text `delete` from the first's start
/// to the last's end, how many bytes longer the text before it is in the new, and how many
/// longer it is itself.
#[derive(Clone, Copy)]
struct Group {
    delete: TextRange,
    shift: i64,
    grown: i64,
}

impl Group {
    /// This group and the one just after it, as one.
    fn joined(self, after: Group) -> Group {
        let delete = self.delete.cover(after.delete);
        Group { delete, shift: self.shift, grown: self.grown + after.grown }
    }

    /// The group's edit, `bounds` the old text around it that holds no other edit.
    fn edit<'a>(
        &self,
        tree: &'a FlatTree,
        new_source: &'a Text,
        bounds: TextRange,
        edition: Edition,
        extensions: Extensions,
        verification: VerificationEnabled,
        outline: bool,
    ) -> Option<Edit<'a>> {
        let start = i64::from(u32::from(self.delete.start())) + self.shift;
        let end = i64::from(u32::from(self.delete.end())) + self.shift + self.grown;
        let (Ok(start), Ok(end)) = (usize::try_from(start), usize::try_from(end)) else {
            return None;
        };
        let insert = new_source.get(start..end)?;
        Some(Edit::new(
            tree,
            self.delete,
            insert,
            new_source,
            self.shift,
            edition,
            extensions,
            verification,
            outline,
            bounds,
        ))
    }
}

/// What an edit parses again: element `at` of the old tree, over `range` of the old text and
/// `new_range` of the new, with its new tree (`None` for a token, whose new text is all it
/// needs) and the errors in it from its new start; `reach` is the old text the checks read.
struct Unit {
    at: u32,
    with: Option<FlatTree>,
    errors: Vec<SyntaxError>,
    range: TextRange,
    new_range: TextRange,
    reach: TextRange,
}

impl Unit {
    fn splice<'a>(&'a self, new_source: &'a str) -> Option<(u32, Splice<'a>)> {
        let splice = match &self.with {
            Some(with) => Splice::Subtree(with),
            None => Splice::Token(self.new_range.checked_slice(new_source)?),
        };
        Some((self.at, splice))
    }
}

/// The edit that makes `old` into `new`: the range of `old` between their longest common
/// prefix and suffix (at character boundaries), which the bytes of `new` at the same start and
/// `insert` long replace. Compares 64 bytes at a time (`memcmp`) until the texts differ.
pub(crate) fn edit_between(old: &str, new: &str) -> (TextRange, usize) {
    // Each compare is one `memcmp`, whose call costs about what comparing 64 bytes does: the
    // big blocks run at memory bandwidth, the small ones find the difference within one.
    const BIG: usize = 4096;
    const BLOCK: usize = 64;
    let (a, b) = (old.as_bytes(), new.as_bytes());
    let len = a.len().min(b.len());
    let mut prefix = 0;
    while prefix + BIG <= len && a[prefix..prefix + BIG] == b[prefix..prefix + BIG] {
        prefix += BIG;
    }
    while prefix + BLOCK <= len && a[prefix..prefix + BLOCK] == b[prefix..prefix + BLOCK] {
        prefix += BLOCK;
    }
    while prefix < len && a[prefix] == b[prefix] {
        prefix += 1;
    }
    // A char that ends at `prefix` in one text ends there in the other: their bytes to it are
    // the same, and its first byte says how long it is.
    while !old.is_char_boundary(prefix) {
        prefix -= 1;
    }
    let most = len - prefix;
    let (a_end, b_end) = (a.len(), b.len());
    let mut suffix = 0;
    while suffix + BIG <= most
        && a[a_end - suffix - BIG..a_end - suffix] == b[b_end - suffix - BIG..b_end - suffix]
    {
        suffix += BIG;
    }
    while suffix + BLOCK <= most
        && a[a_end - suffix - BLOCK..a_end - suffix] == b[b_end - suffix - BLOCK..b_end - suffix]
    {
        suffix += BLOCK;
    }
    while suffix < most && a[a_end - suffix - 1] == b[b_end - suffix - 1] {
        suffix += 1;
    }
    while !old.is_char_boundary(a_end - suffix) {
        suffix -= 1;
    }
    let (Ok(start), Ok(end)) = (TextSize::try_from(prefix), TextSize::try_from(a_end - suffix))
    else {
        panic!("edit range exceeds TextSize");
    };
    let delete = TextRange::new(start, end);
    (delete, b_end - suffix - prefix)
}

struct Edit<'a> {
    tree: &'a FlatTree,
    delete: TextRange,
    insert: &'a str,
    new_source: &'a Text,
    /// How many bytes longer the text before `delete` is in `new_source`: the other edits'
    /// made with it.
    shift: i64,
    /// The old text holding no other edit made with it: the new text of an element outside
    /// it is not known from this edit alone.
    bounds: TextRange,
    edition: Edition,
    /// The syntax extensions the tree was parsed under, which each part parsed again is too.
    extensions: Extensions,
    verification: VerificationEnabled,
    outline: bool,
    /// The old text the checks have read so far.
    reach: Cell<TextRange>,
}

impl<'a> Edit<'a> {
    fn new(
        tree: &'a FlatTree,
        delete: TextRange,
        insert: &'a str,
        new_source: &'a Text,
        shift: i64,
        edition: Edition,
        extensions: Extensions,
        verification: VerificationEnabled,
        outline: bool,
        bounds: TextRange,
    ) -> Edit<'a> {
        let reach = Cell::new(delete);
        Edit {
            tree,
            delete,
            insert,
            new_source,
            shift,
            bounds,
            edition,
            extensions,
            verification,
            outline,
            reach,
        }
    }
}

impl Edit<'_> {
    fn kind(&self, at: u32) -> SyntaxKind {
        RustLanguage::kind_from_raw(self.tree.kind(at))
    }

    /// The element parsed again for the edit: the token, else the smallest node.
    fn unit(&self, remaining: &mut u64) -> Option<Unit> {
        let at = covering(self.tree, self.delete)?;
        self.token(at).or_else(|| self.node(at, remaining))
    }

    /// The checks read `range` of the old text too.
    fn reads(&self, range: TextRange) {
        self.reach.set(self.reach.get().cover(range));
    }

    /// Element `at` parsed again: `with` its new tree, `errors` from its new start.
    fn parsed(&self, at: u32, with: Option<FlatTree>, errors: Vec<SyntaxError>) -> Option<Unit> {
        let range = self.tree.range(at);
        self.reads(range);
        let (new_range, reach) = (self.new_range(range)?, self.reach.get());
        Some(Unit { at, with, errors, range, new_range, reach })
    }

    /// Whether `at` is a leaf: a token or a lazy node.
    fn is_leaf(&self, at: u32) -> bool {
        self.tree.is_token(at) || self.tree.is_lazy(at)
    }

    /// Where the old `range`, which holds the edit, is in the new text: `None` when it is not
    /// in [`Edit::bounds`], and the checks read it, the edit it holds too being one with this.
    fn new_range(&self, range: TextRange) -> Option<TextRange> {
        if !self.bounds.contains_range(range) {
            self.reads(range);
            return None;
        }
        if !range.contains_range(self.delete) {
            return None;
        }
        let shifted = i64::from(u32::from(range.start())) + self.shift;
        let Ok(start) = u32::try_from(shifted) else { return None };
        let Ok(inserted) = TextSize::try_from(self.insert.len()) else { return None };
        let start = TextSize::new(start);
        let len = range.len().checked_sub(self.delete.len())?.checked_add(inserted)?;
        let end = start.checked_add(len)?;
        self.new_source.get(usize::from(start)..usize::from(end))?;
        Some(TextRange::new(start, end))
    }

    /// The text of the old `range`, which holds the edit, after it.
    fn new_text(&self, range: TextRange) -> Option<&str> {
        self.new_range(range)?.checked_slice(self.new_source)
    }

    fn token(&self, at: u32) -> Option<Unit> {
        let tree = self.tree;
        if !tree.is_token(at) {
            return None;
        }
        let kind = self.kind(at);
        if !matches!(kind, WHITESPACE | COMMENT | IDENT | STRING | BYTE_STRING | C_STRING) {
            return None;
        }
        let range = tree.range(at);
        let old_text = tree.token_text(at);
        if matches!(kind, WHITESPACE | COMMENT)
            // removing a new line may extend the previous token
            && self.delete.checked_sub(range.start())?.checked_slice(old_text)?.contains('\n')
        {
            return None;
        }
        let new_text = self.new_text(range)?;
        let lexed = LexedStr::new(self.edition, new_text);
        let contextual =
            |text: &str| SyntaxKind::from_contextual_keyword(text, self.edition).is_some();
        if lexed.len() != 1 || lexed.kind(0) != kind
            || (kind == IDENT && (contextual(old_text) || contextual(new_text)))
        {
            return None;
        }
        // Doc comments have distinct token kinds. For ordinary comments, changing
        // the blank lines around them can change which item takes the trivia.
        let prev = (0..at).rev().find(|&it| self.is_leaf(it));
        let next = (at + 1..tree.len()).find(|&it| self.is_leaf(it));
        [prev, next].into_iter().flatten().for_each(|it| self.reads(tree.range(it)));
        if kind == WHITESPACE
            && parser::has_blank_line(old_text) != parser::has_blank_line(new_text)
            && [prev, next].into_iter().flatten().any(|it| self.kind(it) == COMMENT)
        {
            return None;
        }

        // A single following character cannot decide a prefix such as r#name.
        // Check both joins together, including errors such as an unknown prefix.
        if !self.lexes_alone(at, &lexed) {
            return None;
        }
        let errors = lexer_errors(&lexed, TextSize::new(0)).collect();
        self.parsed(at, None, errors)
    }

    /// The smallest node holding the edit that parses again alone.
    fn node(&self, covering: u32, remaining: &mut u64) -> Option<Unit> {
        let tree = self.tree;
        let start = match tree.is_token(covering) {
            true => tree.parent(covering)?,
            false => covering,
        };
        let ancestors = || core::iter::successors(Some(start), |&it| tree.parent(it));
        // Editing a nested block can make a formerly eager body lazy. Recheck
        // the whole outer body before accepting a replacement in an outline.
        let skip = if self.outline {
            ancestors().enumerate().filter(|&(_, it)| self.is_fn_body(it)).last()
                .map_or(0, |(depth, _)| depth)
        } else {
            0
        };
        // An ancestor holding another edit is parsed again with it, as is every one above it.
        let in_bounds = |&at: &u32| self.new_range(tree.range(at)).is_some();
        ancestors().skip(skip).take_while(in_bounds).find_map(|at| {
            let in_full = !self.outline;
            let kind = self.kind(at);
            let first_child = tree.children_with_tokens(at).next().map(|it| self.kind(it));
            let parent = tree.parent(at).map(|it| self.kind(it));
            let reparser = Reparser::for_node(kind, first_child, parent);
            let body = !in_full && self.is_fn_body(at);
            let item = parent == Some(SOURCE_FILE) && ast::Item::can_cast(kind);
            if !body && reparser.is_none() && !item {
                return None;
            }
            // A broken delimiter may reject every enclosing block. Charge
            // each candidate, including repeated scans of inserted bytes.
            let cost = u64::from(u32::from(tree.range(at).len())) + reparse_bytes(self.insert)?;
            *remaining = (*remaining).checked_sub(cost)?;
            if body {
                // An eager body may be inside Parser::in_full (e.g. a contract).
                // Only its enclosing grammar can decide whether to promote it.
                return if tree.is_lazy(at) { self.body(at) } else { None };
            }
            if let Some(reparser) = reparser {
                return self.block(at, reparser, in_full);
            }
            self.item(at, in_full)
        })
    }

    fn is_fn_body(&self, at: u32) -> bool {
        self.kind(at) == BLOCK_EXPR && self.tree.parent(at).map_or(false, |it| self.kind(it) == FN)
    }

    /// An existing lazy body can remain lazy when its new tokens still permit it.
    fn body(&self, at: u32) -> Option<Unit> {
        let range = self.new_range(self.tree.range(at))?;
        let text = range.checked_slice(self.new_source)?;
        let lexed = LexedStr::new(self.edition, text);
        if !braced(&lexed, self.edition)
            || !self.same_start(at, &lexed)
            || !self.lexes_alone(at, &lexed)
        {
            return None;
        }
        // clone: a count of the new text, which the node's tree shares
        let mut builder = SyntaxTreeBuilder::sourced_range(self.new_source.clone(), range);
        builder.lazy(BLOCK_EXPR, range.len());
        let (with, _no_errors) =
            builder.finish_raw(self.edition, self.extensions, self.verification);
        self.parsed(at, Some(with), lexer_errors(&lexed, TextSize::new(0)).collect())
    }

    fn block(&self, at: u32, reparser: Reparser, in_full: bool) -> Option<Unit> {
        let kind = self.kind(at);
        // `at_pipe_match` can look past LOOKAHEAD for an arm arrow, even in
        // the second brace pair of `if x |> match {} { ... }`. An edit may
        // switch the first pair between a scrutinee block and an arm list.
        if matches!(kind, BLOCK_EXPR | MATCH_ARM_LIST) {
            let previous = |before: u32| {
                (0..before).rev().find(|&it| self.is_leaf(it) && !self.kind(it).is_trivia())
            };
            let mut preceding = previous(at);
            if let Some(close) = preceding.filter(|&it| self.kind(it) == SyntaxKind::R_CURLY) {
                preceding = self.tree.parent(close).and_then(previous);
            }
            if preceding.filter(|&it| self.kind(it) == SyntaxKind::MATCH_KW)
                .and_then(previous)
                .map_or(false, |it| self.kind(it) == SyntaxKind::PIPE_GT)
            {
                return None;
            }
        }
        let range = self.new_range(self.tree.range(at))?;
        let lexed = LexedStr::new(self.edition, range.checked_slice(self.new_source)?);
        // An expression's parse looks into the block or list after it (a `{` after a path is
        // a struct literal's when an identifier and a `:` follow); a list of items, fields or
        // variants is its parent's last part.
        let looked_into = matches!(kind, BLOCK_EXPR | RECORD_EXPR_FIELD_LIST | MATCH_ARM_LIST);
        if !braced(&lexed, self.edition)
            || (looked_into && !self.same_start(at, &lexed))
            || !self.lexes_alone(at, &lexed)
        {
            return None;
        }
        let input = lexed.to_input(self.edition);
        let tokens =
            input.tokens().with_extensions(self.extensions).with_verification(self.verification);
        // clone: a count of the new text, which the node's tree shares
        let source = self.new_source.clone();
        let (with, errors) = reparse_node(
            source,
            range,
            &lexed,
            reparser,
            tokens,
            !in_full,
            self.edition,
            self.extensions,
            kind,
        )?;
        // A block parsed in isolation has lost its enclosing Parser::in_full scope.
        // An old lazy descendant proves this block was in outline mode. Otherwise
        // let the enclosing item decide before introducing the first lazy body.
        if !with.lazy_nodes().is_empty() {
            let nodes = self.tree.lazy_nodes();
            let first = nodes.partition_point(|&node| node < at);
            if nodes.get(first).map_or(true, |&node| node >= self.tree.end(at)) {
                return None;
            }
        }
        self.parsed(at, Some(with), errors)
    }

    /// An item of the source file, parsed as the file's top level parses it: with the tokens
    /// after it, to stop where it stops in the file.
    fn item(&self, at: u32, in_full: bool) -> Option<Unit> {
        let tree = self.tree;
        let kind = self.kind(at);
        let range = tree.range(at);
        let new = self.new_range(range)?;
        let lexed = LexedStr::new(self.edition, new.checked_slice(self.new_source)?);
        // Trivia after an item are its parent's; a parse of the item alone would take them.
        if lexed.is_empty()
            || lexed.kind(lexed.len() - 1).is_trivia()
            || !self.same_leading_trivia(at, &lexed)
            || !self.same_start(at, &lexed)
            || !self.lexes_alone(at, &lexed)
        {
            return None;
        }
        let mut seen = 0;
        let ahead = (tree.end(at)..tree.len())
            .filter(|&it| self.is_leaf(it))
            .find(|&it| {
                let kind = self.kind(it);
                seen += usize::from(!kind.is_trivia());
                seen >= AFTER_ITEM && !kind.is_trivia() && !matches!(kind, INT_NUMBER | SyntaxKind::DOT)
            })
            .map_or(tree.source().len(), |it| usize::from(tree.range(it).end()));
        // A `{ ... }` list's parse takes the tokens up to the `}` closing it: a `{` left open
        // in the item may be closed past the tokens it is given, and a `}` it does not open
        // may close a list of an item before it.
        let (unclosed, stray) = unpaired_curlies(&lexed);
        if stray || (unclosed && ahead < tree.source().len()) {
            return None;
        }
        let Ok(end) = TextSize::try_from(ahead) else { return None };
        self.reads(TextRange::checked_new(range.end(), end)?);
        // `lexes_alone` showed the lexer ends a token where the item ends.
        let ahead = LexedStr::new(self.edition, tree.source().get(usize::from(range.end())..ahead)?);
        let input = lexed.to_input_followed_by(&ahead, self.edition);
        let tokens =
            input.tokens().with_extensions(self.extensions).with_verification(self.verification);
        let output = match in_full {
            true => Reparser::top_level_item().parse(tokens),
            false => Reparser::top_level_item().parse_outline(tokens),
        };
        let (output, first, n_tokens) = output.into_first_node()?;
        let tokens = (0..lexed.len()).filter(|&it| !lexed.kind(it).is_trivia()).count();
        if first != kind || n_tokens != tokens {
            return None;
        }
        // A node entered after the item's last token (an empty `ERROR` at the end of the
        // text) is entered past the trivia after the item in the file, and takes them.
        let enters_after_tokens = output.steps().fold(false, |entered, step| match step {
            OutlineStep::Step(Step::Enter { .. }) => true,
            OutlineStep::Step(Step::Token { .. } | Step::FloatSplit { .. })
            | OutlineStep::Lazy { .. } => false,
            OutlineStep::Step(Step::Exit | Step::Error { .. }) => entered,
        });
        if enters_after_tokens {
            return None;
        }
        // clone: a count of the new text, which the node's tree shares
        let source = self.new_source.clone();
        let (with, errors) = build_node(
            source, new, &lexed, &output, self.edition, self.extensions, self.verification, kind,
        )?;
        self.parsed(at, Some(with), errors)
    }

    /// Leading comments and whitespace decide attachment across the item boundary.
    /// In particular, dropping all leading comments can change the preceding item's trivia.
    fn same_leading_trivia(&self, at: u32, new: &LexedStr<'_>) -> bool {
        let old_text = &self.tree.source()[self.tree.range(at)];
        if !new.kind(0).is_trivia() && !old_text.starts_with('/') {
            return true;
        }
        let old = LexedStr::new(self.edition, old_text);
        leading_trivia(&old).eq(leading_trivia(new))
    }

    /// Whether node `at`'s first [`LOOKAHEAD`] tokens are those of `new`, its new text. When the
    /// edit starts past them and the two tokens after them, the old text is the same up to there
    /// and lexes to the same tokens (the lexer reads at most a character past a token to end
    /// it), so it is not lexed.
    fn same_start(&self, at: u32, new: &LexedStr<'_>) -> bool {
        let range = self.tree.range(at);
        let edit = usize::from(self.delete.start() - range.start());
        let last = (0..new.len()).filter(|&it| !new.kind(it).is_trivia()).nth(LOOKAHEAD - 1);
        if last.map_or(false, |i| i + 2 < new.len() && new.text_range(i + 2).end <= edit) {
            return true;
        }
        let old = LexedStr::new(self.edition, &self.tree.source()[range]);
        first_tokens(&old).eq(first_tokens(new))
    }

    /// Whether `new`, the new text of node `at`, lexes alone as it does between the tokens
    /// around it: the lexing of the text from a token before it to a token after it is that of
    /// the three parts alone. The tokens bounding it are where the lexer's are: not pieces of
    /// a float literal the parser split (`x.0.1`), nor where a lexing starting there reads a
    /// shebang or front matter.
    fn lexes_alone(&self, at: u32, new: &LexedStr<'_>) -> bool {
        let (tree, source) = (self.tree, self.tree.source());
        let range = tree.range(at);
        let bound =
            |it: &u32| !matches!(self.kind(*it), INT_NUMBER | SyntaxKind::DOT | SyntaxKind::POUND | SyntaxKind::MINUS | WHITESPACE);
        // A lazy node bounds at its last token, a `}`, or its first, a `{`: its body is not
        // lexed again.
        let before = (0..at).rev().filter(|&it| self.is_leaf(it)).find(bound).map_or(
            TextSize::new(0),
            |it| match tree.is_lazy(it) {
                true => tree.range(it).end() - TextSize::new(1),
                false => tree.range(it).start(),
            },
        );
        let Ok(end) = TextSize::of(&**source) else { return false };
        let after = (tree.end(at)..tree.len()).filter(|&it| self.is_leaf(it)).find(bound).map_or(
            end,
            |it| match tree.is_lazy(it) {
                true => tree.range(it).start() + TextSize::new(1),
                false => tree.range(it).end(),
            },
        );
        let context = TextRange::new(before, after);
        self.reads(context);
        let Some(joint) = self.new_text(context) else { return false };
        let Some(before) = source.get(usize::from(before)..usize::from(range.start())) else {
            return false;
        };
        let Some(after) = source.get(usize::from(range.end())..usize::from(after)) else {
            return false;
        };
        let joint = LexedStr::new(self.edition, joint);
        let before = LexedStr::new(self.edition, before);
        let after = LexedStr::new(self.edition, after);
        let parts = [&before, new, &after];
        if !parts.into_iter().flat_map(token_signatures).eq(token_signatures(&joint)) {
            return false;
        }
        // A token can have several diagnostics. Compare the complete streams
        // at joint token indices, including errors on the adjacent tokens.
        let mut errors = joint.errors();
        let mut base = 0;
        for part in parts {
            for (index, message) in part.errors() {
                if errors.next() != Some((base + index, message)) {
                    return false;
                }
            }
            base += part.len();
        }
        errors.next().is_none()
    }
}

fn token_signatures<'a>(
    lexed: &'a LexedStr<'_>,
) -> impl Iterator<Item = (SyntaxKind, usize)> + 'a {
    (0..lexed.len()).map(move |it| (lexed.kind(it), lexed.text_len(it)))
}

/// The first [`LOOKAHEAD`] tokens of `lexed` that are not trivia.
fn first_tokens<'a>(
    lexed: &'a LexedStr<'_>,
) -> impl Iterator<Item = (SyntaxKind, &'a str, bool)> + 'a {
    (0..lexed.len())
        .filter(move |&it| !lexed.kind(it).is_trivia())
        .take(LOOKAHEAD)
        // The same punctuation with a gap can be two operators instead of one.
        .map(move |it| {
            let adjacent = it + 1 < lexed.len() && !lexed.kind(it + 1).is_trivia();
            (lexed.kind(it), lexed.text(it), adjacent)
        })
}

/// Comment style and whitespace both determine attachment to the following item.
fn leading_trivia<'a>(
    lexed: &'a LexedStr<'_>,
) -> impl Iterator<Item = (SyntaxKind, &'a str)> + 'a {
    (0..lexed.len())
        .take_while(move |&it| lexed.kind(it).is_trivia())
        .map(move |it| (lexed.kind(it), lexed.text(it)))
}

/// Whether `lexed` is a `{ ... }` that parses to its last `}`: its braces balance and it holds
/// none of the tokens that make a block's parse take a brace as a plain token
/// ([`parser::lazy_block_len`]).
pub(crate) fn braced(lexed: &LexedStr<'_>, edition: Edition) -> bool {
    if lexed.is_empty() || lexed.kind(0) != SyntaxKind::L_CURLY || lexed.kind(lexed.len() - 1) != SyntaxKind::R_CURLY {
        return false;
    }
    let input = lexed.to_input(edition);
    let Ok(len) = u32::try_from(input.len()) else { return false };
    parser::lazy_block_len(&input, 0) == Some(len)
}

/// Whether a `{` of `lexed` has no `}` of `lexed` closing it, and whether a `}` of it closes
/// no `{` of it, each `}` closing the nearest `{` before it not yet closed.
fn unpaired_curlies(lexed: &LexedStr<'_>) -> (bool, bool) {
    let (mut open, mut stray) = (0usize, false);
    for at in 0..lexed.len() {
        let kind = lexed.kind(at);
        if kind == SyntaxKind::L_CURLY {
            open += 1;
        } else if kind == SyntaxKind::R_CURLY {
            if open == 0 {
                stray = true;
            } else {
                open -= 1;
            }
        }
    }
    (open > 0, stray)
}

/// The smallest element of `tree` whose range holds `range`, never in a lazy node's part:
/// for an empty range between two elements, the one before it.
fn covering(tree: &FlatTree, range: TextRange) -> Option<u32> {
    // Starts are monotone in preorder. Locate the leaf containing the first
    // changed byte, rather than walking all preceding siblings for every edit.
    // At an insertion use the byte to the left, except at the start of the file.
    let mut byte = range.start();
    if range.is_empty() && byte > TextSize::new(0) {
        byte -= TextSize::new(1);
    }
    let (mut lo, mut hi) = (0, tree.len());
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if tree.range(mid).start() <= byte {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    let mut at = lo.checked_sub(1)?;
    while !tree.range(at).contains_range(range) {
        at = tree.parent(at)?;
    }
    Some(at)
}

/// The errors of the tree `units` make: `old_errors`, those of the old tree, that are outside
/// every unit, moved by what the units before them grew, then each unit's own, from its new
/// start. `None` when an old error is empty at the start or end of a unit parsed again as a
/// node: it may be the unit's own (an unclosed block's "expected `}`" at the end of the text a
/// unit runs to), which its new errors have again, or its neighbour's, and its place can't tell
/// which. A token's unit makes no empty error (a lexer error spans its token), so one at its
/// edge is the parse around it (`let x = foo + bar` missing its `;` after `bar`), and kept.
fn merge_errors(
    old_errors: impl IntoIterator<Item = SyntaxError>,
    units: &mut [Unit],
) -> Option<Vec<SyntaxError>> {
    let mut res = Vec::new();
    for old_err in old_errors {
        let range = old_err.range();
        let before = units.partition_point(|it| it.range.end() <= range.start());
        let at_edge = |unit: Option<&Unit>| {
            unit.map_or(false, |it| {
                it.with.is_some()
                    && (it.range.start() == range.start() || it.range.end() == range.start())
            })
        };
        if range.is_empty()
            && (at_edge(units.get(before)) || at_edge(before.checked_sub(1).map(|it| &units[it])))
        {
            return None;
        }
        if let Some(unit) = units.get(before).filter(|it| it.range.start() < range.end()) {
            if !unit.range.contains_range(range) {
                return None;
            }
            continue;
        }
        match before.checked_sub(1).map(|it| &units[it]) {
            None => res.push(old_err),
            // The old end is subtracted first: the error starts past it.
            Some(it) => {
                let shifted = range.checked_sub(it.range.end())?.checked_add(it.new_range.end())?;
                res.push(old_err.with_range(shifted));
            }
        }
    }
    for unit in units.iter_mut() {
        let start = unit.new_range.start();
        for error in unit.errors.drain(..) {
            let range = error.range().checked_add(start)?;
            if !unit.new_range.contains_range(range) {
                return None;
            }
            res.push(error.with_range(range));
        }
    }
    Some(res)
}

#[cfg(test)]
mod tests {
    use core::ops::Range;

    use blaze_ids::rng::SplitMix64;
    use parser::Edition;
    use test_utils::{assert_eq_text, extract_range};

    use super::*;
    use crate::{Parse, SourceFile, Tree, tests::rust_files_under};

    fn do_check(before: &str, replace_with: &str, reparsed_len: u32) {
        let (range, before) = extract_range(before);
        let after = {
            let mut after = before.clone();
            after.replace_range(Range::<usize>::from(range), replace_with);
            after
        };

        let fully_reparsed = SourceFile::parse(&after, Edition::CURRENT);
        let incrementally_reparsed: Parse<SourceFile> = {
            let before = SourceFile::parse(&before, Edition::CURRENT);
            let Some((tree, new_errors, range)) = incremental_reparse(
                before.syntax_tree().flat(),
                range,
                replace_with,
                &Text::from(after.as_str()),
                before.errors.as_deref().unwrap_or_default().iter().cloned(),
                Edition::CURRENT,
                Extensions::NONE,
                VerificationEnabled::Disabled,
                None,
            ) else {
                panic!("expected incremental reparse of {range:?} with {replace_with:?}");
            };
            assert_eq!(range.len(), reparsed_len.into(), "reparsed fragment has wrong length");
            Parse::new(Tree::new(std::sync::Arc::new(tree)), new_errors)
        };

        assert_eq_text!(
            &format!("{:#?}", fully_reparsed.tree().syntax()),
            &format!("{:#?}", incrementally_reparsed.tree().syntax()),
        );
        assert_eq!(fully_reparsed.errors(), incrementally_reparsed.errors());

        let outline = SourceFile::parse_outline(Text::from(before), Edition::CURRENT);
        let Ok(edited) = outline.reparse(range, replace_with, Edition::CURRENT) else {
            panic!("outline rejected edit of {range:?} with {replace_with:?}");
        };
        check_same(&edited, &SourceFile::parse_outline(Text::from(after), Edition::CURRENT));
    }

    /// `reparsed` and `parsed` are the same parse: their trees, which of their nodes are lazy,
    /// and their errors (in another order, see `merge_errors`).
    fn check_same(reparsed: &Parse<SourceFile>, parsed: &Parse<SourceFile>) {
        let lazies = |parse: &Parse<SourceFile>| {
            let tree = parse.syntax_tree().flat();
            tree.lazies().map(|it| tree.range(it)).collect::<Vec<_>>()
        };
        assert_eq!(lazies(reparsed), lazies(parsed), "different lazy nodes");
        assert_eq_text!(
            &format!("{:#?}", parsed.tree().syntax()),
            &format!("{:#?}", reparsed.tree().syntax()),
        );
        let errors = |parse: &Parse<SourceFile>| {
            let mut errors: Vec<_> = parse
                .errors_with_bodies()
                .into_iter()
                .map(|it| (it.range().start(), it.range().end(), it.to_string()))
                .collect();
            errors.sort();
            errors
        };
        assert_eq!(errors(reparsed), errors(parsed));
        same_hashes(reparsed, parsed);
    }

    /// The nodes of `parse` large enough that they may keep their subtree hashes: all those
    /// that do, and more.
    fn large(parse: &Parse<SourceFile>) -> impl Iterator<Item = u32> + '_ {
        let tree = parse.syntax_tree().flat();
        (0..tree.len()).filter(move |&it| {
            !tree.is_token(it)
                && (tree.end(it) - it >= 64 || tree.range(it).len() >= TextSize::new(1024))
        })
    }

    /// Asks the large nodes of `parse` for their hashes, so the edits of it carry them.
    fn hash_large(parse: &Parse<SourceFile>) {
        let tree = parse.syntax_tree().flat();
        for at in large(parse) {
            let _ = tree.subtree_hash(at);
        }
    }

    /// The large nodes of `reparsed`, the same tree as `parsed`, have the hashes they have in
    /// `parsed`: those an edit carried, those it made again, and those hashed when asked.
    fn same_hashes(reparsed: &Parse<SourceFile>, parsed: &Parse<SourceFile>) {
        let (of, again) = (reparsed.syntax_tree().flat(), parsed.syntax_tree().flat());
        assert_eq!(of.len(), again.len(), "different trees");
        for at in large(parsed) {
            assert_eq!(of.subtree_hash(at), again.subtree_hash(at), "the hash of element {at}");
        }
    }

    #[test] // FIXME: some test here actually test token reparsing
    fn reparse_block_tests() {
        do_check(
            r"
fn foo() {
    let x = foo + $0bar$0
}
",
            "baz",
            3,
        );
        do_check(
            r"
fn foo() {
    let x = foo$0 + bar$0
}
",
            "baz",
            25,
        );
        do_check(
            r"
struct Foo {
    f: foo$0$0
}
",
            ",\n    g: (),",
            14,
        );
        do_check(
            r"
fn foo {
    let;
    1 + 1;
    $092$0;
}
",
            "62",
            31, // FIXME: reparse only int literal here
        );
        do_check(
            r"
mod foo {
    fn $0$0
}
",
            "bar",
            11,
        );

        do_check(
            r"
trait Foo {
    type $0Foo$0;
}
",
            "Output",
            3,
        );
        do_check(
            r"
impl IntoIterator<Item=i32> for Foo {
    f$0$0
}
",
            "n next(",
            9,
        );
        do_check(r"use a::b::{foo,$0,bar$0};", "baz", 10);
        do_check(
            r"
pub enum A {
    Foo$0$0
}
",
            "\nBar;\n",
            11,
        );
        do_check(
            r"
foo!{a, b$0$0 d}
",
            ", c[3]",
            8,
        );
        do_check(
            r"
fn foo() {
    vec![$0$0]
}
",
            "123",
            14,
        );
        do_check(
            r"
extern {
    fn$0;$0
}
",
            " exit(code: c_int)",
            11,
        );
    }

    #[test]
    fn reparse_token_tests() {
        do_check(
            r"$0$0
fn foo() -> i32 { 1 }
",
            "\n\n\n   \n",
            1,
        );
        do_check(
            r"
fn foo() -> $0$0 {}
",
            "  \n",
            2,
        );
        do_check(
            r"
fn $0foo$0() -> i32 { 1 }
",
            "bar",
            3,
        );
        do_check(
            r"
fn foo$0$0foo() {  }
",
            "bar",
            6,
        );
        do_check(
            r"
fn foo /* $0$0 */ () {}
",
            "some comment",
            6,
        );
        do_check(
            r"
fn baz $0$0 () {}
",
            "    \t\t\n\n",
            2,
        );
        do_check(
            r"
fn baz $0$0 () {}
",
            "    \t\t\n\n",
            2,
        );
        do_check(
            r#"
fn -> &str { "Hello$0$0" }
"#,
            ", world",
            7,
        );
        do_check(
            r#"
fn -> &str { // "Hello$0$0"
"#,
            ", world",
            10,
        );
        do_check(
            r##"
fn -> &str { r#"Hello$0$0"#
"##,
            ", world",
            10,
        );
        do_check(
            r"
#[derive($0Copy$0)]
enum Foo {

}
",
            "Clone",
            4,
        );
    }

    #[test]
    fn reparse_str_token_with_error_unchanged() {
        do_check(r#""$0Unclosed$0 string literal"#, "Still unclosed", 24);
    }

    #[test]
    fn reparse_str_token_with_error_fixed() {
        do_check(r#""unterminated$0$0"#, "\"", 13);
    }

    #[test]
    fn reparse_block_with_error_in_middle_unchanged() {
        do_check(
            r#"fn main() {
                if {}
                32 + 4$0$0
                return
                if {}
            }"#,
            "23",
            105,
        )
    }

    #[test]
    fn reparse_block_with_error_in_middle_fixed() {
        do_check(
            r#"fn main() {
                if {}
                32 + 4$0$0
                return
                if {}
            }"#,
            ";",
            105,
        )
    }

    #[test]
    fn reparse_pipe_match_after_arm_arrow_changes() -> Result<(), crate::EditError> {
        let edition = Edition::CURRENT;
        for (prefix, suffix) in [
            ("fn f() { if x |> match { Some(value)", " } {} {} }"),
            ("fn f() { if x |> match {} { Some(value)", " } {} }"),
        ] {
            let (range, text) = extract_range(&format!("{prefix}$0 => 1$0{suffix}"));
            let before = SourceFile::parse(&text, edition);
            let after = SourceFile::parse(&format!("{prefix}{suffix}"), edition);
            assert!(before.errors().is_empty());
            assert!(after.errors().is_empty());
            check_same(&before.reparse(range, "", edition)?, &after);
            let at = TextRange::empty(range.start());
            check_same(&after.reparse(at, &text[range], edition)?, &before);
        }
        Ok(())
    }

    #[test]
    fn reparse_keeps_contract_functions_eager() -> Result<(), crate::EditError> {
        let edition = Edition::CURRENT;
        let parse = |text: &str| SourceFile::parse_outline_with_verification(
            text, edition, Extensions::ALL_BLAZE, VerificationEnabled::Enabled,
        );
        let (range, text) = extract_range("fn f() requires ({ fn g() { let y = $01$0; } true }) {}");
        let edited = parse(&text).reparse(range, ".Some(2)", edition)?;
        let fresh = parse("fn f() requires ({ fn g() { let y = .Some(2); } true }) {}");
        assert_eq!(fresh.syntax_tree().flat().lazy_nodes().len(), 1);
        assert_eq!(edited.extensions(), Extensions::ALL_BLAZE);
        assert_eq!(edited.verification(), VerificationEnabled::Enabled);
        check_same(&edited, &fresh);
        Ok(())
    }

    #[test]
    fn reparse_lazy_body() {
        let before = "fn f() {\n    let x = 1;\n}\nfn g() {}\n";
        let after = "fn f() {\n    let x = 2 + 3;\n}\nfn g() {}\n";
        let outline = SourceFile::parse_outline(Text::from(before), Edition::CURRENT);
        let at = TextRange::new(TextSize::new(21), TextSize::new(22));
        assert_eq!(&before[at], "1");
        let Some((tree, errors, range)) = incremental_reparse(
            outline.syntax_tree().flat(),
            at,
            "2 + 3",
            &Text::from(after),
            [],
            Edition::CURRENT,
            Extensions::NONE,
            VerificationEnabled::Disabled,
            Some(Edition::CURRENT),
        ) else {
            panic!("expected incremental reparse of lazy body at {at:?}");
        };
        assert_eq!(range, TextRange::new(TextSize::new(7), TextSize::new(25)), "f's body");
        let reparsed = Parse::with_outline(
            Tree::new(std::sync::Arc::new(tree)),
            errors,
            Edition::CURRENT,
            true,
            Extensions::NONE,
            VerificationEnabled::Disabled,
        );
        let parsed = SourceFile::parse_outline(Text::from(after), Edition::CURRENT);
        assert_eq!(parsed.syntax_tree().flat().lazies().count(), 2);
        check_same(&reparsed, &parsed);
    }

    const INSERTS: &[&str] = &[
        "",
        " ",
        "\n",
        "\n\n",
        "{",
        "}",
        "(",
        ")",
        "[",
        "]",
        ";",
        ",",
        "x",
        "_",
        "#",
        "#[a]",
        "<",
        ">",
        "1.0",
        ".0",
        "0",
        "\"",
        "'",
        "r#",
        "//",
        "/// d\n",
        "/*",
        "*/",
        "let x = 1;",
        "fn f() {}",
        "fn g() { 1 }",
        "impl S {}",
        "struct S { a: u8 }",
        "mod m {}",
        "=>",
        "::",
        "unsafe",
        "async",
        "union",
        "macro_rules! m {}",
    ];

    /// Random edits of real files, each reparse the parse of the edited text: in full and as an
    /// outline.
    #[test]
    fn reparse_random_edits() -> std::io::Result<()> {
        let root = test_utils::repo_root()?;
        let mut files = Vec::new();
        for dir in ["crates/syntax/src", "crates/parser/src"] {
            rust_files_under(&root.join(dir), &mut files)?;
        }
        for dir in ["ok", "inline/ok"] {
            rust_files_under(&root.join("crates/parser/test_data/parser").join(dir), &mut files)?;
        }
        files.sort();
        assert!(files.len() > 100, "the sources and test data of syntax and parser");
        let mut rng = SplitMix64::new(0x2545_f491_4f6c_dd1d);
        for file in &files {
            let text = std::fs::read_to_string(file)?;
            let edits = if text.len() > 20_000 { 2 } else { 6 };
            let full = SourceFile::parse(&text, Edition::CURRENT);
            let outline = SourceFile::parse_outline(Text::from(text.as_str()), Edition::CURRENT);
            hash_large(&full);
            hash_large(&outline);
            for _ in 0..edits {
                let (delete, insert) = random_edit(&mut rng, &text);
                let mut after = text.clone();
                after.replace_range(Range::<usize>::from(delete), &insert);
                let check = || {
                    let Ok(reparsed) = full.reparse(delete, &insert, Edition::CURRENT) else {
                        panic!("full parse rejected random edit");
                    };
                    let parsed = SourceFile::parse(&after, Edition::CURRENT);
                    assert_eq_text!(
                        &format!("{:#?}", parsed.tree().syntax()),
                        &format!("{:#?}", reparsed.tree().syntax()),
                    );
                    same_hashes(&reparsed, &parsed);
                    let Ok(reparsed) = outline.reparse(delete, &insert, Edition::CURRENT) else {
                        panic!("outline rejected random edit");
                    };
                    let parsed =
                        SourceFile::parse_outline(Text::from(after.as_str()), Edition::CURRENT);
                    check_same(&reparsed, &parsed);
                };
                if std::panic::catch_unwind(std::panic::AssertUnwindSafe(check)).is_err() {
                    panic!("{}: {delete:?} replaced by {insert:?}", file.display());
                }
            }
        }
        Ok(())
    }

    /// Several random edits of real files at once, made into one parse by `reparse_to` from the
    /// parse before them: the parse of the text after them, in full and as an outline, sharing
    /// that text.
    #[test]
    fn reparse_to_random_edits() -> std::io::Result<()> {
        let root = test_utils::repo_root()?;
        let mut files = Vec::new();
        rust_files_under(&root.join("crates/syntax/src"), &mut files)?;
        files.sort();
        let mut rng = SplitMix64::new(0x9e37_79b9_7f4a_7c15);
        for file in &files {
            let text = std::fs::read_to_string(file)?;
            let full = SourceFile::parse(&text, Edition::CURRENT);
            let outline = SourceFile::parse_outline(Text::from(text.as_str()), Edition::CURRENT);
            hash_large(&full);
            hash_large(&outline);
            for edits in 1..4 {
                let mut after = text.clone();
                for _ in 0..edits {
                    let (delete, insert) = random_edit(&mut rng, &after);
                    after.replace_range(Range::<usize>::from(delete), &insert);
                }
                let shared = Text::from(after.as_str());
                let check = || {
                    let reparsed = full.reparse_to(shared.clone(), Edition::CURRENT);
                    let parsed = SourceFile::parse(&after, Edition::CURRENT);
                    assert_eq_text!(
                        &format!("{:#?}", parsed.tree().syntax()),
                        &format!("{:#?}", reparsed.tree().syntax()),
                    );
                    assert_eq!(reparsed.errors(), parsed.errors());
                    same_hashes(&reparsed, &parsed);
                    assert!(reparsed.syntax_tree().flat().source().ptr_eq(&shared));
                    let reparsed = outline.reparse_to(shared.clone(), Edition::CURRENT);
                    let parsed = SourceFile::parse_outline(shared.clone(), Edition::CURRENT);
                    check_same(&reparsed, &parsed);
                };
                if std::panic::catch_unwind(std::panic::AssertUnwindSafe(check)).is_err() {
                    panic!("{}: {edits} edits", file.display());
                }
            }
        }
        Ok(())
    }

    /// Random disjoint edits of real files made at once by `reparse_all`: the parse of the text
    /// after them, and the one `reparse` makes of them edit by edit, in full and as an outline.
    #[test]
    fn reparse_all_random_edits() -> std::io::Result<()> {
        let root = test_utils::repo_root()?;
        let mut files = Vec::new();
        rust_files_under(&root.join("crates/syntax/src"), &mut files)?;
        files.sort();
        let mut rng = SplitMix64::new(0x6a09_e667_f3bc_c908);
        for file in &files {
            let text = std::fs::read_to_string(file)?;
            let full = SourceFile::parse(&text, Edition::CURRENT);
            let outline = SourceFile::parse_outline(Text::from(text.as_str()), Edition::CURRENT);
            hash_large(&full);
            hash_large(&outline);
            for count in 1..8 {
                let mut owned: Vec<(TextRange, String)> =
                    (0..count).map(|_| random_edit(&mut rng, &text)).collect();
                owned.sort_by_key(|it| (it.0.start(), it.0.end()));
                let mut end = TextSize::new(0);
                owned.retain(|it| {
                    let disjoint = it.0.start() >= end;
                    if disjoint {
                        end = it.0.end();
                    }
                    disjoint
                });
                let edits: Vec<(TextRange, &str)> =
                    owned.iter().map(|(delete, insert)| (*delete, insert.as_str())).collect();
                let mut after = text.clone();
                for &(delete, insert) in edits.iter().rev() {
                    after.replace_range(Range::<usize>::from(delete), insert);
                }
                let check = || {
                    for parse in [&full, &outline] {
                        let Ok(at_once) = parse.reparse_all(&edits, Edition::CURRENT) else {
                            panic!("reparse rejected disjoint edits");
                        };
                        let mut one_by_one = parse.clone();
                        for &(delete, insert) in edits.iter().rev() {
                            let Ok(next) = one_by_one.reparse(delete, insert, Edition::CURRENT) else {
                                panic!("reparse rejected single edit at {delete:?}");
                            };
                            one_by_one = next;
                        }
                        let after = Text::from(after.as_str());
                        let parsed = match parse.is_outline() {
                            true => SourceFile::parse_outline(after, Edition::CURRENT),
                            false => SourceFile::parse_shared(after, Edition::CURRENT),
                        };
                        check_same(&at_once, &parsed);
                        check_same(&at_once, &one_by_one);
                        assert!(
                            at_once.syntax_tree().flat() == one_by_one.syntax_tree().flat(),
                            "the same tree"
                        );
                    }
                };
                if std::panic::catch_unwind(std::panic::AssertUnwindSafe(check)).is_err() {
                    panic!("{}: {edits:?}", file.display());
                }
            }
        }
        Ok(())
    }

    #[test]
    fn reparse_to_shares_a_distinct_source_with_equal_bytes() {
        let code = "fn f() { let x = 1; }";
        let old = Text::from_static(code);
        let new = Text::from(code);
        assert!(!old.ptr_eq(&new));
        for parse in [
            SourceFile::parse_shared(old.clone(), Edition::CURRENT),
            SourceFile::parse_outline(old, Edition::CURRENT),
        ] {
            let reparsed = parse.reparse_to(new.clone(), Edition::CURRENT);
            assert!(reparsed.syntax_tree().flat().source().ptr_eq(&new));
            check_same(&reparsed, &parse);
        }
    }

    #[test]
    fn inserting_a_crlf_blank_line_detaches_the_comment() {
        let before = "// comment\r\nfn f() {}";
        let after = "// comment\r\n\r\nfn f() {}";
        let parse = SourceFile::parse(before, Edition::CURRENT);
        check_same(
            &parse.reparse_to(after, Edition::CURRENT),
            &SourceFile::parse(after, Edition::CURRENT),
        );
    }

    /// The edit between two texts is the one that makes the first the second, at character
    /// boundaries, and covers no byte the two share at either end.
    #[test]
    fn edit_between_cuts_the_common_ends() {
        let long = "x".repeat(200);
        let cases = [
            ("abc", "abc"),
            ("abc", "abXc"),
            ("abc", "c"),
            ("", "fn f() {}"),
            ("fn f() {}", ""),
            ("aaaa", "aaaaaa"),
            ("let s = \"é\";", "let s = \"è\";"),
            ("é", "è"),
            ("ü", "u"),
        ];
        let mut all: Vec<(String, String)> =
            cases.iter().map(|&(a, b)| (a.to_owned(), b.to_owned())).collect();
        all.push((format!("{long}a{long}"), format!("{long}bb{long}")));
        let huge = "y".repeat(9000);
        all.push((format!("{huge}a{huge}"), format!("{huge}bb{huge}")));
        all.push((format!("{huge}é{long}"), format!("{huge}è{long}")));
        for (old, new) in &all {
            let (old, new) = (old.as_str(), new.as_str());
            let (delete, insert) =
                blaze_alloc_count::assert_at_most(0, "finding an edit", || edit_between(old, new));
            let start = usize::from(delete.start());
            let made = format!(
                "{}{}{}",
                &old[..start],
                &new[start..start + insert],
                &old[usize::from(delete.end())..]
            );
            assert_eq!(made, new, "{old:?} to {new:?}");
            let suffix = old.len() - usize::from(delete.end());
            assert_eq!(new.len() - suffix - start, insert);
            // No character both the deleted and the inserted text start (or end) with.
            let (deleted, inserted) = (&old[delete], &new[start..start + insert]);
            if let (Some(a), Some(b)) = (deleted.chars().next(), inserted.chars().next()) {
                assert_ne!(a, b, "{old:?} to {new:?}: a shared start");
            }
            if let (Some(a), Some(b)) = (deleted.chars().next_back(), inserted.chars().next_back())
            {
                assert_ne!(a, b, "{old:?} to {new:?}: a shared end");
            }
        }
        assert_eq!(edit_between(&format!("{long}a{long}"), &format!("{long}bb{long}")).0, {
            TextRange::new(TextSize::new(200), TextSize::new(201))
        });
        assert_eq!(edit_between(&format!("{huge}a{huge}"), &format!("{huge}bb{huge}")).0, {
            TextRange::new(TextSize::new(9000), TextSize::new(9001))
        });
    }

    fn random_edit(rng: &mut SplitMix64, text: &str) -> (TextRange, String) {
        let boundary = |mut at: usize| {
            while !text.is_char_boundary(at) {
                at -= 1;
            }
            at
        };
        let start = boundary(rng.index(text.len() + 1));
        let end = boundary((start + rng.index(12)).min(text.len())).max(start);
        let insert = match rng.index(4) {
            0 => {
                let from = boundary(rng.index(text.len() + 1));
                let to = boundary((from + rng.index(24)).min(text.len())).max(from);
                text[from..to].to_owned()
            }
            _ => INSERTS[rng.index(INSERTS.len())].to_owned(),
        };
        let (Ok(start), Ok(end)) = (TextSize::try_from(start), TextSize::try_from(end)) else {
            panic!("random edit exceeds TextSize");
        };
        let delete = TextRange::new(start, end);
        (delete, insert)
    }

    /// A warm edit allocates the trees it makes alone: for a block parsed again, the block's
    /// tree, the spliced tree and the parse's `Arc`; for a token, the last two. No buffer of
    /// the reparse itself (the lexer's and parser input's columns are their shelves'), and the
    /// same parse as the whole text's.
    #[test]
    fn a_warm_reparse_allocates_its_trees_alone() {
        let before = "fn f() {\n    let x = 1 + 2;\n}\nfn foo() {}\n";
        let edits = [
            ("fn f() {\n    let x = 1 + 3;\n}\nfn foo() {}\n", 3, "a block parsed again"),
            ("fn f() {\n    let x = 1 + 2;\n}\nfn fob() {}\n", 2, "a token replaced"),
        ];
        let parse = SourceFile::parse(before, Edition::CURRENT);
        for (after, budget, what) in edits {
            let after = Text::from(after);
            let cold = parse.reparse_to(after.clone(), Edition::CURRENT);
            let warm = blaze_alloc_count::assert_at_most(budget, what, || {
                parse.reparse_to(after.clone(), Edition::CURRENT)
            });
            let whole = SourceFile::parse(&after, Edition::CURRENT);
            let shown = format!("{:#?}", warm.tree().syntax());
            assert_eq!(shown, format!("{:#?}", cold.tree().syntax()));
            assert_eq!(shown, format!("{:#?}", whole.tree().syntax()));
        }
    }
}
