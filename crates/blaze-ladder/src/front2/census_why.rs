//! WHY a census row is left out: the evidence under a `SPLIT` row of the build census
//! (blaze-real examples/tempo_build.rs), read from the row's typed refusal ([`LeftOut`]) and
//! the names library's public tables, so a lane reads the cause instead of guessing it.
//!
//! One block a row, at most [`MOST_LINES`] lines and then `... N more` (rule 18), each line cut
//! at [`MOST_CHARS`] characters. Every list is sorted (by place, then key) before it is
//! printed: no map order reaches the output (rule 25). The four cases:
//!
//! - (a) a refused impl header whose path did not resolve (`Gap::RefusedImpl`, `Resolve(Path(
//!   PathError { .. why: NotFound }))`, "the header's path as written: `X`"): the modules the
//!   path was read in; every macro call filed there that was refused or made no text, with what
//!   its path resolves to; every call of the crate whose output declares the missing name, and
//!   every attribute or derive call on an item of that name; every unresolved `use` there; every
//!   item of that name in the crate's files and whether a `cfg` removed it.
//! - (b) a chain of constants and the bodies they need (`ConstPath`, `a body it needs`,
//!   `Nested`): one link a line, innermost first, each key it names shown by its path.
//! - (c) a member whose head was refused as `Unsupported(..)` (`lower: Head`): the member's
//!   line with the refused range marked `[[..]]`, and the mark of the token there.
//! - (d) any other: the innermost refusal and the item's `file:line`.
//!
//! What the public tables do not hold is printed as `not recorded: <what>`, naming the record
//! that would answer it.

use blaze_own::blaze_int::idx as u32_idx;
use core::fmt::{self, Write as _};

use blaze_id::ItemKey as LibKey;
use blaze_own::cap::{String, Vec};
use blaze_own::Alloc;
use blaze_scope::resolve::{At, CrateNames, ExpandNote, Names, NamesNote};
use blaze_scope::task::item_attrs;
use blaze_surface::{AttrKind, CallShape, ItemDetail, Namespace, PathKind, ScopeError};

use crate::front2::body::BodyError;
use crate::front2::check::CheckFail;
use crate::front2::heads::HeadError;
use crate::front2::item_shown::ItemShown;
use crate::front2::item_site::member_marks;
use crate::front2::keys::checker_of;
use crate::front2::program::{Front2Refusal, LeftAt, LeftOut};
use crate::front2::types::Why as TyWhy;
use crate::front2::world_items::Gap;
use crate::guarded::{Covariant, dedup_sorted};

/// The most lines a block prints before `... N more`.
pub const MOST_LINES: usize = 20;
/// The most characters a line keeps; a longer one ends in `...`.
pub const MOST_CHARS: usize = 400;
/// The most keys of a chain looked up by their shown text (each lookup reads every item).
const MOST_KEYS: usize = 8;
/// The most names an expansion's declarations list on its line.
const MOST_DECLS: usize = 12;

/// The markers a refusal's text joins one link of a chain to the next by, as the front end
/// writes them (consts.rs, const_at.rs): the text before a marker needed what comes after it.
const LINKS: [&str; 3] = [": a body it needs: ", " an array length names: ", ": its head was refused: "];

/// One row's evidence: at most [`MOST_LINES`] lines, and how many more were found.
pub struct WhyBlock<'a> {
    lines: Covariant<'a, Vec<Covariant<'a, String>>>,
    more: usize,
    alloc: Alloc<'a>,
}

impl<'a> WhyBlock<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> WhyBlock<'a> {
        let lines = with alloc = alloc {
            Covariant::new(Vec::with_capacity(MOST_LINES), alloc)
        };
        WhyBlock { lines, more: 0, alloc }
    }

    /// Adds one line (a newline in it written as a space, cut at [`MOST_CHARS`]), or counts it
    /// past [`MOST_LINES`].
    pub fn line(&mut self, args: fmt::Arguments<'_>) {
        if self.lines.len() >= MOST_LINES {
            self.more += 1;
            return;
        }
        with alloc = self.alloc {
            let mut said = Covariant::new(String::new(), alloc);
            if TextWriter(&mut said, alloc).write_fmt(args).is_err() {
                said.clear();
                said.push_str("(a line of this block did not format)");
            }
            self.lines.push(flat_cut(said.as_str(), MOST_CHARS, alloc));
        }
    }

    pub fn lines(&self) -> &[Covariant<'a, String>] {
        self.lines.as_slice()
    }

    /// The lines found past [`MOST_LINES`].
    pub fn more(&self) -> usize {
        self.more
    }

    /// `WHY` and the lines under it, each after `indent`; then `... N more` when some were cut.
    pub fn write_to(&self, out: &mut dyn fmt::Write, indent: &str) -> fmt::Result {
        writeln!(out, "{indent}WHY")?;
        for l in self.lines.iter() {
            writeln!(out, "{indent}  {}", l.as_str())?;
        }
        if self.more > 0 {
            writeln!(out, "{indent}  ... {} more", self.more)?;
        }
        Ok(())
    }
}

// Preserve the formatting result for callers that report or inspect `fmt::Error`.
struct TextWriter<'s, 'a>(&'s mut String, Alloc<'a>);

impl fmt::Write for TextWriter<'_, '_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        with alloc = self.1 {
            self.0.push_str(text);
        }
        Ok(())
    }
}

/// `text` on one line (each newline a space), cut at `most` characters with `...` after.
pub fn flat_cut<'a>(text: &str, most: usize, alloc: Alloc<'a>) -> Covariant<'a, String> {
    with alloc = alloc {
        let mut out = Covariant::new(String::with_capacity(text.len().min(most.saturating_add(3))), alloc);
        for (n, c) in text.chars().enumerate() {
            if n == most {
                out.push_str("...");
                break;
            }
            out.push(if c == '\n' { ' ' } else { c });
        }
        out
    }
}

/// The links of a refusal's chain (`text` cut at each of [`LINKS`]), INNERMOST FIRST: the
/// last thing needed leads. A text with no marker is one link.
pub fn chain_links<'t, 'a>(text: &'t str, alloc: Alloc<'a>) -> Covariant<'a, Vec<&'t str>> {
    with alloc = alloc {
        let mut links = Covariant::new(Vec::with_capacity(4), alloc);
        links.extend_from_iter(chain_parts(text));
        links.reverse();
        links
    }
}

fn chain_parts(text: &str) -> impl Iterator<Item = &str> {
    let mut rest = Some(text);
    core::iter::from_fn(move || {
        let text = rest.take()?;
        if let Some((at, len)) = LINKS.iter().filter_map(|m| text.find(m).map(|at| (at, m.len()))).min() {
            rest = text.get(at + len..);
            text.get(..at)
        } else {
            Some(text)
        }
    })
}

/// The line of `text` that holds `start`, the bytes `start..end` (cut at the line's end)
/// between `[[` and `]]`, and that line's number (1-based); `None` when the range is not in
/// `text` on character boundaries.
pub fn marked_line<'a>(text: &str, start: usize, end: usize, alloc: Alloc<'a>) -> Option<(usize, Covariant<'a, String>)> {
    let (number, parts) = marked_parts(text, start, end)?;
    with alloc = alloc {
        let mut out = Covariant::new(String::with_capacity(parts.iter().map(|part| part.len()).sum()), alloc);
        for part in parts {
            out.push_str(part);
        }
        Some((number, out))
    }
}

fn marked_parts(text: &str, start: usize, end: usize) -> Option<(usize, [&str; 5])> {
    if start > end || end > text.len() || !text.is_char_boundary(start) || !text.is_char_boundary(end) {
        return None;
    }
    let line_start = text.get(..start)?.rfind('\n').map_or(0, |at| at + 1);
    let line_end = text.get(start..)?.find('\n').map_or(text.len(), |at| start + at);
    let end = end.min(line_end);
    let number = 1 + text.get(..start)?.matches('\n').count();
    Some((number, [text.get(line_start..start)?.trim_start(), "[[", text.get(start..end)?, "]]", text.get(end..line_end)?]))
}

/// The path written in a refused header's why: what follows "the header's path as written: `"
/// (header_written.rs `WRITTEN`) up to its closing back-quote.
pub fn written_path(why: &str) -> Option<&str> {
    let at = why.find(crate::front2::header_written::WRITTEN)? + crate::front2::header_written::WRITTEN.len();
    let rest = why.get(at..)?.strip_prefix('`')?;
    rest.get(..rest.rfind('`')?)
}

/// The failing segment of a `PathError`'s `Debug` text (`.., at: 2, ..`).
pub fn failed_segment(why: &str) -> Option<usize> {
    let at = why.find("PathError {")?;
    let rest = why.get(at..)?;
    let n = rest.split_once(" at: ")?.1;
    let digits = n.find(|c: char| !c.is_ascii_digit()).unwrap_or(n.len());
    n.get(..digits)?.parse().ok()
}

/// The segments of a written path, each without its generic arguments (`a::B<T>` is `a`, `B`).
pub fn plain_segments<'t, 'a>(written: &'t str, alloc: Alloc<'a>) -> Covariant<'a, Vec<&'t str>> {
    with alloc = alloc { segment_scratch(written) }
}

fn each_plain_segment<'t>(written: &'t str, mut each: impl FnMut(&'t str)) {
    let mut depth = 0usize;
    let mut start = 0usize;
    let mut cut: Option<usize> = None;
    let b = written.as_bytes();
    let mut i = 0;
    while let Some(&byte) = b.get(i) {
        match byte {
            b'<' => {
                if depth == 0 && cut.is_none() {
                    cut = Some(i);
                }
                depth += 1;
            }
            b'>' => depth = depth.saturating_sub(1),
            b':' if depth == 0 && b.get(i + 1) == Some(&b':') => {
                let Some(seg) = written.get(start..cut.unwrap_or(i)).map(str::trim) else { return };
                if !seg.is_empty() {
                    each(seg);
                }
                i += 2;
                start = i;
                cut = None;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    let Some(seg) = written.get(start..cut.unwrap_or(b.len())).map(str::trim) else { return };
    if !seg.is_empty() {
        each(seg);
    }
}

fn segment_scratch<'t, 'a>(written: &'t str) -> Covariant<'a, Vec<&'t str>> using alloc: Alloc<'a> {
    let mut out = Covariant::new(Vec::with_capacity(4), alloc);
    each_plain_segment(written, |segment| {
        with alloc = alloc {
            out.push(segment);
        }
    });
    out
}

/// Each `ItemKey(..)` token of `text`, in order, each once.
pub fn key_tokens<'t, 'a>(text: &'t str, alloc: Alloc<'a>) -> Covariant<'a, Vec<&'t str>> {
    with alloc = alloc {
        let mut out = Covariant::new(Vec::with_capacity(4), alloc);
        let mut seen = Covariant::new(blaze_hash::cap::Set::new(), alloc);
        for token in key_parts(text) {
            if seen.insert(token) {
                out.push(token);
            }
        }
        out
    }
}

fn key_parts(text: &str) -> impl Iterator<Item = &str> {
    let mut rest = text;
    core::iter::from_fn(move || {
        let at = rest.find("ItemKey(")?;
        let end = at + rest.get(at..)?.find(')')? + 1;
        let token = rest.get(at..end)?;
        rest = rest.get(end..)?;
        Some(token)
    })
}

/// Whether an item text (a derive's or an attribute's input) declares an item named `name`.
pub fn declares_named(input: &str, name: &str) -> bool {
    const KEYWORDS: [&str; 9] = ["struct ", "enum ", "union ", "trait ", "type ", "fn ", "mod ", "const ", "static "];
    KEYWORDS.iter().any(|k| {
        let mut rest = input;
        while let Some((_, tail)) = rest.split_once(*k) {
            rest = tail;
            let after = rest.trim_start();
            if let Some(tail) = after.strip_prefix(name) {
                if !tail.starts_with(|c: char| c.is_alphanumeric() || c == '_') {
                    return true;
                }
            }
        }
        false
    })
}

// ---------------------------------------------------------------------------------------------
// The evidence, over the names.

/// The evidence for `row`, a fn the survey left out (module docs: cases a to d).
pub fn why_of<'n, 'a>(names: &'n Names<'n>, row: &LeftOut, alloc: Alloc<'a>) -> WhyBlock<'a> {
    let mut block = WhyBlock::new_in(alloc);
    if let Front2Refusal::Check(CheckFail::Gap { gaps, .. }) = &row.refusal {
        if let Some(Gap::RefusedImpl { impl_, why, .. }) = gaps.first() {
            if why.contains("Resolve(Path(PathError") {
                with alloc = alloc {
                    header_path(names, *impl_, why, &mut block);
                }
                return block;
            }
        }
    }
    if let Front2Refusal::Lower(BodyError::Head { item, error: HeadError::Item(_, why) }) = &row.refusal {
        match why.as_ref() {
            TyWhy::Infrastructure(cause) => {
                block.line(format_args!("the item {}: {cause}", ItemShown::of_lib(names, *item)));
                return block;
            }
            TyWhy::Program(said, _) if said.contains("its head was refused") => {
                with alloc = alloc {
                    member_head(names, *item, said, &mut block);
                }
                return block;
            }
            TyWhy::Unsupported(said, r) | TyWhy::UnsupportedIn(said, _, r) => {
                let text = names.item_text(*item).map(|t| t.text);
                block.line(format_args!("the item {}: its head was refused: {said}", ItemShown::of_lib(names, *item)));
                with alloc = alloc {
                    refused_range(names, *item, None, text, u32_idx(r.start), u32_idx(r.end), &mut block);
                }
                return block;
            }
            TyWhy::Need(_) | TyWhy::Program(..) | TyWhy::Resolve(..) | TyWhy::NoCheckerType(..)
            | TyWhy::AssocNotFound(..) | TyWhy::AssocAmbiguous(..) | TyWhy::TwoPrincipals(..)
            | TyWhy::TypeMacro(..) | TyWhy::PatternType(..) | TyWhy::ConstPath(..)
            | TyWhy::NeedConst(..) | TyWhy::Regions(_) => {}
        }
    }
    if row.whole.contains("ConstPath(") || row.whole.contains("Nested {") || LINKS.first().is_some_and(|m| row.whole.contains(*m)) {
        with alloc = alloc {
            const_chain(names, &row.whole, &mut block);
        }
        return block;
    }
    with alloc = alloc {
        other(names, row, &mut block);
    }
    block
}

/// Case (a): an impl's header path that did not resolve.
fn header_path<'n>(names: &'n Names<'n>, impl_: LibKey, why: &str, block: &mut WhyBlock<'_>) using alloc: Alloc<'_> {
    let Some(written) = written_path(why) else {
        block.line(format_args!("not recorded: the header's path as written (the refusal's text has no \"{}\")", crate::front2::header_written::WRITTEN));
        return;
    };
    let segments = segment_scratch(written);
    let at = failed_segment(why);
    let segments = segments.as_slice();
    let name = at.and_then(|i| segments.get(i).copied()).or(segments.last().copied()).unwrap_or(written);
    block.line(format_args!("the impl {} names `{written}`; it stops at segment {} `{name}`", ItemShown::of_lib(names, impl_), at.map_or(-1, blaze_own::Int::widen_to::<i128>)));
    let Some(krate) = names.crate_of(impl_) else {
        block.line(format_args!("not recorded: the crate of impl {impl_:x}"));
        return;
    };
    let Some(c) = names.try_krate(krate) else {
        block.line(format_args!("not recorded: crate {krate}"));
        return;
    };
    // The module the path was read in: the PathError's, which the gap holds as text only.
    let module_token = why.find("PathError { module: ").and_then(|at| key_parts(why.get(at..)?).next());
    let mut module = None;
    if let Some(token) = module_token {
        let mut shown = Covariant::new(String::new(), alloc);
        let mut matching = None;
        let mut found = 0usize;
        for m in names.modules(krate) {
            shown.clear();
            if write!(TextWriter(&mut shown, alloc), "{:?}", m.key).is_ok() && shown.as_str() == token {
                matching = Some(m.key);
                found += 1;
            }
        }
        // An `ItemKey` prints its first 12 hex digits, which are its crate's prefix
        // (`ItemKey::crate_prefix`): every module of the crate prints the same. Census g033201
        // took the smallest of them (a block module of another file) and said the path was read
        // there. Only a token one module alone prints names it.
        if found == 1 {
            module = matching;
        } else if found > 1 {
            block.line(format_args!("the module the path was read in prints as `{token}`, as {found} modules of the crate do: taken as the impl's own"));
        }
    }
    let module = match module.or_else(|| names.module_of(impl_)) {
        Some(m) => m,
        None => {
            block.line(format_args!("not recorded: the module of impl {impl_:x} (no item text)"));
            return;
        }
    };
    if module_token.is_some() && Some(module) != names.module_of(impl_) {
        block.line(format_args!("the path is read in module `{}`, not the impl's own", c.path_of(module).unwrap_or("?")));
    }
    let chain: &[LibKey] = match c.chains.get(&module) {
        Some(ch) => ch.as_slice(),
        None => core::slice::from_ref(&module),
    };
    let mut shown_chain = Covariant::new(String::new(), alloc);
    for (i, m) in chain.iter().enumerate() {
        if i > 0 {
            shown_chain.push_str(" < ");
        }
        shown_chain.push_str(c.path_of(*m).unwrap_or("?"));
    }
    block.line(format_args!("modules read: {}", shown_chain.as_str()));
    let notes = expand_notes(c);

    // (i) the calls filed in those modules that were refused or made no text, by place.
    let mut calls = Covariant::new(Vec::with_capacity(16), alloc);
    for (&key, call) in c.tables.calls.iter() {
        if let Some(depth) = chain.iter().position(|m| *m == call.module) {
            calls.push((depth, call.loc.file, call.loc.offset, key));
        }
    }
    calls.as_mut_slice().sort_unstable();
    let mut expanded = 0usize;
    let mut inert = 0usize;
    for &(_, _, _, key) in calls.iter() {
        let Some(call) = c.tables.calls.get(&key) else { continue };
        // A built-in attribute (`repr`, `inline`, `automatically_derived`, ..) is inert: it is
        // never expanded and never resolves as a macro, so it names no cause (census
        // g033201 listed 200 of them as "NEVER MADE" under one row).
        if matches!(call.kind, CallShape::Attr) && blaze_surface::builtin_attrs::BUILTIN_ATTRS.binary_search(&call.name).is_ok() {
            inert += 1;
            continue;
        }
        let state = match c.expansions.get(&key) {
            None => "NEVER MADE (no expansion filed)",
            Some(e) if e.refused().is_some() => "REFUSED",
            Some(e) if e.made.is_none() => "MADE NO TEXT",
            Some(_) => {
                expanded += 1;
                continue;
            }
        };
        let mut line = Covariant::new(String::new(), alloc);
        let _ = write!(TextWriter(&mut line, alloc), "call `{}` ({}) at ", call.name, shape(call.kind));
        loc_line(c, call.loc, &mut line);
        let _ = write!(TextWriter(&mut line, alloc), ": {state}");
        if let Some(r) = c.expansions.get(&key).and_then(|e| e.refused()) {
            let _ = write!(TextWriter(&mut line, alloc), ": {}", r.why.text());
        }
        line.push_str("; its path ");
        resolved_macro(names, call.module, call.name, &mut line);
        block.line(format_args!("{}", line.as_str()));
        for note in notes_of(&notes, key) {
            block.line(format_args!("  note: {note:?}"));
        }
    }
    block.line(format_args!("{expanded} other calls there expanded; {inert} built-in attributes (inert) not listed"));

    // (ii) every call of the crate whose output declares `name`, and every attribute or derive
    // call on an item of that name (its input declares it).
    let mut writers = Covariant::new(Vec::with_capacity(4), alloc);
    for (&key, call) in c.tables.calls.iter() {
        let on_item = call.kind != CallShape::FnLike && declares_named(call.input, name);
        let made = c.expansions.get(&key).and_then(|e| e.made).is_some_and(|m| outline_declares(m.text, &m.outline, name));
        if on_item || made {
            writers.push((call.loc.file, call.loc.offset, key));
        }
    }
    writers.as_mut_slice().sort_unstable();
    if writers.is_empty() {
        block.line(format_args!("no macro call of the crate declares `{name}` or is written on an item of that name"));
    }
    for &(_, _, key) in writers.iter() {
        let Some(call) = c.tables.calls.get(&key) else { continue };
        let mut line = Covariant::new(String::new(), alloc);
        let _ = write!(TextWriter(&mut line, alloc), "`{}` ({}) in `{}` at ", call.name, shape(call.kind), c.path_of(call.module).unwrap_or("?"));
        loc_line(c, call.loc, &mut line);
        match c.expansions.get(&key) {
            None => line.push_str(": never made"),
            Some(e) => match (e.refused(), e.made) {
                (Some(r), _) => {
                    let _ = write!(TextWriter(&mut line, alloc), ": refused: {}", r.why.text());
                }
                (None, None) => line.push_str(": ran, made no text"),
                (None, Some(m)) => {
                    line.push_str(": ran; declares ");
                    decls_of(m.text, &m.outline, &mut line);
                }
            },
        }
        block.line(format_args!("{}", line.as_str()));
    }

    // (iii) the unresolved imports, macro paths and refused calls of those modules.
    for m in chain.iter() {
        let path = c.path_of(*m).unwrap_or("?");
        let Some(done) = c.done.get(m) else {
            block.line(format_args!("not recorded: module `{path}` has no finished scope (CrateNames::done)"));
            continue;
        };
        for e in done.scope.as_ref().errors.iter() {
            match e {
                ScopeError::Import { path: p, segment, why, .. } => {
                    block.line(format_args!("module `{path}`: unresolved use `{}` at segment {segment}: {why:?}", path_text(p.kind, &p.segments).as_str()));
                }
                ScopeError::Macro { path: p, segment, why, .. } => {
                    block.line(format_args!("module `{path}`: unresolved macro path `{}` at segment {segment}: {why:?}", path_text(p.kind, &p.segments).as_str()));
                }
                ScopeError::Refused { name: n, why, .. } => {
                    block.line(format_args!("module `{path}`: refused call `{n}`: {}", why.text()));
                }
                ScopeError::ExternCrate { .. } | ScopeError::RestrictedNotAncestor { .. }
                | ScopeError::Duplicate { .. } | ScopeError::WiderReexport { .. } | ScopeError::Ambiguous { .. }
                | ScopeError::Inconsistent { .. } | ScopeError::RecursionLimit { .. } => {}
            }
        }
    }

    // (iv) every item of that name in the crate's files, and whether a cfg removed it.
    let mut found = 0usize;
    for (fi, f) in c.files.iter().enumerate() {
        for item in f.outline.items() {
            let Some(r) = item.name else { continue };
            if !named_kind(item.detail) || item.text(f.text, r).trim_start_matches("r#") != name {
                continue;
            }
            found += 1;
            let attrs = item_attrs(&c.cfg, &f.outline, item, f.text, alloc);
            let line_no = 1 + f.text.bytes().take(u32_idx(item.range.start)).filter(|&b| b == b'\n').count();
            let mut cfgs = Covariant::new(String::new(), alloc);
            for a in f.outline.attrs(item) {
                if matches!(a.kind, AttrKind::Cfg | AttrKind::CfgAttr) {
                    cfgs.push(' ');
                    cfgs.push_str(item.text(f.text, a.range));
                }
            }
            let state = if attrs.cfg_ok { "cfg on" } else { "REMOVED by cfg" };
            block.line(format_args!("`{name}` declared at {}:{line_no} (file {fi}): {state}{}", f.shown, cfgs.as_str()));
        }
    }
    if found == 0 {
        block.line(format_args!("no item named `{name}` in the crate's {} files (an expansion's are above)", c.files.len()));
    }
}

/// Case (c): a member whose head was refused, from body.rs `refused_head`'s words.
fn member_head<'n>(names: &'n Names<'n>, container: LibKey, said: &str, block: &mut WhyBlock<'_>) using alloc: Alloc<'_> {
    let Some(token) = said.find("member ").and_then(|at| key_parts(said.get(at..)?).next()) else {
        block.line(format_args!("not recorded: the member's key (the refusal reads: {said})"));
        return;
    };
    let inner = said.find("Unsupported(").and_then(|at| said.get(at..)).unwrap_or(said);
    block.line(format_args!("member {token} of {}: {inner}", ItemShown::of_lib(names, container)));
    let Some(range) = last_range(inner) else {
        block.line(format_args!("not recorded: the refused range (no `Range {{ start, end }}` in the refusal)"));
        return;
    };
    let mut shown = Covariant::new(String::new(), alloc);
    let member = names.members(container).and_then(|ms| {
        ms.iter().find(|m| {
            shown.clear();
            write!(TextWriter(&mut shown, alloc), "{:?}", checker_of(m.key)).is_ok() && shown.as_str() == token
        })
    });
    let Some(m) = member else {
        block.line(format_args!("not recorded: the member {token} among {}'s members (Names::members)", ItemShown::of_lib(names, container)));
        return;
    };
    refused_range(names, container, Some(m.written_by), Some(m.text), range.0, range.1, block);
}

/// The refused range of a member's (or an item's) text marked, and the mark of its token.
fn refused_range<'n>(names: &'n Names<'n>, owner: LibKey, written_by: Option<Option<LibKey>>, text: Option<&str>, start: usize, end: usize, block: &mut WhyBlock<'_>) using alloc: Alloc<'_> {
    let Some(text) = text else {
        block.line(format_args!("not recorded: the text of {owner:x}"));
        return;
    };
    match marked_parts(text, start, end) {
        Some((n, [before, open, marked, close, after])) => {
            block.line(format_args!("line {n} of its text: {before}{open}{marked}{close}{after}"));
        }
        None => block.line(format_args!("not recorded: the range {start}..{end} is not in its text ({} bytes)", text.len())),
    }
    let Some(krate) = names.crate_of(owner) else { return };
    let Some(c) = names.try_krate(krate) else {
        block.line(format_args!("not recorded: crate {krate}"));
        return;
    };
    let by = match written_by {
        Some(by) => by,
        None => match names.place(owner).map(|p| p.at) {
            Some(At::Expansion(call)) => Some(call),
            Some(At::File(_)) | None => None,
        },
    };
    if let Some(call) = by {
        let mut line = Covariant::new(String::new(), alloc);
        match c.tables.calls.get(&call) {
            Some(cs) => {
                let _ = write!(TextWriter(&mut line, alloc), "written by `{}` ({}) at ", cs.name, shape(cs.kind));
                loc_line(c, cs.loc, &mut line);
            }
            None => {
                let _ = write!(TextWriter(&mut line, alloc), "written by call {call:x} (not in the crate's call table)");
            }
        }
        block.line(format_args!("{}", line.as_str()));
    }
    let marks = match written_by {
        Some(w) => member_marks(names, owner, w, text),
        None => crate::front2::item_site::item_marks(names, owner, text),
    };
    match marks {
        Err(lost) => block.line(format_args!("its marks: lost: {lost:?}")),
        Ok(None) => block.line(format_args!("its marks: none: the text is as written in a file, every token call-site at its module")),
        Ok(Some(marks)) => match text.get(start..end) {
            None => block.line(format_args!("not recorded: the token at {start}..{end}")),
            Some(token) => match marks.mark_of(token) {
                Ok(Some(mark)) => block.line(format_args!("the mark of `{token}`: {mark:?}")),
                Ok(None) => block.line(format_args!("the mark of `{token}`: no row starts there (written at the call, as in its text)")),
                Err(miss) => block.line(format_args!("the mark of `{token}`: {miss:?}")),
            },
        },
    }
}

/// Case (b): a chain of constants and bodies, innermost first, each key by its path.
fn const_chain<'n>(names: &'n Names<'n>, whole: &str, block: &mut WhyBlock<'_>) using alloc: Alloc<'_> {
    let mut links = Covariant::new(Vec::with_capacity(4), alloc);
    for link in chain_parts(whole) {
        links.push(link);
    }
    for (i, link) in links.iter().rev().enumerate() {
        let role = if i == 0 { "innermost" } else { "needed by" };
        block.line(format_args!("{}. {role}: {link}", i + 1));
    }
    let mut tokens = Covariant::new(Vec::with_capacity(4), alloc);
    for token in key_parts(whole) {
        if !tokens.contains(&token) {
            tokens.push(token);
            if tokens.len() == MOST_KEYS {
                break;
            }
        }
    }
    for (token, key) in keys_by_shown(names, tokens.as_slice()).iter() {
        let mut line = Covariant::new(String::new(), alloc);
        let _ = write!(TextWriter(&mut line, alloc), "{token} is {} at ", ItemShown::of_lib(names, *key));
        place_line(names, *key, &mut line);
        block.line(format_args!("{}", line.as_str()));
    }
}

/// Case (d): the innermost refusal and the item's place.
fn other<'n>(names: &'n Names<'n>, row: &LeftOut, block: &mut WhyBlock<'_>) using alloc: Alloc<'_> {
    block.line(format_args!("innermost: {}", chain_parts(&row.whole).last().unwrap_or("")));
    let key = match row.at {
        Some(LeftAt::Lib(k)) => Some(k),
        Some(LeftAt::Item(k) | LeftAt::In { item: k, .. }) => {
            let token = crate::guarded::format_scratch(alloc, format_args!("{k:?}"));
            keys_by_shown(names, &[token.0.as_str()]).first().map(|(_, k)| *k)
        }
        None => None,
    };
    match key {
        Some(k) => {
            let mut line = Covariant::new(String::new(), alloc);
            let _ = write!(TextWriter(&mut line, alloc), "the item {} at ", ItemShown::of_lib(names, k));
            place_line(names, k, &mut line);
            if let Some(LeftAt::In { range, .. }) = row.at {
                let _ = write!(TextWriter(&mut line, alloc), " (bytes {}..{} of its text)", range.start, range.end);
            }
            block.line(format_args!("{}", line.as_str()));
        }
        None => block.line(format_args!("not recorded: the item's place (the row's `at` is {:?})", row.at)),
    }
}

// ---------------------------------------------------------------------------------------------
// Small readers.

fn shape(kind: CallShape) -> &'static str {
    match kind {
        CallShape::FnLike => "fn-like",
        CallShape::Attr => "attribute",
        CallShape::Derive => "derive",
    }
}

/// Whether an outline entry of this kind is an item a path's segment can name.
fn named_kind(detail: ItemDetail) -> bool {
    matches!(
        detail,
        ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union | ItemDetail::Trait | ItemDetail::TraitAlias | ItemDetail::TypeAlias | ItemDetail::Mod { .. } | ItemDetail::MacroRules { .. } | ItemDetail::MacroDef
    )
}

/// Whether an expansion's outline holds an item named `name` at its top.
fn outline_declares(text: &str, outline: &blaze_zir::file_items::Outline<'_>, name: &str) -> bool {
    outline.items().iter().any(|it| it.parent.is_none() && it.name.is_some_and(|r| it.text(text, r).trim_start_matches("r#") == name))
}

/// The names an expansion declares at its top, at most [`MOST_DECLS`].
fn decls_of(text: &str, outline: &blaze_zir::file_items::Outline<'_>, out: &mut String) using alloc: Alloc<'_> {
    let mut n = 0usize;
    let mut unnamed = 0usize;
    for it in outline.items().iter().filter(|it| it.parent.is_none()) {
        match it.name {
            Some(r) if n < MOST_DECLS => {
                if n > 0 {
                    out.push_str(", ");
                }
                out.push_str(it.text(text, r));
                n += 1;
            }
            Some(_) => n += 1,
            None => unnamed += 1,
        }
    }
    if n > MOST_DECLS {
        let _ = write!(TextWriter(&mut *out, alloc), " and {} more", n - MOST_DECLS);
    }
    if n == 0 {
        out.push_str("no named item");
    }
    let _ = write!(TextWriter(out, alloc), " ({unnamed} unnamed: impls, uses, calls)");
}

/// `file:line` of a call's place.
fn loc_line(c: &CrateNames<'_>, loc: blaze_scope::task::Loc, out: &mut String) using alloc: Alloc<'_> {
    match c.line_of(loc) {
        Some((f, line)) => {
            let _ = write!(TextWriter(out, alloc), "{}:{line}", f.shown);
        }
        None => {
            let _ = write!(TextWriter(out, alloc), "file {} offset {}", loc.file, loc.offset);
        }
    }
}

/// `file:line` of a library item, or the call whose expansion holds it.
fn place_line(names: &Names<'_>, key: LibKey, out: &mut String) using alloc: Alloc<'_> {
    let Some(place) = names.place(key) else {
        out.push_str("(no place)");
        return;
    };
    let Some(c) = names.try_krate(place.krate) else {
        let _ = write!(TextWriter(out, alloc), "(no crate {})", place.krate);
        return;
    };
    match place.at {
        At::File(file) => match c.files.get(u32_idx(file)) {
            Some(f) => {
                let start = f.outline.items().get(place.item.at()).map_or(0, |it| u32_idx(it.range.start)).min(f.text.len());
                let _ = write!(TextWriter(out, alloc), "{}:{}", f.shown, 1 + f.text.bytes().take(start).filter(|&b| b == b'\n').count());
            }
            None => {
                let _ = write!(TextWriter(out, alloc), "(file {file} of crate {})", c.name);
            }
        },
        At::Expansion(call) => match c.tables.calls.get(&call) {
            Some(cs) => {
                let _ = write!(TextWriter(&mut *out, alloc), "the expansion of `{}` at ", cs.name);
                loc_line(c, cs.loc, out);
            }
            None => {
                let _ = write!(TextWriter(out, alloc), "the expansion of call {call:x}");
            }
        },
    }
}

/// What a macro path written in `module` resolves to, or where it stops.
fn resolved_macro<'n>(names: &'n Names<'n>, module: LibKey, written: &str, out: &mut String) using alloc: Alloc<'_> {
    let (kind, rest) = match written.strip_prefix("::") {
        Some(rest) => (PathKind::Abs, rest),
        None => match written.strip_prefix("crate::") {
            Some(rest) => (PathKind::Crate, rest),
            None => (PathKind::Plain, written),
        },
    };
    let segments = segment_scratch(rest);
    let got = blaze_scope::names::path(names, module, Namespace::Macros, blaze_scope::names::Written { kind, segments: segments.as_slice() }, alloc);
    match got {
        Ok(r) if r.consumed == segments.len() => {
            let _ = write!(TextWriter(out, alloc), "resolves to {:?}", r.def);
        }
        Ok(r) => {
            let _ = write!(TextWriter(out, alloc), "resolves {} of {} segments, to {:?}", r.consumed, segments.len(), r.def);
        }
        Err(e) => {
            let _ = write!(TextWriter(out, alloc), "does not resolve: {e}");
        }
    }
}

/// `a::b` with its kind's prefix.
fn path_text<'a>(kind: PathKind, segments: &[&str]) -> Covariant<'a, String> using alloc: Alloc<'a> {
    let mut out = Covariant::new(String::new(), alloc);
    match kind {
        PathKind::Plain => {}
        PathKind::Crate => out.push_str("crate::"),
        PathKind::SelfMod => out.push_str("self::"),
        PathKind::Super(n) => {
            for _ in 0..n {
                out.push_str("super::");
            }
        }
        PathKind::Abs => out.push_str("::"),
        PathKind::DollarCrate(_) => {
            let _ = write!(TextWriter(&mut out, alloc), "{kind:?}::");
        }
    }
    for (i, s) in segments.iter().enumerate() {
        if i > 0 {
            out.push_str("::");
        }
        out.push_str(s);
    }
    out
}

/// The crate's expansion notes by call key, sorted.
fn expand_notes<'c, 'a>(c: &'c CrateNames<'_>) -> Covariant<'a, Vec<(LibKey, &'c ExpandNote<'c>)>> using alloc: Alloc<'a> {
    let mut out = Covariant::new(Vec::with_capacity(16), alloc);
    for n in c.notes.iter() {
        if let NamesNote::Expand { call, note, .. } = n {
            out.push((*call, note));
        }
    }
    out.as_mut_slice().sort_by_key(|(k, _)| *k);
    out
}

/// The notes of `call` in a list [`expand_notes`] made.
fn notes_of<'l, 'c>(notes: &'l [(LibKey, &'c ExpandNote<'c>)], call: LibKey) -> impl Iterator<Item = &'c ExpandNote<'c>> + 'l {
    let start = notes.partition_point(|(k, _)| *k < call);
    notes.iter().skip(start).take_while(move |(k, _)| *k == call).map(|(_, n)| *n)
}

/// The library key each token (`ItemKey(..)`, a key's `Debug`, library or checker) names, by
/// reading every item and module of every crate once; a token two keys show as is listed twice.
fn keys_by_shown<'t, 'a>(names: &Names<'_>, tokens: &[&'t str]) -> Covariant<'a, Vec<(&'t str, LibKey)>> using alloc: Alloc<'a> {
    let mut out = Covariant::new(Vec::with_capacity(tokens.len()), alloc);
    if tokens.is_empty() {
        return out;
    }
    let mut shown = Covariant::new(String::new(), alloc);
    for krate in 0..names.crates().len() {
        let items = names.items(krate).map(|(key, _, _)| key);
        let modules = names.modules(krate).map(|m| m.key);
        for key in items.chain(modules) {
            for form in 0..2 {
                shown.clear();
                let ok = match form {
                    0 => write!(TextWriter(&mut shown, alloc), "{key:?}"),
                    _ => write!(TextWriter(&mut shown, alloc), "{:?}", checker_of(key)),
                };
                if ok.is_ok() {
                    if let Some(t) = tokens.iter().find(|t| **t == shown.as_str()) {
                        out.push((*t, key));
                    }
                }
            }
        }
    }
    out.as_mut_slice().sort_unstable_by(|a, b| a.0.cmp(b.0).then(a.1.cmp(&b.1)));
    dedup_sorted(&mut out);
    out
}

/// The last `Range { start: A, end: B }` of a refusal's text.
fn last_range(text: &str) -> Option<(usize, usize)> {
    let at = text.rfind("Range { start: ")?;
    let rest = text.get(at + "Range { start: ".len()..)?;
    let comma = rest.find(',')?;
    let start = rest.get(..comma)?.trim().parse().ok()?;
    let rest = rest.get(comma..)?;
    let end_at = rest.find("end: ")? + 5;
    let rest = rest.get(end_at..)?;
    let close = rest.find(|c: char| !c.is_ascii_digit())?;
    Some((start, rest.get(..close)?.parse().ok()?))
}

#[cfg(test)]
mod tests {
    use super::{
        Covariant, MOST_CHARS, MOST_LINES, String, TextWriter, WhyBlock, chain_links,
        declares_named, failed_segment, flat_cut, key_tokens, last_range, marked_line, plain_segments, written_path,
    };

    /// A made-up chain in the front end's words: the innermost link leads, one a line.
    #[test]
    fn census_why_chain_is_innermost_first() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let text = "ConstPath(\"<P>::LIMBS: constant ItemKey(aaaaaaaaaaaa): a body it needs: checking ItemKey(bbbbbbbbbbbb): the constant ItemKey(cccccccccccc) (the anonymous constant `const _: usize = 4`) an array length names: Nested { item: ItemKey(dddddddddddd), shown: \"N\" }\", Range { start: 68, end: 94 })";
        let links = chain_links(text, alloc);
        assert_eq!(links.len(), 3);
        assert!(links[0].starts_with("Nested { item: ItemKey(dddddddddddd)"), "{:?}", links[0]);
        assert!(links[1].starts_with("checking ItemKey(bbbbbbbbbbbb)"), "{:?}", links[1]);
        assert!(links[2].starts_with("ConstPath(\"<P>::LIMBS"), "{:?}", links[2]);
        let keys = key_tokens(text, alloc);
        assert_eq!(keys.as_slice(), &["ItemKey(aaaaaaaaaaaa)", "ItemKey(bbbbbbbbbbbb)", "ItemKey(cccccccccccc)", "ItemKey(dddddddddddd)"]);
        assert_eq!(last_range(text), Some((68, 94)));
        assert_eq!(chain_links("one refusal", alloc).as_slice(), &["one refusal"]);
    }

    /// A block keeps [`MOST_LINES`] lines and counts the rest; a line is flat and cut.
    #[test]
    fn census_why_block_is_bounded() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut block = WhyBlock::new_in(alloc);
        for i in 0..(MOST_LINES + 3) {
            block.line(format_args!("link {i}\nsecond half"));
        }
        assert_eq!(block.lines().len(), MOST_LINES);
        assert_eq!(block.more(), 3);
        assert_eq!(block.lines()[0].as_str(), "link 0 second half");
        let mut out = Covariant::new(String::new(), alloc);
        crate::must_ok(block.write_to(&mut TextWriter(&mut out, alloc), "    "), "a string takes every line");
        assert!(out.as_str().starts_with("    WHY\n      link 0 second half\n"));
        assert!(out.as_str().ends_with("      ... 3 more\n"));
        let long = flat_cut(&"x".repeat(MOST_CHARS + 10), MOST_CHARS, alloc);
        assert_eq!(long.len(), MOST_CHARS + 3);
    }

    /// The header's words: the path as written, its plain segments and the failing one.
    #[test]
    fn census_why_header_parts() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let why = "item ImplKey: Resolve(Path(PathError { module: ItemKey(0123456789ab), at: 1, why: NotFound }), Range { start: 5, end: 13 }); the header's path as written: `objc2::NSString<'a, T>`";
        let written = crate::must_some(written_path(why), "the written path");
        assert_eq!(written, "objc2::NSString<'a, T>");
        assert_eq!(plain_segments(written, alloc).as_slice(), &["objc2", "NSString"]);
        assert_eq!(failed_segment(why), Some(1));
        assert_eq!(plain_segments("AccountHandle<'_, '_>", alloc).as_slice(), &["AccountHandle"]);
        assert!(declares_named("#[derive(Debug)] pub struct NSString { x: u8 }", "NSString"));
        assert!(!declares_named("pub struct NSStringRef;", "NSString"));
        let (n, line) = crate::must_some(marked_line("fn eq(&self) -> bool {\n}", 16, 20, alloc), "in the text");
        assert_eq!((n, line.as_str()), (1, "fn eq(&self) -> [[bool]] {"));
    }
}
