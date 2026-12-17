//! A symbol-naming attribute's value written as a macro call: `#[link_name = concat!(prefix!(),
//! stringify!(f))]` (ring 0.17.14 src/prefixed.rs, on every item `prefixed_extern!` declares).
//!
//! The Reference, "Attributes", "Meta Item Attribute Syntax": "Expressions in meta items must
//! macro-expand to literal expressions, which must not include integer or float type suffixes."
//!
//! The lowering keeps each such value of a `link_name` or `export_name` as a [`ValueSite`]: the
//! item, the attribute, the module and the item's place in its module's textual sequence, and
//! the value's tokens (lexed from a file's text, or a range of the sealed tokens of the
//! expansion that wrote the item, so a `$crate` keeps its mark). Once the crate's names are
//! solved, [`value_rows`] expands every value AT THE ITEM'S PLACE:
//!
//! - A call's path is walked as a call written there would be ([`crate::names::path`] in the
//!   macro namespace): the item's module's `macro_rules!` cut at the item (a definition written
//!   after the item is not in its textual scope), its ancestors', the module's bindings, the
//!   `#[macro_use]` prelude, a dependency's exported macros (each read of a dependency a question
//!   of the crate's read list, `crate::asked`).
//! - A builtin that asks for its input's calls first (`concat!`) has each one expanded the same
//!   way, every result sealed by its call's key, and is entered again with the answers.
//! - A result that is again one call (`prefix!()` gives `concat!(core_name_and_version!(),
//!   "_")`) is expanded in turn, at most [`crate::resolve::EAGER_DEPTH`] calls deep, so a macro that writes itself
//!   is refused by name, never followed.
//! - The last form must be ONE string literal with no suffix: its value is the row's.
//!
//! Every refusal is a typed [`ValueWhy`] naming the macro it stopped at and the last form
//! reached; no value is guessed or read another way (rule 3). The rows live with the crate's
//! names (`CrateNames::values`), sorted by item and attribute: the native image's link table
//! (blaze-ladder front2 links.rs) reads them by item key and never expands a value again (rule
//! 77). Each row keeps what its value read (the macros' sources, `env!`'s variables).

#![blaze::sans_io]

use core::fmt::{self, Write as _};

use blaze_expand::origin_column::TextMark;
use blaze_expand::{
    Call, CallKind, CallSite, Delim, Eager, ExpandCx, ExpandError, Expanded, Failed, Inside, LexError, LitKind, NestedKind, ReadAnswer,
    ReadKind, StreamError, TokenKind, TokenStream, attr_literal, call_key, expand, lex, write_token, write_tokens,
};
use blaze_hash::{HashMap, HashSet};
use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_own::blaze_int::idx;
use blaze_own::cap::String;
use blaze_own::{Alloc, Bump};
use crate::guarded::{GuardedString, GuardedVec, guard};
use blaze_surface::{Binding, CallShape, CrateRootBuilder, CrateRootHead, Edition, Globs, MacroShapes, Namespace, RefusedWhy, ScopeBuilder};

use crate::asked::Question;
use crate::crate_scope::Dep;
use crate::names::{PathError, RootRead, ScopeRead, TraitEntry, VariantHit, Why, World, Written, variant_in};
use crate::nested_input::{CallTokens, NestedInputError};
use crate::resolve::{At, Built, CrateNames, definition_of, eager_limit};
use crate::task::{Loc, to_fn_macro_path_head};

/// One attribute value written as a macro call, as the lowering found it.
#[derive(Clone, Copy, Debug)]
pub struct ValueSite<'t> {
    /// The item the attribute is on.
    pub item: ItemKey,
    /// `"link_name"` or `"export_name"`.
    pub attr: &'static str,
    /// The module the item is declared in.
    pub module: ItemKey,
    /// Expansions already consumed by the fragment that wrote this attribute.
    pub depth: u32,
    /// The item's place: its fragment's owner (a module's key, or the key of the call whose
    /// expansion wrote it) and the last ordered entry's place before it there, as a body's
    /// place is kept (`BodySrc::place`); the names solve counts the module's textual sequence
    /// there (`Solved::cuts`).
    pub place: (ItemKey, u32),
    /// Where the item is, for a refusal's words and the host's `line!()`.
    pub loc: Loc,
    /// The file the item's text is written in (`CallSrc::written`).
    pub written: &'t str,
    /// The value as written (after the `=`, trimmed).
    pub value: &'t str,
    /// Where the value's tokens come from: the file's text, or the expansion's sealed tokens.
    pub tokens: CallTokens<'t>,
}

/// Recognize a macro path, bang and opening delimiter. Lowering and readers of
/// [`ValueRow`]s must agree even when a comment contains quotes or bangs.
/// [`one_call`] checks the complete invocation once the tokens are available.
pub fn is_call(expr: &str) -> bool {
    use crate::task::skip_attr_trivia;
    let expr = skip_attr_trivia(expr);
    let mut rest = expr.strip_prefix("::").unwrap_or(expr);
    loop {
        let start = skip_attr_trivia(rest);
        let dollar = start.strip_prefix('$');
        let segment = dollar.map_or(start, skip_attr_trivia);
        let end = segment.find(|c: char| c.is_whitespace() || matches!(c, '/' | ':' | '!')).unwrap_or(segment.len());
        let (word, tail) = segment.split_at(end);
        if (dollar.is_some() && word != "crate") || blaze_expand::meta_list_ident(word).is_none() {
            return false;
        }
        let tail = skip_attr_trivia(tail);
        if let Some(next) = tail.strip_prefix("::") {
            rest = next;
        } else {
            return tail.strip_prefix('!').map_or(false, |after| skip_attr_trivia(after).starts_with(['(', '[', '{']));
        }
    }
}

/// Why a value is no symbol.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ValueWhy<'a> {
    /// An active Windows raw-dylib declaration could not name a DLL.
    RawDylib(&'static str),
    /// The value's text did not lex.
    Tokens { lex: LexError },
    /// The value's tokens, a range of the expansion that wrote the item, did not copy.
    Input { error: StreamError },
    /// The value is written in an expansion, yet is no range of its tokens.
    Nested(NestedInputError),
    /// The names solve counted no textual scope at the item's place: where the value's macros
    /// are looked up is not known.
    NoCut,
    /// Two different values of one attribute on one item.
    TwoSites,
    /// The macro's path names nothing at the item's place (`why`: the walk's own reason).
    NotFound { mac: &'a str, why: PathError },
    /// The path names a definition whose source no crate read holds.
    NoSource { mac: &'a str },
    /// The definition did not build (`note`: the expansion note, as debug text).
    Definition { mac: &'a str, note: &'a str },
    Expand { mac: &'a str, error: ExpandError },
    /// The call expanded to an error (no rule matched, `env!` of a variable not set, ..).
    Failed { mac: &'a str, failed: Failed<'a> },
    /// A builtin asked for an input's macro definition (`macro_rules!`) to be expanded.
    NotACall { mac: &'a str },
    /// A builtin re-entered with its answers asked again.
    AskedAgain { mac: &'a str },
    /// The value is still a call at the crate or eager expansion limit.
    TooDeep { mac: &'a str },
    /// A call's input did not copy out of the stream it is written in.
    Stream { mac: &'a str, error: StreamError },
    /// The last form is no single string literal.
    NotAString,
    /// The string literal has a suffix (the Reference forbids it).
    Suffixed,
    /// The final token looked like a string but failed literal decoding.
    Literal(blaze_expand::AttrLiteralError<'a>),
}

impl fmt::Display for ValueWhy<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ValueWhy::RawDylib(why) => f.write_str(why),
            ValueWhy::Tokens { lex } => write!(f, "the value did not lex: {lex}"),
            ValueWhy::Input { error } => write!(f, "the value's tokens did not copy out of the expansion that wrote the item: {error}"),
            ValueWhy::Nested(error) => write!(f, "{error}"),
            ValueWhy::NoCut => f.write_str("the names solve counted no textual scope at the item's place"),
            ValueWhy::TwoSites => f.write_str("the attribute is given twice with different values"),
            ValueWhy::NotFound { mac, why: PathError { why: Why::NotFound, .. } } => write!(f, "cannot find macro `{mac}` in this scope"),
            ValueWhy::NotFound { mac, why } => write!(f, "the macro `{mac}`: {why}"),
            ValueWhy::NoSource { mac } => write!(f, "the macro `{mac}`: no crate read holds its source"),
            ValueWhy::Definition { mac, note } => write!(f, "the macro `{mac}`'s definition did not build: {note}"),
            ValueWhy::Expand { mac, error } => write!(f, "`{mac}!` did not expand: {error}"),
            ValueWhy::Failed { mac, failed } => write!(f, "`{mac}!` failed: {failed}"),
            ValueWhy::NotACall { mac } => write!(f, "`{mac}!` asked for a definition in its input to be expanded"),
            ValueWhy::AskedAgain { mac } => write!(f, "`{mac}!` asked for its input's calls again after their answers"),
            ValueWhy::TooDeep { mac } => write!(f, "`{mac}!` reached the attribute expansion recursion limit"),
            ValueWhy::Stream { mac, error } => write!(f, "the input of `{mac}!` did not copy: {error}"),
            ValueWhy::NotAString => f.write_str("the value expanded to no single string literal"),
            ValueWhy::Suffixed => f.write_str("the value's string literal has a suffix"),
            ValueWhy::Literal(error) => write!(f, "the value's string literal did not decode: {error}"),
        }
    }
}

/// A value refused: the item, the attribute, why, and the last form reached (the tokens being
/// expanded or read when it stopped, rendered).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ValueRefused<'a> {
    pub item: ItemKey,
    pub attr: &'static str,
    pub why: ValueWhy<'a>,
    pub form: &'a str,
}

impl fmt::Display for ValueRefused<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let ValueWhy::RawDylib(why) = self.why {
            return write!(f, "raw-dylib import `{}` on item {:x}: {why}", self.form, self.item);
        }
        write!(
            f,
            "#[{} = ..] on item {:x}: {} (the last form reached: `{}`; the Reference, \"Meta Item Attribute Syntax\": a value must macro-expand to a literal)",
            self.attr, self.item, self.why, self.form
        )
    }
}

/// What a value read: a macro's source (its digest, `crate::asked::macro_digest`), or a fact of
/// the host (an `env!` variable, as blaze-expand records it).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ValueRead<'a> {
    Macro { def: ItemKey, digest: ContentId },
    Host { kind: ReadKind, subject: &'a str, answer: ReadAnswer },
}

/// One attribute's value on one item: the string, or why there is none, and what it read, in
/// the order read, each once.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ValueRow<'a> {
    pub item: ItemKey,
    pub attr: &'static str,
    pub value: Result<&'a str, ValueRefused<'a>>,
    pub reads: &'a [ValueRead<'a>],
}

/// The row of `attr` on `item` among `rows` (sorted by item, then attribute, as
/// [`value_rows`] gives them).
pub fn row<'r, 'a>(rows: &'r [ValueRow<'a>], item: ItemKey, attr: &str) -> Option<&'r ValueRow<'a>> {
    rows.binary_search_by(|r| (r.item, r.attr).cmp(&(item, attr))).ok().map(|i| &rows[i])
}

/// The names kept in the value table, in byte order so the record and [`row`] sort alike.
/// `raw_dylib` is the enclosing extern block's DLL, independent of the imported symbol's name.
pub const ATTRS: [&str; 3] = ["export_name", "link_name", "raw_dylib"];

/// Read the active declaration selected by [`crate::task::item_attrs`]. Both module-level
/// and block-local declarations use this parser, including the verbatim filename rule.
pub fn raw_dylib_name<'a>(declaration: Result<&str, &'static str>, alloc: Bump<'a>) -> Result<&'a str, &'static str> {
    use crate::task::{SplitTop, attr_string, head};
    let mut name = None;
    let mut kind = false;
    let mut verbatim = None;
    for field in SplitTop::new(declaration?) {
        let value = attr_string(field.trim()).0.ok_or("expected a string literal in the link declaration")?;
        match head(field) {
            "kind" if !kind && value == "raw-dylib" => kind = true,
            "name" if name.is_none() => name = Some(value),
            "modifiers" if verbatim.is_none() => match value {
                "+verbatim" => verbatim = Some(true),
                "-verbatim" => verbatim = Some(false),
                _ => return Err("unsupported link modifiers"),
            },
            _ => return Err("unsupported or duplicate link option"),
        }
    }
    if !kind {
        return Err("missing raw-dylib kind");
    }
    let dll = name.ok_or("missing DLL name")?;
    if matches!(dll, "" | "." | "..") || dll.bytes().any(|b| matches!(b, b'!' | b'\\' | b'/' | b':' | 0)) {
        return Err("expected a DLL basename");
    }
    if verbatim == Some(true) || dll.get(dll.len().saturating_sub(4)..).is_some_and(|s| s.eq_ignore_ascii_case(".dll")) {
        return Ok(alloc.alloc_str(dll));
    }
    let mut filename = GuardedString::with_capacity_in(dll.len() + 4, alloc.alloc());
    filename.push_str(dll);
    filename.push_str(".dll");
    Ok(alloc.alloc_str(filename.as_str()))
}

/// A row's refusal as a reader gets it: the solve's own typed refusal, or the words the
/// crate's items record keeps of it (its `Display`, written once with the record).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RowRefusal<'a> {
    Typed(ValueRefused<'a>),
    Recorded(&'a str),
}

impl fmt::Display for RowRefusal<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RowRefusal::Typed(refused) => write!(f, "{refused}"),
            RowRefusal::Recorded(words) => f.write_str(words),
        }
    }
}

/// What one row answers: the value's string, or its refusal. The ONE answer to "the value of
/// this attribute on this item" for every reader (the link table's walk at the solve, the code
/// side over the solve or over the record: blaze-ladder front2 links.rs `symbol_of`).
pub type RowValue<'a> = Result<&'a str, RowRefusal<'a>>;

impl<'a> ValueRow<'a> {
    /// The row's answer.
    pub fn answer(&self) -> RowValue<'a> {
        self.value.map_err(RowRefusal::Typed)
    }
}

/// Every value site of crate `own` expanded at its item's place: one row per item and
/// attribute, sorted. `cuts` is the solve's count of each place's textual sequence
/// (`Solved::cuts`, sorted by place); `cx_of` the expansion host of a site (its file, its
/// module's path, the crate's environment).
pub(crate) fn value_rows<'a, C: ExpandCx>(
    own: &CrateNames<'a>,
    built: &Built<'_, 'a>,
    cuts: &[((ItemKey, u32), u32)],
    cx_of: &dyn Fn(&ValueSite<'a>) -> C,
    alloc: Bump<'a>,
) -> GuardedVec<'a, ValueRow<'a>> {
    let a = alloc.alloc();
    let mut sites = GuardedVec::from_slice_in(own.tables.values.as_slice(), a);
    sites.sort_unstable_by(|a, b| (a.item, a.attr, a.value).cmp(&(b.item, b.attr, b.value)));
    let mut rows: GuardedVec<'a, ValueRow<'a>> = GuardedVec::with_capacity_in(sites.len(), a);
    let mut i = 0;
    while i < sites.len() {
        let site = sites[i];
        let mut end = i + 1;
        let mut two = false;
        while end < sites.len() && (sites[end].item, sites[end].attr) == (site.item, site.attr) {
            two |= sites[end].value != site.value;
            end += 1;
        }
        let row = if two {
            let why = ValueRefused { item: site.item, attr: site.attr, why: ValueWhy::TwoSites, form: site.value };
            ValueRow { item: site.item, attr: site.attr, value: Err(why), reads: &[] }
        } else {
            value_of(own, built, cuts, &cx_of(&site), site, alloc)
        };
        rows.push(row);
        i = end;
    }
    if own.cfg.eval("windows") == Some(true) {
        let before = rows.len();
        raw_dylib_rows(own, &mut rows, alloc);
        if rows.len() != before {
            rows.sort_unstable_by(|a, b| (a.item, a.attr).cmp(&(b.item, b.attr)));
        }
    }
    rows
}

type BlockDlls<'a> = HashMap<(At, blaze_surface::ItemIndex), Result<Option<&'a str>, &'static str>, Alloc<'a>>;

/// Only active items are in the text table. Resolve a macro's enclosing block through
/// its call sites, and parse each block's cfg-selected attributes once, even for large
/// system bindings with hundreds of declarations.
fn raw_dylib_rows<'a>(own: &CrateNames<'a>, rows: &mut GuardedVec<'a, ValueRow<'a>>, alloc: Bump<'a>) {
    let mut blocks = BlockDlls::new_in(alloc.alloc());
    for (&item, (text, at)) in own.tables.texts.iter() {
        let attr = "raw_dylib";
        let value = match raw_dylib_of(own, *at, text, &mut blocks, alloc) {
            Ok(None) => continue,
            Ok(Some(dll)) => Ok(dll),
            Err(why) => Err(ValueRefused { item, attr, why: ValueWhy::RawDylib(why), form: text.name.unwrap_or("<unnamed>") }),
        };
        rows.push(ValueRow { item, attr, value, reads: &[] });
    }
}

fn raw_dylib_of<'a>(
    own: &CrateNames<'a>,
    at: At,
    text: &crate::task::ItemText<'a>,
    blocks: &mut BlockDlls<'a>,
    alloc: Bump<'a>,
) -> Result<Option<&'a str>, &'static str> {
    use blaze_surface::ItemDetail;
    let (_, outline) = own.outline_at(at).ok_or("missing declaration outline")?;
    if !matches!(outline.item(text.item).detail, ItemDetail::Fn { .. } | ItemDetail::Static { .. }) {
        return Ok(None);
    }
    let Some(site) = own.foreign_block_site(at, text.item)? else { return Ok(None) };
    if let Some(&answer) = blocks.get(&site) {
        return answer;
    }
    let (whole, tree) = own.outline_at(site.0).ok_or("missing extern block outline")?;
    let attrs = crate::task::item_attrs(&own.cfg, tree, tree.item(site.1), whole, alloc.alloc());
    let answer = match attrs.raw_dylib {
        Some(decl) if attrs.cfg_ok => raw_dylib_name(decl, alloc).map(Some),
        _ => Ok(None),
    };
    blocks.insert(site, answer);
    answer
}

/// One site's row.
fn value_of<'a, C: ExpandCx>(own: &CrateNames<'a>, built: &Built<'_, 'a>, cuts: &[((ItemKey, u32), u32)], cx: &C, site: ValueSite<'a>, alloc: Bump<'a>) -> ValueRow<'a> {
    let cut = cuts.binary_search_by_key(&site.place, |c| c.0).ok().map(|i| cuts[i].1);
    let Some(cut) = cut.filter(|&len| own.done.get(&site.module).map_or(false, |m| idx(len) <= m.scope.0.textual.len())) else {
        let why = ValueRefused { item: site.item, attr: site.attr, why: ValueWhy::NoCut, form: site.value };
        return ValueRow { item: site.item, attr: site.attr, value: Err(why), reads: &[] };
    };
    let mut driver = Driver {
        world: ValueWorld { own, built, module: site.module, cut, alloc: alloc.alloc() },
        bump: alloc,
        cx,
        edition: own.edition,
        limit: eager_limit(own.root_attrs.recursion_limit, site.depth),
        item: site.item,
        attr: site.attr,
        reads: GuardedVec::new_in(alloc.alloc()),
        seen: HashSet::new_in(alloc.alloc()),
        form: site.value,
    };
    let value = driver.value(site);
    let reads: &'a [ValueRead<'a>] = alloc.alloc_slice_copy(&driver.reads);
    ValueRow { item: site.item, attr: site.attr, value, reads }
}

/// `text` kept as long as `alloc`.
fn keep<'a>(text: &str, alloc: Bump<'a>) -> &'a str {
    alloc.alloc_str(text)
}

// ---------------------------------------------------------------------------------------------
// The names at the item's place.

/// The crate's finished names and the crates it reads, as a call written at the site reads
/// them: the site's module's textual sequence is cut at the item.
struct ValueWorld<'q, 'r, 'a> {
    own: &'q CrateNames<'a>,
    built: &'q Built<'r, 'a>,
    /// The site's module, and the length of its textual sequence at the item.
    module: ItemKey,
    cut: u32,
    alloc: Alloc<'q>,
}

/// Walk a type in the same finished scopes as an attribute call. Type paths never
/// consult the textual macro sequence. Only their reads survive the scratch frame.
pub(crate) fn type_path<'a>(
    own: &CrateNames<'a>,
    built: &Built<'_, 'a>,
    module: ItemKey,
    path: Written<'_, &'a str>,
    alloc: Alloc<'_>,
) -> Result<crate::names::Resolved, PathError> {
    let world = ValueWorld { own, built, module, cut: 0, alloc };
    crate::names::path(&world, module, Namespace::Types, path, alloc)
}

/// A nested glob can supply a shadowed name through several modules or a cycle.
/// Use the resolver's fixed point and keep the same dependency read tracking.
pub(crate) fn glob_binding<'a>(
    own: &CrateNames<'a>,
    built: &Built<'_, 'a>,
    source: blaze_surface::Def,
    ns: Namespace,
    name: &'a str,
    alloc: Alloc<'_>,
    scratch: &mut blaze_surface::ThroughScratch<'_>,
) -> Result<Option<blaze_surface::Passed>, Why> {
    let world = ValueWorld { own, built, module: source.key, cut: 0, alloc };
    crate::names::in_source(&world, source, ns, name, scratch)
}

impl<'a> ValueWorld<'_, '_, 'a> {
    fn own(&self, key: ItemKey) -> bool {
        key.crate_prefix() == self.own.key.prefix()
    }

    /// A dependency's root, its read noted (`Question::krate`: the crate's facts).
    fn dep_root(&self, dep: Dep<'a>) -> ValueRoot<'_, 'a> {
        self.built.ask(|| Question::krate(dep, self.alloc));
        // The walk reads a dependency's root only for `$crate` (its root module) and its
        // exported macros: the head's other facts are the crate's own walk's, never read here.
        let head = CrateRootHead {
            krate: dep.key(),
            root_module: dep.root(),
            root_file: ContentId([0; 32]),
            edition: dep.edition(),
            no_std: false,
            no_core: false,
            arbitrary_ints: false,
            recursion_limit: u32::from(crate::RECURSION_LIMIT),
            prelude: None,
        };
        ValueRoot::Dep { head }
    }
}

/// A module's scope as [`ValueWorld`] reads it.
#[derive(Clone, Copy)]
enum ValueScope<'w, 'a> {
    /// A module of the crate; `cut`: the site's module, its textual sequence cut at the item.
    Own { scope: &'w ScopeBuilder<'a, &'a str>, cut: Option<u32> },
    /// A module of a dependency: each name its whole answer there ([`Built::lookup`], its own
    /// binding then its globs), noted as a question of the read list.
    Dep { built: &'w Built<'w, 'a>, module: ItemKey, alloc: Alloc<'w> },
}

/// A crate's root as [`ValueWorld`] reads it.
#[derive(Clone, Copy)]
enum ValueRoot<'w, 'a> {
    Own(&'w CrateRootBuilder<'a, &'a str>),
    Dep { head: CrateRootHead },
}

/// `name` in `ns` of a dependency's `module`, its answer noted.
pub(crate) fn dep_lookup<'a>(built: &Built<'_, 'a>, module: ItemKey, ns: Namespace, name: &'a str, alloc: Alloc<'_>) -> Result<Option<Binding>, Why> {
    let mut scratch = blaze_surface::ThroughScratch::new_in(alloc);
    let tracked = built.lookup_tracked_in(module, ns, name, &mut scratch);
    built.ask(|| tracked.question(module, ns, name));
    tracked.binding().map_err(|error| error.why(module))
}

impl<'w, 'a> ScopeRead<'w, &'a str> for ValueScope<'w, 'a> {
    fn get(self, ns: Namespace, name: &'a str) -> Result<Option<Binding>, Why> {
        match self {
            ValueScope::Own { scope, .. } => <&'w ScopeBuilder<'a, &'a str> as ScopeRead<'w, &'a str>>::get(scope, ns, name),
            ValueScope::Dep { built, module, alloc } => dep_lookup(built, module, ns, name, alloc),
        }
    }

    fn globs(self) -> Globs<'w> {
        match self {
            ValueScope::Own { scope, .. } => <&'w ScopeBuilder<'a, &'a str> as ScopeRead<'w, &'a str>>::globs(scope),
            // A dependency's globs are in its lookup's answer.
            ValueScope::Dep { .. } => Globs::of(&[]),
        }
    }

    fn refused(self) -> Option<(ItemKey, RefusedWhy)> {
        match self {
            ValueScope::Own { scope, .. } => <&'w ScopeBuilder<'a, &'a str> as ScopeRead<'w, &'a str>>::refused(scope),
            ValueScope::Dep { .. } => None,
        }
    }

    fn textual(self, child: Option<ItemKey>, name: &'a str) -> Option<(ItemKey, MacroShapes)> {
        match (self, child) {
            // The site's own module: the definitions before the item (the Reference, "Macros
            // By Example", "Textual scope": a `macro_rules!` is in scope after it is defined).
            (ValueScope::Own { scope, cut: Some(cut) }, None) => {
                scope.textual_prefix(cut, name).flatten()
            }
            (ValueScope::Own { scope, .. }, child) => <&'w ScopeBuilder<'a, &'a str> as ScopeRead<'w, &'a str>>::textual(scope, child, name),
            // A walk never enters a dependency's textual scope.
            (ValueScope::Dep { .. }, _) => None,
        }
    }

    fn textual_prefix(self, len: u32, name: &'a str) -> Option<Option<(ItemKey, MacroShapes)>> {
        match self {
            ValueScope::Own { scope, cut } => {
                if cut.map_or(false, |limit| len > limit) {
                    return None;
                }
                scope.textual_prefix(len, name)
            }
            ValueScope::Dep { .. } => None,
        }
    }

    fn marked(self, child: ItemKey) -> bool {
        match self {
            ValueScope::Own { scope, .. } => <&'w ScopeBuilder<'a, &'a str> as ScopeRead<'w, &'a str>>::marked(scope, child),
            ValueScope::Dep { .. } => false,
        }
    }

    fn each_trait(self, each: &mut dyn FnMut(TraitEntry<'w>)) {
        if let ValueScope::Own { scope, .. } = self {
            <&'w ScopeBuilder<'a, &'a str> as ScopeRead<'w, &'a str>>::each_trait(scope, each);
        }
    }
}

impl<'w, 'a> RootRead<&'a str> for ValueRoot<'w, 'a> {
    fn head(self) -> CrateRootHead {
        match self {
            ValueRoot::Own(root) => <&'w CrateRootBuilder<'a, &'a str> as RootRead<&'a str>>::head(root),
            ValueRoot::Dep { head } => head,
        }
    }

    fn extern_crate(self, name: &'a str) -> Option<ItemKey> {
        match self {
            ValueRoot::Own(root) => <&'w CrateRootBuilder<'a, &'a str> as RootRead<&'a str>>::extern_crate(root, name),
            ValueRoot::Dep { .. } => None,
        }
    }

    fn macro_use_len(self) -> usize {
        match self {
            ValueRoot::Own(root) => <&'w CrateRootBuilder<'a, &'a str> as RootRead<&'a str>>::macro_use_len(root),
            ValueRoot::Dep { .. } => 0,
        }
    }

    fn macro_use(self, i: usize, name: &'a str) -> Option<(ItemKey, bool)> {
        match self {
            ValueRoot::Own(root) => <&'w CrateRootBuilder<'a, &'a str> as RootRead<&'a str>>::macro_use(root, i, name),
            ValueRoot::Dep { .. } => None,
        }
    }

    /// Only the local root has a separate index. Dependency exports are ordinary
    /// root bindings, read once by the fallible `in_source` step immediately after this.
    fn macro_export(self, name: &'a str) -> Option<(ItemKey, MacroShapes)> {
        match self {
            ValueRoot::Own(root) => <&'w CrateRootBuilder<'a, &'a str> as RootRead<&'a str>>::macro_export(root, name),
            ValueRoot::Dep { .. } => None,
        }
    }
}

impl<'q, 'r, 'a> World<&'a str> for ValueWorld<'q, 'r, 'a> {
    type Scope<'w>
        = ValueScope<'w, 'a>
    where
        Self: 'w;
    type Root<'w>
        = ValueRoot<'w, 'a>
    where
        Self: 'w;

    fn scope(&self, module: ItemKey) -> Option<ValueScope<'_, 'a>> {
        if self.own(module) {
            let scope = &self.own.done.get(&module)?.scope.0;
            return Some(ValueScope::Own { scope, cut: (module == self.module).then_some(self.cut) });
        }
        self.built.of(module)?.scope(module)?;
        Some(ValueScope::Dep { built: self.built, module, alloc: self.alloc })
    }

    fn chain(&self, module: ItemKey) -> Option<&[ItemKey]> {
        if self.own(module) {
            return self.own.chains.get(&module).map(|c| c.as_slice());
        }
        self.built.of(module)?.chain(module)
    }

    fn root_of(&self, key: ItemKey) -> Option<ValueRoot<'_, 'a>> {
        if self.own(key) {
            return Some(ValueRoot::Own(&self.own.crate_root.0));
        }
        let dep = self.built.of(key)?;
        Some(self.dep_root(dep))
    }

    fn root(&self, krate: CrateItemKey) -> Option<ValueRoot<'_, 'a>> {
        if krate == self.own.key {
            return Some(ValueRoot::Own(&self.own.crate_root.0));
        }
        let at = *self.built.by_prefix.get(&krate.prefix())?;
        let dep = self.built.crates.get(at).copied().flatten().filter(|d| d.key() == krate)?;
        Some(self.dep_root(dep))
    }

    fn variant(&self, owner: ItemKey, name: &'a str) -> Option<Option<VariantHit>> {
        if self.own(owner) {
            return Some(variant_in(self.own.tables.enums.get(&owner)?.as_slice(), name));
        }
        // Enum walks bypass ScopeRead::get. Record both parts of the hit:
        // its key in Types and whether its constructor exists in Values.
        // A unit variant becoming a record variant changes only the latter.
        for ns in [Namespace::Types, Namespace::Values] {
            self.built.ask(|| {
                let found = self.built.lookup(owner, ns, name, self.alloc);
                Question::lookup(owner, ns, name, found)
            });
        }
        Some(self.built.of(owner)?.enum_of(owner)?.find(name))
    }

    fn no_implicit_prelude(&self, module: ItemKey) -> bool {
        let Some(chain) = self.own.chains.get(&module) else { return false };
        chain.iter().any(|m| self.own.info(*m).map_or(false, |info| info.no_implicit_prelude))
    }

    fn anonymous(&self, module: ItemKey) -> bool {
        self.own(module) && self.own.anonymous(module)
    }
}

// ---------------------------------------------------------------------------------------------
// The expansion.

/// A call in a stream, by token index: its path `path.0..path.1` (before the `!`), its group
/// `open..=close`.
#[derive(Clone, Copy)]
struct CallAt {
    path: (usize, usize),
    open: usize,
    close: usize,
}

/// One site's expansion: its world, its host, and what it read so far.
struct Driver<'q, 'r, 'a, C> {
    world: ValueWorld<'q, 'r, 'a>,
    bump: Bump<'a>,
    cx: &'q C,
    /// The crate's edition: the site's tokens' and its calls'.
    edition: Edition,
    limit: usize,
    item: ItemKey,
    attr: &'static str,
    reads: GuardedVec<'a, ValueRead<'a>>,
    seen: HashSet<ValueRead<'a>, Alloc<'a>>,
    /// The last form reached, rendered.
    form: &'a str,
}

/// `lo..hi` of `stream` without the invisible groups around all of it.
fn peeled(stream: &TokenStream<'_>, mut lo: usize, mut hi: usize) -> (usize, usize) {
    let tokens = stream.tokens();
    while hi >= lo + 2 && tokens[lo].kind == TokenKind::Open(Delim::Invisible) && stream.close_of(lo) == Some(hi - 1) {
        lo += 1;
        hi -= 1;
    }
    (lo, hi)
}

fn is_punct(stream: &TokenStream<'_>, at: usize, c: char) -> bool {
    matches!(stream.tokens().get(at).map(|t| t.kind), Some(TokenKind::Punct { char, .. }) if char == c)
}

fn is_colons(stream: &TokenStream<'_>, at: usize) -> bool {
    is_punct(stream, at, ':') && is_punct(stream, at + 1, ':')
}

/// The stream as ONE function-like call `path!(..)` (any delimiter; the path's segments words
/// or `$crate`, joined by `::`, a leading `::` allowed), or `None`.
fn one_call(stream: &TokenStream<'_>) -> Option<CallAt> {
    let (lo, hi) = peeled(stream, 0, stream.len());
    let tokens = stream.tokens();
    let mut i = lo;
    if is_colons(stream, i) {
        i += 2;
    }
    loop {
        match (stream.dollar_crate_len(i), tokens.get(i).map(|t| t.kind)) {
            (Some(n), _) => i += n,
            (None, Some(TokenKind::Ident { .. })) => i += 1,
            (None, Some(TokenKind::Punct { .. } | TokenKind::Literal { .. } | TokenKind::Open(_) | TokenKind::Close(_)) | None) => return None,
        }
        if is_colons(stream, i) {
            i += 2;
        } else {
            break;
        }
    }
    let path = (lo, i);
    if !is_punct(stream, i, '!') {
        return None;
    }
    let open = i + 1;
    if !crate::nested_input::visible_open(stream, open) {
        return None;
    }
    let close = stream.close_of(open)?;
    (close + 1 == hi).then_some(CallAt { path, open, close })
}

impl<'q, 'r, 'a, C: ExpandCx> Driver<'q, 'r, 'a, C> {
    fn alloc(&self) -> Alloc<'a> {
        self.bump.alloc()
    }

    fn refused(&self, why: ValueWhy<'a>) -> ValueRefused<'a> {
        ValueRefused { item: self.item, attr: self.attr, why, form: self.form }
    }

    /// The last form reached is `stream`.
    fn reached(&mut self, stream: &TokenStream<'_>) {
        let mut text = guard(String::new(), self.alloc());
        with alloc = self.alloc() { write_tokens(stream, &mut text.0); }
        self.form = self.bump.alloc_str(text.0.as_str());
    }

    /// The site's value.
    fn value(&mut self, site: ValueSite<'a>) -> Result<&'a str, ValueRefused<'a>> {
        let alloc = self.alloc();
        let stream = match site.tokens {
            CallTokens::Text => lex(site.value, self.edition, alloc).map_err(|lex| self.refused(ValueWhy::Tokens { lex }))?,
            CallTokens::Expansion(tokens) => tokens.copy_in(alloc).map_err(|error| self.refused(ValueWhy::Input { error }))?,
            CallTokens::Refused(error) => return Err(self.refused(ValueWhy::Nested(error))),
        };
        let stream = self.reduce(stream, 0)?;
        self.literal(&stream)
    }

    /// `stream` expanded while it is one call: the call's expansion, and its expansion's, at
    /// most [`crate::resolve::EAGER_DEPTH`] deep counted from `depth`.
    fn reduce(&mut self, mut stream: TokenStream<'a>, mut depth: usize) -> Result<TokenStream<'a>, ValueRefused<'a>> {
        while let Some(at) = one_call(&stream) {
            stream = self.expand_one(&stream, at, depth)?;
            depth += 1;
        }
        Ok(stream)
    }

    /// The value of the last form: one string literal, no suffix, its escapes read.
    fn literal(&mut self, stream: &TokenStream<'a>) -> Result<&'a str, ValueRefused<'a>> {
        self.reached(stream);
        let (lo, hi) = peeled(stream, 0, stream.len());
        if hi != lo + 1 {
            return Err(self.refused(ValueWhy::NotAString));
        }
        let token = stream.tokens()[lo];
        match token.kind {
            TokenKind::Literal {
                kind: LitKind::Str | LitKind::StrRaw(_) | LitKind::DocStrRaw(_),
                suffix_len: 0,
                ..
            } => {
                let mut text = guard(String::new(), self.alloc());
                with alloc = self.alloc() { write_token(stream, &token, &mut text.0); }
                attr_literal(text.0.as_str(), self.edition, self.bump).map_err(|error| self.refused(ValueWhy::Literal(error)))
            }
            TokenKind::Literal {
                kind: LitKind::Str | LitKind::StrRaw(_) | LitKind::DocStrRaw(_),
                ..
            } => Err(self.refused(ValueWhy::Suffixed)),
            TokenKind::Literal {
                kind: LitKind::Byte | LitKind::Char | LitKind::Integer | LitKind::Float | LitKind::ByteStr
                    | LitKind::ByteStrRaw(_) | LitKind::CStr | LitKind::CStrRaw(_) | LitKind::Err,
                ..
            }
            | TokenKind::Ident { .. } | TokenKind::Punct { .. } | TokenKind::Open(_) | TokenKind::Close(_) => {
                Err(self.refused(ValueWhy::NotAString))
            }
        }
    }

    /// The path of the call at `at` as segments in `'a` (`$crate` as one), whether it starts
    /// with `::`, and its first identifier token's mark (what `$crate` and `local_inner_macros`
    /// resolve by).
    fn segments(&self, stream: &TokenStream<'_>, at: CallAt) -> (GuardedVec<'a, &'a str>, bool, Option<TextMark>) {
        let alloc = self.alloc();
        let (start, end) = at.path;
        let mut segments: GuardedVec<'a, &'a str> = GuardedVec::new_in(alloc);
        let abs = is_colons(stream, start);
        let first = stream
            .tokens()
            .get(start..end)
            .and_then(|s| s.iter().find(|t| matches!(t.kind, TokenKind::Ident { .. })))
            .and_then(|t| stream.non_transparent_mark(t.ctx))
            .map(TextMark::of);
        let mut i = start;
        while i < end {
            if let Some(n) = stream.dollar_crate_len(i) {
                segments.push("$crate");
                i += n;
                continue;
            }
            if let Some(TokenKind::Ident { .. }) = stream.tokens().get(i).map(|t| t.kind) {
                segments.push(keep(stream.text_at(i), self.bump));
            }
            i += 1;
        }
        (segments, abs, first)
    }

    /// The call at `at` of `stream`, expanded at the site: its path walked in the macro
    /// namespace, its definition built, its input's calls answered first when it asks
    /// (`concat!`), its result sealed by its call's key.
    fn expand_one(&mut self, stream: &TokenStream<'a>, at: CallAt, depth: usize) -> Result<TokenStream<'a>, ValueRefused<'a>> {
        struct Frame<'a> {
            mac: &'a str,
            definition: blaze_expand::MacroDefinition<'a>,
            args: TokenStream<'a>,
            site: CallSite,
            depth: usize,
            nested: blaze_expand::GuardedVec<'a, blaze_expand::NestedCall>,
            next_idx: usize,
            answers: GuardedVec<'a, TokenStream<'a>>,
            reduce_depth: usize,
        }
        let alloc = self.alloc();
        let mut stack: GuardedVec<'a, Frame<'a>> = GuardedVec::new_in(alloc);
        let mut cur_owned: Option<TokenStream<'a>> = None;
        let mut cur_at = at;
        let mut cur_depth = depth;
        loop {
            let cur_stream = cur_owned.as_ref().unwrap_or(stream);
            self.reached(cur_stream);
            let (segments, abs, first) = self.segments(cur_stream, cur_at);
            let mac: &'a str = segments.last().copied().unwrap_or("");
            if cur_depth >= self.limit {
                return Err(self.refused(ValueWhy::TooDeep { mac }));
            }
            let own = self.world.own;
            let (kind, skip) = to_fn_macro_path_head(abs, &segments, first, own.key);
            let written = Written { kind, segments: segments.get(skip..).ok_or_else(|| self.refused(ValueWhy::NotACall { mac }))? };
            let module = self.world.module;
            let resolved = crate::names::path(&self.world, module, Namespace::Macros, written, alloc).map_err(|why| self.refused(ValueWhy::NotFound { mac, why }))?;
            let Some(def) = resolved.whole(written.segments.len()) else {
                let why = PathError { module, at: resolved.consumed, why: Why::NotAModule };
                return Err(self.refused(ValueWhy::NotFound { mac, why }));
            };
            // The source, from the crate's tables or the dependency that defines it (asked).
            let (src, krate, runner, edition, digest) = match own.tables.macros.get(&def.key) {
                Some(src) => (Some(*src), own.key, own.proc_key, own.edition, None),
                None => match self.world.built.of(def.key) {
                    Some(dep) => {
                        let src = dep.macro_of(def.key);
                        let digest = self.world.built.asked.map(|asked| asked.ask_macro(def.key, src));
                        (src, dep.key(), dep.proc_key(), dep.edition(), digest)
                    }
                    None => (None, own.key, None, own.edition, None),
                },
            };
            let Some(src) = src else { return Err(self.refused(ValueWhy::NoSource { mac })) };
            let digest = digest.unwrap_or_else(|| crate::asked::macro_digest(Some(src)));
            self.read(ValueRead::Macro { def: def.key, digest });
            let definition = match definition_of(src, krate, runner, edition, CallShape::FnLike, alloc) {
                Ok(definition) => definition.with_library_macro(self.cx.allows_library_macros(krate)),
                Err(note) => {
                    let mut text = GuardedString::new_in(alloc);
                    write!(text, "{note:?}").map_err(|fmt::Error| self.refused(ValueWhy::Definition { mac, note: "definition diagnostic formatting failed" }))?;
                    let note: &'a str = self.bump.alloc_str(&text);
                    return Err(self.refused(ValueWhy::Definition { mac, note }));
                }
            };
            let mut args = cur_stream.copy_in(cur_at.open + 1..cur_at.close, alloc).map_err(|error| self.refused(ValueWhy::Stream { mac, error }))?;
            let site = CallSite::from_path(cur_stream, cur_at.path.0..cur_at.path.1, &mut args, self.edition)
                .map_err(|error| self.refused(ValueWhy::Stream { mac, error }))?;
            let call = Call { kind: CallKind::FnLike { args: &args }, site, eager: Eager { inside: Inside::EagerInput, answers: &[] } };
            let failed = |error| ValueWhy::Expand { mac, error };
            let (mut expansion, mut key, mut finished_mac) = match expand(&definition, &call, self.cx, alloc).map_err(|error| self.refused(failed(error)))? {
                Expanded::Expansion(expansion) => (expansion, call_key(&definition, &call).0, mac),
                Expanded::NeedsExpanded(nested) => {
                    // Each call in the input, expanded at the site in written order (and its
                    // result while it is one call), then the builtin entered again with them.
                    if let Some(first_inner) = nested.first() {
                        let (one, next_at) = self.nested_call(&args, first_inner, mac)?;
                        let answers = GuardedVec::with_capacity_in(nested.len(), alloc);
                        stack.push(Frame {
                            mac,
                            definition,
                            args,
                            site,
                            depth: cur_depth,
                            nested,
                            next_idx: 0,
                            answers,
                            reduce_depth: cur_depth + 2,
                        });
                        cur_owned = Some(one);
                        cur_at = next_at;
                        cur_depth += 1;
                        continue;
                    }
                    let again = Call { kind: CallKind::FnLike { args: &args }, site, eager: Eager { inside: Inside::EagerInput, answers: &[] } };
                    match expand(&definition, &again, self.cx, alloc).map_err(|error| self.refused(failed(error)))? {
                        Expanded::Expansion(expansion) => (expansion, call_key(&definition, &again).0, mac),
                        Expanded::NeedsExpanded(_) => return Err(self.refused(ValueWhy::AskedAgain { mac })),
                    }
                }
            };
            loop {
                if let Some(failed) = Failed::of(&expansion, self.bump) {
                    return Err(self.refused(ValueWhy::Failed { mac: finished_mac, failed }));
                }
                for read in expansion.reads.list() {
                    let subject = keep(expansion.reads.subject(read), self.bump);
                    self.read(ValueRead::Host { kind: read.kind, subject, answer: read.answer });
                }
                let mut tokens = expansion.tokens;
                tokens.seal(key);
                let Some(top) = stack.last_mut() else {
                    return Ok(tokens);
                };
                if let Some(next_at) = one_call(&tokens) {
                    cur_owned = Some(tokens);
                    cur_at = next_at;
                    cur_depth = top.reduce_depth;
                    top.reduce_depth += 1;
                    break;
                }
                top.answers.push(tokens);
                top.next_idx += 1;
                if let Some(inner) = top.nested.get(top.next_idx) {
                    let (one, next_at) = self.nested_call(&top.args, inner, top.mac)?;
                    cur_owned = Some(one);
                    cur_at = next_at;
                    cur_depth = top.depth + 1;
                    top.reduce_depth = top.depth + 2;
                    break;
                }
                let Some(frame) = stack.pop() else {
                    return Err(self.refused(ValueWhy::AskedAgain { mac: finished_mac }));
                };
                let mut refs: GuardedVec<'_, &TokenStream<'_>> = GuardedVec::with_capacity_in(frame.answers.len(), alloc);
                refs.extend(frame.answers.iter());
                let again = Call { kind: CallKind::FnLike { args: &frame.args }, site: frame.site, eager: Eager { inside: Inside::EagerInput, answers: &refs } };
                let mac = frame.mac;
                let failed = |error| ValueWhy::Expand { mac, error };
                let (exp, k) = match expand(&frame.definition, &again, self.cx, alloc).map_err(|error| self.refused(failed(error)))? {
                    Expanded::Expansion(expansion) => (expansion, call_key(&frame.definition, &again).0),
                    Expanded::NeedsExpanded(_) => return Err(self.refused(ValueWhy::AskedAgain { mac })),
                };
                expansion = exp;
                key = k;
                finished_mac = mac;
            }
        }
    }

    /// Check the enclosing token range before copying by index or rebasing the nested call.
    fn nested_call(
        &self, args: &TokenStream<'a>, inner: &blaze_expand::NestedCall, mac: &'a str,
    ) -> Result<(TokenStream<'a>, CallAt), ValueRefused<'a>> {
        if inner.kind != NestedKind::FnLike {
            return Err(self.refused(ValueWhy::NotACall { mac }));
        }
        let path = inner.path.to_usize();
        let group = inner.args.to_usize();
        if path.start >= path.end || path.end > group.start || group.end > args.len()
            || group.end.saturating_sub(group.start) < 2 {
            return Err(self.refused(ValueWhy::Nested(NestedInputError::TooLarge)));
        }
        let one = args.copy_in(path.start..group.end, self.alloc())
            .map_err(|error| self.refused(ValueWhy::Stream { mac, error }))?;
        let at = CallAt { path: (0, path.end - path.start), open: group.start - path.start, close: group.end - 1 - path.start };
        Ok((one, at))
    }

    /// `read` noted once, in the order first read.
    fn read(&mut self, read: ValueRead<'a>) {
        if self.seen.insert(read) {
            self.reads.push(read);
        }
    }
}

#[cfg(test)]
mod tests {
    use blaze_expand::seen::SeenRoot;
    use blaze_unit_graph::{Implicit, Prelude, StdIs};

    use super::*;
    use crate::crate_env::{CrateEnv, EnvFacts};
    use crate::graph::Sysroot;
    use crate::resolve::{CrateInput, SourceTexts, resolve_crates};
    use crate::task::Serial;

    const ROOT: &str = "/ring/src/lib.rs";

    #[test]
    fn lowering_and_symbol_readers_agree_on_calls() {
        for (expr, call) in [
            (r#"/* ! */ "plain""#, false),
            (r##"r#"a!b"#"##, false),
            (r#"/* " */ ::m::r#name /* " */ ! { "symbol" }"#, true),
            ("$ crate :: prefix ! // comment\n []", true),
            ("!false", false),
        ] {
            assert_eq!(is_call(expr), call, "{expr}");
            let attr = std::format!("/* lead */ link_name /* = */ = {expr}");
            assert_eq!(crate::task::attr_string(&attr).1.is_some(), call, "{expr}");
        }
        assert_eq!(crate::task::attr_string(r#"path = /* ! */ "a.rs""#).0, Some("a.rs"));
        assert_eq!(crate::task::attr_string(r#"path = f("a.rs")"#), (None, None));
    }

    /// One crate, `ring`, its root `text`, its package at `version`.
    struct OneCrate {
        text: &'static str,
        env: CrateEnv<'static>,
    }

    impl SourceTexts<'static> for OneCrate {
        fn read(&self, krate: usize, path: &str) -> Option<&'static str> {
            (krate == 0 && path == ROOT).then_some(self.text)
        }

        fn crate_env(&self, krate: usize) -> Option<&CrateEnv<'static>> {
            (krate == 0).then_some(&self.env)
        }
    }

    /// Solve the source fragments in order as crate `ring` of package version `version`.
    fn solved(parts: &[&str], version: &'static str) -> &'static CrateNames<'static> {
        solved_cfg(parts, version, &[])
    }

    fn solved_cfg(parts: &[&str], version: &'static str, cfg: &'static [(&'static str, Option<&'static str>)]) -> &'static CrateNames<'static> {
        let bump = crate::tests::SyncFrame::leaked();
        let arena = blaze_own::Arena::of(bump);
        let source = arena.put_str(&parts.concat());
        let alloc: Alloc<'static> = bump.alloc();
        let facts = EnvFacts {
            crate_name: "ring",
            package: Some(("ring", version)),
            bin: None,
            seen: SeenRoot::Package,
            read_folder: "/ring/",
            build_script: false,
            #[cfg(feature = "build-script")]
            script: None,
            test_or_bench: false,
            bin_exes: crate::crate_env::BinNames::NONE,
            meta: None,
        };
        let sources = OneCrate { text: source, env: CrateEnv::of(facts, alloc).unwrap_or_else(|e| panic!("the crate's environment: {e:?}")) };
        let input = CrateInput {
            name: "ring",
            key: CrateItemKey(ContentId::of("blaze-scope attr_values test crate", b"ring")),
            edition: Edition::E2021,
            implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
            root: ROOT,
            shown_from: "/ring/",
            features: &[],
            deps: &[],
            cfg,
            #[cfg(feature = "build-script")]
            script: None,
        };
        let names = resolve_crates(&[input], Sysroot::default(), &sources, &Serial, bump).unwrap_or_else(|e| panic!("resolve_crates: {e}"));
        names.crates()[0]
    }

    /// The key of the item named `name` among the crate's item texts.
    fn key_named(c: &CrateNames<'_>, name: &str) -> ItemKey {
        c.tables.texts.values().find(|(t, _)| t.name == Some(name)).map(|(t, _)| t.key).unwrap_or_else(|| panic!("no item `{name}`"))
    }

    /// The row of `link_name` on the item named `name`.
    fn link_name<'a>(c: &'a CrateNames<'a>, name: &str) -> ValueRow<'a> {
        *row(&c.values, key_named(c, name), "link_name").unwrap_or_else(|| panic!("no `link_name` row of `{name}`: {:?}", c.values.as_slice()))
    }

    const BUILTINS: &str = "#![no_core]\n\
        #[rustc_builtin_macro]\nmacro_rules! concat { () => {} }\n\
        #[rustc_builtin_macro]\nmacro_rules! stringify { () => {} }\n\
        #[rustc_builtin_macro]\nmacro_rules! env { () => {} }\n";

    /// ring 0.17.14 src/prefixed.rs, its four macros as written, and one `prefixed_extern!`
    /// call (src/limb.rs declares `LIMBS_are_zero` so).
    const RING: &str = "\
        macro_rules! core_name_and_version {\n\
            () => {\n\
                concat!(\n\
                    env!(\"CARGO_PKG_NAME\"),\n\
                    \"_core_\",\n\
                    env!(\"CARGO_PKG_VERSION_MAJOR\"),\n\
                    \"_\",\n\
                    env!(\"CARGO_PKG_VERSION_MINOR\"),\n\
                    \"_\",\n\
                    env!(\"CARGO_PKG_VERSION_PATCH\"),\n\
                    \"_\",\n\
                    env!(\"CARGO_PKG_VERSION_PRE\"), // Often empty\n\
                )\n\
            };\n\
        }\n\
        macro_rules! prefix {\n\
            ( ) => {\n\
                concat!(core_name_and_version!(), \"_\")\n\
            };\n\
        }\n\
        macro_rules! prefixed_extern {\n\
            {\n\
                $(\n\
                    $( #[$meta:meta] )*\n\
                    $vis:vis fn $name:ident ( $( $arg_pat:ident : $arg_ty:ty ),* $(,)? )\n\
                    $( -> $ret_ty:ty )?;\n\
                )+\n\
            } => {\n\
                extern \"C\" {\n\
                    $(\n\
                        prefixed_item! {\n\
                            link_name\n\
                            $name\n\
                            {\n\
                                $( #[$meta] )*\n\
                                $vis fn $name ( $( $arg_pat : $arg_ty ),* ) $( -> $ret_ty )?;\n\
                            }\n\
                        }\n\
                    )+\n\
                }\n\
            };\n\
        }\n\
        macro_rules! prefixed_item {\n\
            {\n\
                $attr:ident\n\
                $name:ident\n\
                { $item:item }\n\
            } => {\n\
                #[$attr = concat!(prefix!(), stringify!($name))]\n\
                $item\n\
            };\n\
        }\n\
        prefixed_extern! {\n\
            fn LIMBS_are_zero(num_limbs: usize) -> usize;\n\
        }\n";

    /// The variable `name`'s read among `reads`.
    fn env_read<'a>(reads: &[ValueRead<'a>], name: &str) -> Option<ValueRead<'a>> {
        reads.iter().copied().find(|r| matches!(r, ValueRead::Host { kind: ReadKind::Env, subject, .. } if *subject == name))
    }

    /// (a) ring's exact shape: `prefixed_extern!` writes an extern block of `prefixed_item!`
    /// calls, each writing `#[link_name = concat!(prefix!(), stringify!(f))] fn f(..);`, its
    /// value expanded at the item: `prefix!()` (a crate-local `macro_rules!`, found in the
    /// textual scope) gives `concat!(core_name_and_version!(), "_")`, whose `env!`s read the
    /// package (`CARGO_PKG_VERSION_PRE` empty, so the underscore is doubled). (d) CONTROL: the
    /// same crate at major version 1 moves the symbol and the major variable's read.
    ///
    /// Prints `attr_values: ring_core_0_17_14__LIMBS_are_zero; at 1.17.14 ring_core_1_17_14__LIMBS_are_zero`.
    /// Without the piece: the link table's `NotAString(NeedsContext { mac: "prefix" })`.
    #[test]
    fn ring_s_prefixed_link_name_is_its_symbol() {
        let ring = solved(&[BUILTINS, RING], "0.17.14");
        let row = link_name(ring, "LIMBS_are_zero");
        assert_eq!(row.value, Ok("ring_core_0_17_14__LIMBS_are_zero"), "ring's symbol: {:?}", row.value.map_err(|e| std::format!("{e}")));
        assert_eq!(ring.values.len(), 1, "one value site in the crate: {:?}", ring.values.as_slice());
        for name in ["CARGO_PKG_NAME", "CARGO_PKG_VERSION_MAJOR", "CARGO_PKG_VERSION_MINOR", "CARGO_PKG_VERSION_PATCH", "CARGO_PKG_VERSION_PRE"] {
            assert!(env_read(row.reads, name).is_some(), "the value read `{name}`: {:?}", row.reads);
        }
        assert!(row.reads.iter().any(|r| matches!(r, ValueRead::Macro { def, .. } if *def == key_named_macro(ring, "prefix"))), "the value read `prefix!`'s source: {:?}", row.reads);

        // CONTROL (d): the major version moved.
        let one = solved(&[BUILTINS, RING], "1.17.14");
        let moved = link_name(one, "LIMBS_are_zero");
        assert_eq!(moved.value, Ok("ring_core_1_17_14__LIMBS_are_zero"));
        assert_ne!(env_read(row.reads, "CARGO_PKG_VERSION_MAJOR"), env_read(moved.reads, "CARGO_PKG_VERSION_MAJOR"), "the major's read moved with it");
        assert_eq!(env_read(row.reads, "CARGO_PKG_VERSION_MINOR"), env_read(moved.reads, "CARGO_PKG_VERSION_MINOR"), "the minor's did not");
        std::println!("attr_values: {}; at 1.17.14 {}", row.value.unwrap_or(""), moved.value.unwrap_or(""));
    }

    /// The key of the `macro_rules!` named `name` among the crate's macros.
    fn key_named_macro(c: &CrateNames<'_>, name: &str) -> ItemKey {
        c.tables.macros.iter().find(|(_, m)| m.name == name).map(|(k, _)| *k).unwrap_or_else(|| panic!("no macro `{name}`"))
    }

    /// (b) The Reference, "Macros By Example", "Textual scope": a `macro_rules!` is in scope
    /// after its definition. TWIN: `prefix!` written BELOW the item, with no `#[macro_export]`
    /// or `#[macro_use]`, is "cannot find macro" at the item, naming the item and the
    /// attribute; the same definition written above it gives the value.
    ///
    /// Prints `attr_values: below the item: #[link_name = ..] on item ..: cannot find macro `prefix` in this scope ..`.
    #[test]
    fn a_macro_written_after_the_item_is_not_in_its_scope() {
        const DEFINITION: &str = "macro_rules! prefix { () => { \"p_\" } }\n";
        const ITEM: &str = "extern \"C\" {\n    #[link_name = concat!(prefix!(), \"x\")]\n    fn x();\n}\n";
        let below = solved(&[BUILTINS, ITEM, DEFINITION], "0.17.14");
        let row = link_name(below, "x");
        let refused = row.value.expect_err("a macro defined after the item is not in its textual scope");
        assert!(matches!(refused.why, ValueWhy::NotFound { mac: "prefix", why: PathError { why: Why::NotFound, .. } }), "{refused}");
        assert_eq!((refused.item, refused.attr), (key_named(below, "x"), "link_name"), "the refusal names the item and the attribute");
        let shown = std::format!("{refused}");
        assert!(shown.contains("cannot find macro `prefix`") && shown.contains("link_name"), "{shown}");

        let above = solved(&[BUILTINS, DEFINITION, ITEM], "0.17.14");
        assert_eq!(link_name(above, "x").value, Ok("p_x"), "twin: written above, it is in scope");
        std::println!("attr_values: below the item: {shown}");
    }

    /// (c) `concat!()` gives the empty string (core/src/macros/mod.rs: "concatenates literals
    /// into a static string slice"); `stringify!` gives its tokens' text; a macro expanding to
    /// `5` is no string literal and is refused (the Reference: "must macro-expand to literal
    /// expressions" is the grammar; `link_name`'s is MetaNameValueStr, a string).
    #[test]
    fn concat_stringify_and_a_number() {
        let text = "#![no_core]\n\
            #[rustc_builtin_macro]\nmacro_rules! concat { () => {} }\n\
            #[rustc_builtin_macro]\nmacro_rules! stringify { () => {} }\n\
            macro_rules! five { () => { 5 } }\n\
            extern \"C\" {\n\
                #[link_name = concat!()] fn a();\n\
                #[link_name = stringify!(b_sym)] fn b();\n\
                #[link_name = five!()] fn c();\n\
            }\n";
        let c = solved(&[text], "0.17.14");
        assert_eq!(link_name(c, "a").value, Ok(""));
        assert_eq!(link_name(c, "b").value, Ok("b_sym"));
        let number = link_name(c, "c").value.expect_err("a number is no string");
        assert_eq!(number.why, ValueWhy::NotAString);
        assert_eq!(number.form, "5", "the last form reached is the number");
    }

    /// (e) A crate with no value written as a call: no site is walked, no row is made.
    #[test]
    fn a_crate_with_no_call_value_has_no_rows() {
        let c = solved(&["#![no_core]\npub fn f() {}\nextern \"C\" { #[link_name = \"plain\"] fn g(); }\n"], "0.17.14");
        assert!(c.tables.values.is_empty(), "no site: {:?}", c.tables.values.as_slice());
        assert!(c.values.is_empty(), "no row: {:?}", c.values.as_slice());
    }

    /// The items record of `c`, written and opened in place: the bytes its `CrateScope` record
    /// files, and the record a reader over records opens of them.
    #[cfg(feature = "records")]
    fn items_record_of(c: &'static CrateNames<'static>) -> (&'static [u8], crate::items_record::ItemsRecord<'static>) {
        let bump = crate::tests::SyncFrame::leaked();
        let alloc: Alloc<'static> = bump.alloc();
        let written = crate::items_record::encode(c, alloc).unwrap_or_else(|e| panic!("the items record was not written: {e:?}"));
        let bytes = crate::resolve::aligned(&written, bump);
        let record = crate::items_record::ItemsRecord::open(bytes, alloc).unwrap_or_else(|e| panic!("the items record does not open: {e:?}"));
        (bytes, record)
    }

    /// The header field `i` of an items record's bytes.
    #[cfg(feature = "records")]
    fn header_field(bytes: &[u8], i: usize) -> u32 {
        let at = 8 + 4 * i;
        u32::from_le_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]])
    }

    #[cfg(feature = "records")]
    const WINDOWS: &[(&str, Option<&str>)] = &[("windows", None)];

    #[cfg(feature = "records")]
    #[test]
    fn raw_dylib_survives_cfg_macro_parents_and_the_items_record() {
        let text = r#"#![no_core]
            macro_rules! declare { () => { fn nested(); } }
            #[cfg_attr(windows, link(name = "first", kind = "raw-dylib"))]
            #[cfg_attr(unix, link(name = "unused", kind = "raw-dylib"))]
            extern "system" {
                #[link_name = "external"] fn renamed();
                static VALUE: u8;
                declare!();
            }
            #[link(kind = "raw-dylib", modifiers = "+verbatim", name = "other.drv")]
            extern "C" { fn driver(); }
            #[link(name = "ordinary")] extern "C" { fn plain(); }
        "#;
        let c = solved_cfg(&[text], "1.0.0", WINDOWS);
        let (_, record) = items_record_of(c);
        for (name, dll) in [("renamed", "first.dll"), ("VALUE", "first.dll"), ("nested", "first.dll"), ("driver", "other.drv")] {
            let key = key_named(c, name);
            assert_eq!(row(&c.values, key, "raw_dylib").map(|r| r.value), Some(Ok(dll)), "{name}");
            assert_eq!(record.attr_value(key, "raw_dylib").ok(), Some(Some(Ok(dll))), "{name}");
        }
        assert_eq!(record.attr_value(key_named(c, "plain"), "raw_dylib").ok(), Some(None));
        assert!(solved(&[text], "1.0.0").values.iter().all(|r| r.attr != "raw_dylib"));
    }

    #[cfg(feature = "records")]
    #[test]
    fn raw_dylib_rejects_malformed_names_in_the_solve_and_record() {
        let c = solved_cfg(&[r#"#![no_core]
            #[link(kind = "raw-dylib", name = "bad/path")] extern "C" { fn bad(); }
            #[link(kind = "raw-dylib", name = "first", name = "second")] extern "C" { fn duplicate(); }
            #[link(kind = "raw-dylib", name = "OTHER.DLL")] extern "C" { fn good(); }
        "#], "1.0.0", WINDOWS);
        let (_, record) = items_record_of(c);
        for name in ["bad", "duplicate"] {
            let key = key_named(c, name);
            assert!(matches!(row(&c.values, key, "raw_dylib").map(|r| r.value), Some(Err(ValueRefused { why: ValueWhy::RawDylib(_), .. }))));
            assert!(matches!(record.attr_value(key, "raw_dylib"), Ok(Some(Err(_)))));
        }
        assert_eq!(record.attr_value(key_named(c, "good"), "raw_dylib").ok(), Some(Some(Ok("OTHER.DLL"))));
    }

    /// (g) What outlives the solve is a record (rule 51): ring's value row, written into the
    /// crate's items record and read back from it (`ItemsRecord::attr_value`, what front2's
    /// `Records::attr_value` answers with, one call), is the solve's answer: the same string;
    /// a refused row is its refusal's words; an item or an attribute with no row has none.
    ///
    /// Prints `attr_values: the record reads back ring_core_0_17_14__LIMBS_are_zero and a refusal's words`.
    #[cfg(feature = "records")]
    #[test]
    fn a_value_row_reads_back_from_the_items_record() {
        let ring = solved(&[BUILTINS, RING], "0.17.14");
        let key = key_named(ring, "LIMBS_are_zero");
        let (_, record) = items_record_of(ring);
        let solved_value = link_name(ring, "LIMBS_are_zero").value.expect("ring's link name");
        assert_eq!(solved_value, "ring_core_0_17_14__LIMBS_are_zero");
        assert_eq!(record.attr_value(key, "link_name").expect("read link_name"), Some(Ok(solved_value)), "the record's answer is the solve's");
        assert_eq!(record.attr_value(key, "export_name").expect("read export_name"), None, "no row of another attribute");
        assert_eq!(record.attr_value(key, "no_mangle").expect("read no_mangle"), None, "no table of an attribute that takes no call");
        assert_eq!(record.attr_value(ItemKey(ContentId([7; 32])), "link_name").expect("read unrelated item"), None, "no row of another item");

        // A refused row reads back as the solve's words.
        let text = [
            BUILTINS,
            "extern \"C\" {\n    #[link_name = concat!(prefix!(), \"x\")]\n    fn x();\n}\nmacro_rules! prefix { () => { \"p_\" } }\n",
        ];
        let below = solved(&text, "0.17.14");
        let refused = link_name(below, "x").value.expect_err("a macro written after the item is not in its scope");
        let words = std::format!("{refused}");
        let (_, record) = items_record_of(below);
        assert_eq!(record.attr_value(key_named(below, "x"), "link_name").expect("read refusal"), Some(Err(RowRefusal::Recorded(words.as_str()))), "the refusal's words");
        std::println!("attr_values: the record reads back {solved_value} and a refusal's words");
    }

    /// (h) The `Item` cell of an item holds its value rows (names_cells.rs `item_digest`, rule
    /// 21): ring at 0.17.14 and at 1.17.14 is one text, so `LIMBS_are_zero` has one key and one
    /// text in both, and only its `link_name` value moved (`CARGO_PKG_VERSION_MAJOR`): its cell
    /// moves. CONTROL: `plain`, an item with no row, holds the same cell in both.
    #[cfg(feature = "records")]
    #[test]
    fn an_item_cell_moves_with_its_value_alone() {
        fn item_cell(c: &'static CrateNames<'static>, key: ItemKey) -> Option<ContentId> {
            let frame = blaze_mem::Frame::new(blaze_mem::Tag::Nameres).expect("frame");
            let erased = blaze_own::Erased::new(&frame);
            let bump = erased.bump();
            let alloc = bump.alloc();
            let names = crate::names_record::encode(blaze_own::Arena::of(bump), c).unwrap_or_else(|e| panic!("the names record was not written: {e:?}"));
            let items = crate::items_record::encode(c, alloc).unwrap_or_else(|e| panic!("the items record was not written: {e:?}"));
            let table = crate::names_cells::crate_table(c, &names, &items, &[], bump).unwrap_or_else(|e| panic!("the cell table: {e:?}"));
            crate::names_cells::seen_in(&table, crate::names_cells::NameCell::Item { key }.key()).unwrap_or_else(|e| panic!("the `Item` cell: {e:?}"))
        }
        let text = &[BUILTINS, RING, "pub fn plain() {}\n"];
        let (zero, one) = (solved(text, "0.17.14"), solved(text, "1.17.14"));
        let (f, f_one) = (key_named(zero, "LIMBS_are_zero"), key_named(one, "LIMBS_are_zero"));
        let (p, p_one) = (key_named(zero, "plain"), key_named(one, "plain"));
        assert_eq!((f, p), (f_one, p_one), "an item's key holds no version");
        assert_ne!(link_name(zero, "LIMBS_are_zero").value, link_name(one, "LIMBS_are_zero").value, "the value moved");
        let (was, now) = (item_cell(zero, f), item_cell(one, f));
        assert!(was.is_some() && now.is_some(), "`LIMBS_are_zero` has an `Item` cell");
        assert_ne!(was, now, "the value moved and the text did not: the cell moved");
        let plain = item_cell(zero, p);
        assert!(plain.is_some(), "`plain` has an `Item` cell");
        assert_eq!(plain, item_cell(one, p), "an item with no row keeps its cell");

        let first = solved_cfg(&[r#"#![no_core] #[link(kind = "raw-dylib", name = "first")] extern "C" { fn load(); }"#], "1.0.0", WINDOWS);
        let other = solved_cfg(&[r#"#![no_core] #[link(kind = "raw-dylib", name = "other")] extern "C" { fn load(); }"#], "1.0.0", WINDOWS);
        let load = key_named(first, "load");
        assert_eq!(load, key_named(other, "load"));
        let (was, now) = (item_cell(first, load), item_cell(other, load));
        assert!(was.is_some() && now.is_some());
        assert_ne!(was, now, "changing only the extern block's DLL invalidates a declaration's cell");
    }

    /// (i) A crate with no value written as a call writes no value section: both header fields
    /// stay 0 (the record is the one it was before the table existed) and every read is "no
    /// row".
    #[cfg(feature = "records")]
    #[test]
    fn a_crate_with_no_rows_writes_no_section() {
        let c = solved(&["#![no_core]\npub fn f() {}\nextern \"C\" { #[link_name = \"plain\"] fn g(); }\n"], "0.17.14");
        assert!(c.values.is_empty());
        let (bytes, record) = items_record_of(c);
        use crate::items_record::values::{F_VALUES_AT, F_VALUES_COUNT};
        assert_eq!((header_field(bytes, F_VALUES_COUNT), header_field(bytes, F_VALUES_AT)), (0, 0), "no section");
        assert_eq!(record.attr_value(key_named(c, "g"), "link_name").expect("read link_name"), None, "no row");
    }

    /// (f) A macro that expands to a call of itself is refused at [`crate::resolve::EAGER_DEPTH`] by name,
    /// never followed further (rule 18).
    #[test]
    fn a_self_expanding_value_is_refused_at_the_depth() {
        let text = "#![no_core]\n\
            macro_rules! again { () => { again!() } }\n\
            extern \"C\" { #[link_name = again!()] fn d(); }\n";
        let c = solved(&[text], "0.17.14");
        let refused = link_name(c, "d").value.expect_err("a value that never ends is refused");
        assert_eq!(refused.why, ValueWhy::TooDeep { mac: "again" });
        assert!(std::format!("{refused}").contains("`again!`"));
    }
}
