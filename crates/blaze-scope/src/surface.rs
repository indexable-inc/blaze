//! D189, point 4: the surface pass, between Names and Heads. Per FILE (or any text that holds
//! bodies), which bodies are SURFACE bodies: bodies that may write something seen outside them
//! (an impl, an exported or linked item), and so get a `BodyScope` task before Heads. Every
//! other body's block scopes are solved inside its own lowering, and it costs no task and no
//! record before Bodies (D189, point 7).
//!
//! A body is a surface body when (D189, point 4):
//! - its text shows it ([`blaze_zir::nested::Nested::surface_by_text`]);
//! - a call in it (or in a local item's own text, read the same way) names a definition whose
//!   [`MacroEffect`] `emits_surface` or `binds_at_top` (blaze-scope `macro_effect`);
//! - a call's input holds an item word, an attribute, or a nested call not proven the same way
//!   ([`blaze_zir::body_paths::input_mark`]: a transcriber may place the caller's tokens
//!   as items);
//! - a call's path is not read, names nothing, or carries an attribute that is not inert.
//!
//! A call's path is resolved in the body's LEXICAL chain, as Rust reads it (the Reference,
//! "Macros By Example", "Scoping, exporting, and importing"; "Names", "Scopes"): a one-segment
//! name first in the textual scope of the body's own `macro_rules!` (the latest one written
//! before the call in a block around it, through the local items around the call too), then by
//! path: the items and named `use`s / `extern crate`s of each block around the call, innermost
//! first, then that block's globs; then the body's module in the FINISHED module names
//! ([`BodyNames`], which applies the module's textual scope, its items and imports, and the
//! preludes). Where two readings could apply (a block `use` and a module `macro_rules!` of one
//! name), the effect is the join of both: a superset, never a guess of less (rule 3).
//!
//! The names are finished when this runs (D189's order: Names solves module-level items only,
//! with no body text in), so every answer here is exact; each read is noted in the record's
//! read list ([`FileSurface::reads`]), and the record is keyed by the text and its bodies
//! ([`surface_key`]): valid by its key, or by its read list checked against today's names.
//! The [`Effects`] kept while one record is made are that record's own, so every read that
//! decided an answer is in its list (rule 21).

#![blaze::sans_io]

use core::cell::{Cell, RefCell};

use blaze_hash::HashSet;
use blaze_zir::body_paths::{InputMark, UseBinding, WrittenPath, call_path, input_mark, item_name, macro_rules_parts, use_bindings};
use blaze_zir::nested::{MacroEffect, Nested, NestedCall, NestedKind, scan};
use blaze_id::ItemKey;
use blaze_ids::{ContentId, Hasher};
use blaze_own::blaze_int::idx;
use blaze_own::{Alloc, Int};
use blaze_surface::{Namespace, PathKind, Range};

use crate::guarded::GuardedVec;
use crate::macro_effect::{EffectNames, Effects, builtin_effect};
use crate::task::{MacroBody, MacroSrc, unraw};

/// The finished module names the surface pass reads, beyond what [`EffectNames`] reads.
pub trait BodyNames<'a>: EffectNames<'a> {
    /// The macro the path `kind` + `segments` names when written in `module` (not in a block),
    /// read in the finished names: the module's textual scope, its items and imports, the
    /// preludes (the macro namespace for the last segment). `None`: it names nothing.
    fn macro_in(&self, module: ItemKey, kind: PathKind, segments: &[&'a str]) -> Option<ItemKey>;
    /// Textual prefix at this body. A world with no textual macros needs no prefix.
    fn body_cut(&self, _body: BodyAt, _text: &'a str, _alloc: Alloc<'_>) -> Option<u32> {
        None
    }
    /// Textual prefix at a known owner, including an impl or trait that owns a member.
    /// A missing owner stays unplaced: a same-named free item cannot place a member.
    fn owner_cut(&self, _module: ItemKey, _owner: ItemKey) -> Option<u32> {
        None
    }
    /// Resolve a call in the body, as distinct from a path in an import.
    fn macro_in_body(&self, module: ItemKey, _cut: Option<u32>, kind: PathKind, segments: &[&'a str]) -> Result<Option<ItemKey>, crate::names::PathError> {
        Ok(self.macro_in(module, kind, segments))
    }
    /// The module (or enum, or crate root) the path names when written in `module`, in the
    /// type namespace: a block glob's source. `None`: it names no module.
    fn module_in(&self, module: ItemKey, kind: PathKind, segments: &[&'a str]) -> Option<ItemKey>;
}

/// D189's one seam (rule 78): who solves a body's block scopes. `Modules` (the default until
/// D189's three proofs pass) is the old path: blocks written as module text into the crate's
/// module tree (blocks.rs, expanded_blocks.rs). `Bodies` is the new one: the module names are
/// solved without body text, the surface pass ([`file_surface`]) picks the bodies whose blocks
/// write something seen outside them, and `BodyScope(body)` solves each body's blocks with the
/// module names fixed (a task only for surface bodies; inside the body's own lowering for every
/// other one).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum BlockScopes {
    #[default]
    Modules,
    Bodies,
}

impl BlockScopes {
    /// The hidden flag's value (`--block-scopes=bodies|modules`); `None` for any other word.
    pub fn parse(word: &str) -> Option<BlockScopes> {
        match word {
            "modules" => Some(BlockScopes::Modules),
            "bodies" => Some(BlockScopes::Bodies),
            _ => None,
        }
    }

    /// Its byte in a key: a record made under one choice is never read under the other.
    pub fn key_byte(self) -> u8 {
        match self {
            BlockScopes::Modules => 0,
            BlockScopes::Bodies => 1,
        }
    }
}

/// One body of the text the pass reads: its range in the text and its module.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BodyAt {
    pub range: Range,
    pub module: ItemKey,
}

/// Where a body's module-level textual macro scope ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BodyPlacement {
    /// Ask the names to place the body by its range and text.
    Unplaced,
    /// Ask for the prefix of the enclosing item by identity.
    Owner(ItemKey),
    /// The caller already knows the prefix.
    Cut(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PlacedBodyAt {
    pub body: BodyAt,
    pub placement: BodyPlacement,
}

impl BodyAt {
    pub fn placed(self) -> PlacedBodyAt {
        PlacedBodyAt { body: self, placement: BodyPlacement::Unplaced }
    }

    pub fn with_owner(self, owner: ItemKey) -> PlacedBodyAt {
        PlacedBodyAt { body: self, placement: BodyPlacement::Owner(owner) }
    }

    pub fn with_cut(self, cut: u32) -> PlacedBodyAt {
        PlacedBodyAt { body: self, placement: BodyPlacement::Cut(cut) }
    }
}

impl From<BodyAt> for PlacedBodyAt {
    fn from(body: BodyAt) -> Self {
        body.placed()
    }
}

/// What in a call's input made its body a surface body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InputAt {
    ItemWord,
    Attribute,
    /// A nested call not proven, at its range in the body's text.
    Call(Range),
    /// A form not read (a `$`).
    Unread,
}

/// Why a body is a surface body. A call's range is in the body's own text (item-relative,
/// rule 71), a local item's call's too.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SurfaceWhy {
    /// Its text alone ([`Nested::surface_by_text`]).
    Text,
    /// A call's definition may write something seen outside it.
    Emits { call: Range },
    /// A call's definition may bind, at its block's top, a name a later call's path starts with.
    Binds { call: Range },
    /// A call's input.
    Input { call: Range, at: InputAt },
    /// A call's path is not read here, carries an attribute that is not inert, or names nothing.
    NotRead { call: Range },
    /// Local items nested deeper than [`MAX_FRAMES`].
    Deep { call: Range },
}

/// One surface body: its index among the bodies given and why.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SurfaceRow {
    pub body: u32,
    pub why: SurfaceWhy,
}

/// One read of the finished names: the question's digest and the answer's (zero: none).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SurfaceRead {
    pub question: [u8; 32],
    pub answer: [u8; 32],
}

/// The surface record of one text: its surface bodies, and every read of the names that
/// decided it, sorted and without repeats.
#[derive(Debug)]
pub struct FileSurface<'o> {
    pub rows: GuardedVec<'o, SurfaceRow>,
    pub reads: GuardedVec<'o, SurfaceRead>,
}

impl FileSurface<'_> {
    /// Whether body `body` (its index among the bodies given) is a surface body.
    pub fn is_surface(&self, body: u32) -> bool {
        self.rows.binary_search_by_key(&body, |r| r.body).is_ok()
    }

    /// The digest of the read list: with [`surface_key`], what the record is checked by.
    pub fn reads_digest(&self) -> ContentId {
        let mut h = Hasher::new("blaze-scope surface reads 1");
        for r in self.reads.iter() {
            h.update(&r.question).update(&r.answer);
        }
        h.finish()
    }
}

/// The key of a text's surface record (rule 65, from text, before the work): the crate's root,
/// followed by the bytes and module of each body in order.
pub fn surface_key(root: ItemKey, text: &str, bodies: &[BodyAt]) -> ContentId {
    key_for(root, text, bodies.iter().map(|&b| (b, None::<BodyPlacement>)), Hasher::new("blaze-scope surface record 4"))
}

/// The key for [`file_surface_placed`]. Owner identities are inputs, their resolved
/// prefixes are reads. A supplied cut is itself an input.
pub fn surface_key_placed(root: ItemKey, text: &str, bodies: &[PlacedBodyAt]) -> ContentId {
    key_for(root, text, bodies.iter().map(|b| (b.body, Some(b.placement))), Hasher::new("blaze-scope placed surface record 1"))
}

fn key_for(root: ItemKey, text: &str, bodies: impl ExactSizeIterator<Item = (BodyAt, Option<BodyPlacement>)>, mut h: Hasher) -> ContentId {
    h.update(&root.0.0).update(&bodies.len().widen_to::<u64>().to_le_bytes());
    for (b, placement) in bodies {
        h.update(&b.module.0.0);
        match placement {
            None => {}
            Some(BodyPlacement::Unplaced) => { h.update(&[0]); }
            Some(BodyPlacement::Owner(owner)) => { h.update(&[1]).update(&owner.0.0); }
            Some(BodyPlacement::Cut(cut)) => { h.update(&[2]).update(&cut.to_le_bytes()); }
        }
        if let Some(own) = b.range.get(text) {
            h.update(&[1]).part(own.as_bytes());
        } else {
            // An unreadable range is part of the resulting diagnostic.
            h.update(&[0]).update(&b.range.start.to_le_bytes()).update(&b.range.end.to_le_bytes());
        }
    }
    h.finish()
}

/// A planted bug for the tests that must catch it (rule 23): `SkipEffect` judges a call by its
/// name alone (a builtin's effect by that name, NONE otherwise), never asking the definition the
/// path resolves to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum Plant {
    #[default]
    None,
    SkipEffect,
}

/// How many local items deep the pass reads a body (a local fn's body, a local `mod`'s items):
/// a call deeper is [`SurfaceWhy::Deep`] (rule 18: a bound, never a "no").
pub const MAX_FRAMES: usize = 8;

/// How many block `use`s deep one path is followed (`use a as b; use b as c; c!()`).
pub const MAX_USE_DEPTH: u32 = 16;

/// The surface record of `text` holding `bodies`, its names read through `names`; `root` the
/// root module of the text's crate (what a body `macro_rules!`'s `$crate` names). Scratch and
/// the record are in `alloc`.
pub fn file_surface<'a, 'o, N: BodyNames<'a>>(names: &N, root: ItemKey, text: &'a str, bodies: &[BodyAt], plant: Plant, alloc: Alloc<'o>) -> FileSurface<'o> {
    walk_surface(names, root, text, bodies.iter().map(|b| b.placed()), plant, alloc)
}

/// Like [`file_surface`], using the caller's owner or textual prefix when available.
pub fn file_surface_placed<'a, 'o, N: BodyNames<'a>>(names: &N, root: ItemKey, text: &'a str, bodies: &[PlacedBodyAt], plant: Plant, alloc: Alloc<'o>) -> FileSurface<'o> {
    walk_surface(names, root, text, bodies.iter().copied(), plant, alloc)
}

fn walk_surface<'a, 'o, N: BodyNames<'a>>(names: &N, root: ItemKey, text: &'a str, bodies: impl Iterator<Item = PlacedBodyAt>, plant: Plant, alloc: Alloc<'o>) -> FileSurface<'o> {
    let logged = Logged {
        names,
        reads: RefCell::new(GuardedVec::new_in(alloc)),
        sources: RefCell::new(HashSet::new_in(alloc)),
    };
    let mut rows: GuardedVec<'o, SurfaceRow> = GuardedVec::new_in(alloc);
    {
        let mut pass = Pass { names: &logged, root, effects: Effects::new_in(alloc), plant, alloc, module: root, cut: None };
        for (i, input) in bodies.enumerate() {
            let PlacedBodyAt { body: b, placement } = input;
            let body = u32::try_from(i).unwrap_or(u32::MAX);
            let Some(own) = b.range.get(text) else {
                rows.push(SurfaceRow { body, why: SurfaceWhy::NotRead { call: b.range } });
                continue;
            };
            pass.module = b.module;
            pass.cut = if own.contains('!') {
                match placement {
                    BodyPlacement::Unplaced => logged.note_cut(b.module, None, body, names.body_cut(b, own, alloc)),
                    BodyPlacement::Owner(owner) => logged.note_cut(b.module, Some(owner), body, names.owner_cut(b.module, owner)),
                    // The explicit prefix is already part of surface_key_placed.
                    BodyPlacement::Cut(cut) => Some(cut),
                }
            } else {
                None
            };
            if let Some(why) = pass.body(own) {
                rows.push(SurfaceRow { body, why });
            }
        }
    }
    let mut reads = logged.reads.into_inner();
    reads.sort_unstable();
    reads.dedup();
    FileSurface { rows, reads }
}

/// The names read, each read noted.
struct Logged<'r, 'o, N> {
    names: &'r N,
    reads: RefCell<GuardedVec<'o, SurfaceRead>>,
    sources: RefCell<HashSet<ItemKey, Alloc<'o>>>,
}

const NONE: [u8; 32] = [0; 32];

fn kind_bytes(kind: PathKind) -> [u8; 33] {
    let mut out = [0u8; 33];
    match kind {
        PathKind::Plain => out[0] = 1,
        PathKind::Crate => out[0] = 2,
        PathKind::SelfMod => out[0] = 3,
        PathKind::Super(n) => {
            out[0] = 4;
            out[1] = n;
        }
        PathKind::Abs => out[0] = 5,
        PathKind::DollarCrate(k) => {
            out[0] = 6;
            out[1..].copy_from_slice(&k.0.0);
        }
    }
    out
}

fn ns_byte(ns: Namespace) -> u8 {
    match ns {
        Namespace::Types => 0,
        Namespace::Values => 1,
        Namespace::Macros => 2,
    }
}

fn key_bytes(k: Option<ItemKey>) -> [u8; 32] {
    k.map_or(NONE, |k| k.0.0)
}

/// A source's digest: what of it the effect walk reads.
fn source_bytes(src: Option<MacroSrc<'_>>) -> [u8; 32] {
    let Some(src) = src else { return NONE };
    let mut h = Hasher::new("blaze-scope surface source 1");
    match src.body {
        MacroBody::Rules(r) => h.update(b"r").update(r.as_bytes()),
        MacroBody::Macro2 { params, body } => h.update(b"m").update(params.unwrap_or("").as_bytes()).update(b"\0").update(body.as_bytes()),
        MacroBody::BuiltinFn(name) => h.update(b"b").update(name.as_bytes()),
        MacroBody::BuiltinDerive { .. } => h.update(b"d"),
        MacroBody::BuiltinOther(_) => h.update(b"o"),
        MacroBody::Proc { .. } => h.update(b"p"),
    };
    match src.dollar_crate {
        None => h.update(&[0]),
        Some(krate) => h.update(&[1]).update(&krate.0.0),
    };
    h.finish().0
}

const SURFACE_READ_DOMAIN: &str = "blaze-scope surface read 1";

impl<'o, N> Logged<'_, 'o, N> {
    /// Keep each body's prefix distinct when sorting and deduplicating reads.
    fn note_cut(&self, module: ItemKey, owner: Option<ItemKey>, body: u32, cut: Option<u32>) -> Option<u32> {
        let mut h = Hasher::new(SURFACE_READ_DOMAIN);
        match owner {
            None => h.update(b"body cut").update(&module.0.0),
            Some(owner) => h.update(b"owner cut").update(&module.0.0).update(&owner.0.0),
        };
        h.update(&body.to_le_bytes());
        let mut answer = NONE;
        answer[..4].copy_from_slice(&cut.unwrap_or(u32::MAX).to_le_bytes());
        answer[4] = u8::from(cut == Some(u32::MAX));
        self.note(&h, answer);
        cut
    }

    fn note(&self, h: &Hasher, answer: [u8; 32]) {
        self.reads.borrow_mut().push(SurfaceRead { question: h.finish().0, answer });
    }

    fn path_question(tag: &[u8], module: ItemKey, kind: PathKind, segments: &[&str]) -> Hasher {
        let mut h = Hasher::new(SURFACE_READ_DOMAIN);
        h.update(tag).update(&module.0.0).update(&kind_bytes(kind));
        for s in segments {
            h.update(s.as_bytes()).update(b"\0");
        }
        h
    }
}

impl<'a, N: BodyNames<'a>> EffectNames<'a> for Logged<'_, '_, N> {
    fn root_of(&self, def: ItemKey) -> Option<ItemKey> {
        let answer = self.names.root_of(def);
        let mut h = Hasher::new(SURFACE_READ_DOMAIN);
        h.update(b"root").update(&def.0.0);
        self.note(&h, key_bytes(answer));
        answer
    }

    fn lookup(&self, module: ItemKey, ns: Namespace, name: &'a str) -> Option<ItemKey> {
        let answer = self.names.lookup(module, ns, name);
        let mut h = Hasher::new(SURFACE_READ_DOMAIN);
        h.update(b"lookup").update(&module.0.0).update(&[ns_byte(ns)]).update(name.as_bytes());
        self.note(&h, key_bytes(answer));
        answer
    }

    fn source(&self, def: ItemKey) -> Option<MacroSrc<'a>> {
        let answer = self.names.source(def);
        // A finished definition is immutable. Hash a long transcriber only
        // once even when every call in the file names it.
        if answer.is_some() && !self.sources.borrow_mut().insert(def) {
            return answer;
        }
        let mut h = Hasher::new(SURFACE_READ_DOMAIN);
        h.update(b"source").update(&def.0.0);
        self.note(&h, source_bytes(answer));
        answer
    }

    fn effect_of(&self, def: ItemKey) -> Option<MacroEffect> {
        let answer = self.names.effect_of(def)?;
        let mut h = Hasher::new(SURFACE_READ_DOMAIN);
        h.update(b"effect").update(&def.0.0);
        let mut out = [0u8; 32];
        out[0] = crate::macro_effect::encode_effect(answer);
        self.note(&h, out);
        Some(answer)
    }
}

impl<'a, N: BodyNames<'a>> BodyNames<'a> for Logged<'_, '_, N> {
    fn macro_in_body(&self, module: ItemKey, cut: Option<u32>, kind: PathKind, segments: &[&'a str]) -> Result<Option<ItemKey>, crate::names::PathError> {
        let answer = self.names.macro_in_body(module, cut, kind, segments);
        let mut h = Self::path_question(b"body macro", module, kind, segments);
        h.update(&cut.unwrap_or(u32::MAX).to_le_bytes());
        if cut == Some(u32::MAX) {
            h.update(&[1]);
        }
        self.note(&h, match answer {
            Ok(key) => key_bytes(key),
            Err(_) => [0xff; 32],
        });
        answer
    }

    fn macro_in(&self, module: ItemKey, kind: PathKind, segments: &[&'a str]) -> Option<ItemKey> {
        let answer = self.names.macro_in(module, kind, segments);
        self.note(&Self::path_question(b"macro", module, kind, segments), key_bytes(answer));
        answer
    }

    fn module_in(&self, module: ItemKey, kind: PathKind, segments: &[&'a str]) -> Option<ItemKey> {
        let answer = self.names.module_in(module, kind, segments);
        self.note(&Self::path_question(b"module", module, kind, segments), key_bytes(answer));
        answer
    }
}

/// One text of the lexical chain: a body's, or a local item's inside it. `outer`: where the
/// item whose text this is stands in the frame before it (its block and its start).
#[derive(Clone, Copy)]
struct Frame<'t, 'n, 's> {
    text: &'t str,
    nested: &'n Nested<'s>,
    locals: &'n Locals<'t, 's>,
    /// The offset of `text` in the body's text.
    offset: u32,
    outer: (u32, u32),
}

/// Where a path is read: a frame, a block of it, a position in its text.
#[derive(Clone, Copy)]
struct At {
    frame: usize,
    /// A signature call is outside all blocks of this frame.
    block: Option<u32>,
    pos: u32,
}

/// A separate lexical history per spelling and namespace. Globs and unread
/// items can affect any spelling, so each has a history of its own.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum LocalName<'t> {
    Rule(&'t str),
    Macro(&'t str),
    Type(&'t str),
    Glob,
    Unread,
}

fn item_text<'t>(text: &'t str, range: Range) -> Option<&'t str> {
    range.get(text)
}

/// Index each frame once. Re-lexing all local items for every call makes a
/// block with N imports and N calls quadratic even when every name is unique.
struct Locals<'t, 's> {
    rules: GuardedVec<'s, LocalRule<'t>>,
    names: GuardedVec<'s, (u32, &'t str, Local)>,
    paths: GuardedVec<'s, WrittenPath<'t>>,
    unread: GuardedVec<'s, u32>,
    active: GuardedVec<'s, (LocalName<'t>, u32, Option<u32>)>,
}

struct LocalRule<'t> {
    block: u32,
    name: &'t str,
    range: Range,
    text: &'t str,
    effect: Cell<Option<MacroEffect>>,
}

#[derive(Clone, Copy)]
enum Local {
    Type,
    Macro,
    Import(usize),
}

impl<'t, 's> Locals<'t, 's> {
    fn index(text: &'t str, nested: &Nested<'_>, alloc: Alloc<'s>) -> Self {
        let mut out = Self {
            rules: GuardedVec::new_in(alloc),
            names: GuardedVec::new_in(alloc),
            paths: GuardedVec::new_in(alloc),
            unread: GuardedVec::new_in(alloc),
            active: GuardedVec::new_in(alloc),
        };
        for item in nested.items.iter() {
            let b = item.block;
            let Some(own) = item_text(text, item.range) else {
                out.unread.push(b);
                continue;
            };
            // Without the cfg environment an attributed definition or import
            // cannot prove that it shadows another macro.
            let attributed = own.trim_start().starts_with('#');
            match item.kind {
                NestedKind::MacroRules => {
                    if let Some((name, rules)) = macro_rules_parts(own, alloc).filter(|_| !attributed) {
                        out.rules.push(LocalRule {
                            block: b, name: unraw(name), range: item.range, text: rules, effect: Cell::new(None),
                        });
                    } else {
                        out.unread.push(b);
                    }
                }
                NestedKind::Use | NestedKind::ExternCrate => {
                    if attributed || !use_bindings(own, item.kind, alloc, &mut |u: UseBinding<'t>| {
                        let index = out.paths.len();
                        out.paths.push(u.path);
                        out.names.push((b, u.binds.map_or("", unraw), Local::Import(index)));
                    }) {
                        out.unread.push(b);
                    }
                }
                NestedKind::Macro | NestedKind::Mod | NestedKind::Struct | NestedKind::Enum
                | NestedKind::Union | NestedKind::Trait | NestedKind::TypeAlias => {
                    let local = if item.kind == NestedKind::Macro { Local::Macro } else { Local::Type };
                    match item_name(own, item.kind, alloc) {
                        Some(name) => out.names.push((b, unraw(name), local)),
                        None => out.unread.push(b),
                    }
                }
                NestedKind::Impl | NestedKind::ExternBlock | NestedKind::Fn | NestedKind::Const | NestedKind::Static => {}
            }
        }
        out.rules.sort_unstable_by_key(|r| (r.block, r.name, r.range.end));
        out.names.sort_unstable_by_key(|r| (r.0, r.1));
        out.unread.sort_unstable();
        // Each declaration enters and leaves exactly once per namespace.
        // Block numbers increase inward. Textual definitions enter at their
        // end, path bindings at the opening brace (even for a later use).
        let mut add = |name: LocalName<'t>, b: u32, from: Option<u32>| {
            let block = &nested.blocks[idx(b)];
            out.active.push((name, from.unwrap_or(block.open), Some(b)));
            out.active.push((name, block.close, None));
        };
        for rule in out.rules.iter() {
            add(LocalName::Rule(rule.name), rule.block, Some(rule.range.end));
        }
        for &(b, name, local) in out.names.iter() {
            match local {
                Local::Macro => add(LocalName::Macro(name), b, None),
                Local::Type => add(LocalName::Type(name), b, None),
                Local::Import(_) if name.is_empty() => add(LocalName::Glob, b, None),
                Local::Import(_) => {
                    add(LocalName::Macro(name), b, None);
                    add(LocalName::Type(name), b, None);
                }
            }
        }
        for &b in out.unread.iter() {
            add(LocalName::Unread, b, None);
        }
        out.active.sort_unstable();
        let mut stack = GuardedVec::new_in(alloc);
        for (_, _, current) in out.active.iter_mut() {
            if let Some(b) = *current {
                stack.push(b);
            } else {
                stack.pop();
                *current = stack.last().copied();
            }
        }
        out
    }

    fn nearest(&self, names: &[LocalName<'_>], pos: u32) -> Option<u32> {
        let mut nearest: Option<u32> = None;
        for &name in names {
            let end = self.active.partition_point(|r| (r.0, r.1) <= (name, pos));
            if let Some(block) = self.active[..end].last().filter(|r| r.0 == name).and_then(|r| r.2) {
                nearest = Some(block.max(nearest.unwrap_or(block)));
            }
        }
        nearest
    }

    fn bindings(&self, block: u32, name: &str) -> &[(u32, &'t str, Local)] {
        let start = self.names.partition_point(|r| (r.0, r.1) < (block, name));
        let end = self.names.partition_point(|r| (r.0, r.1) <= (block, name));
        &self.names[start..end]
    }
}

struct Pass<'p, 'r, 'o, N> {
    names: &'p Logged<'r, 'o, N>,
    root: ItemKey,
    effects: Effects<'o>,
    plant: Plant,
    alloc: Alloc<'o>,
    /// The module of the body being read.
    module: ItemKey,
    cut: Option<u32>,
}

impl<'a, 'p, 'r, 'o, N: BodyNames<'a>> Pass<'p, 'r, 'o, N> {
    /// Why the body `text` is a surface body, or `None`.
    fn body(&mut self, text: &'a str) -> Option<SurfaceWhy> {
        let nested = with alloc = self.alloc { scan(text) };
        if nested.surface_by_text {
            return Some(SurfaceWhy::Text);
        }
        self.frame(text, nested)
    }

    /// Why the innermost of the frames (its calls, then its local items' texts) makes the body a
    /// surface body.
    fn frame(&mut self, text: &'a str, nested: Nested<'o>) -> Option<SurfaceWhy> {
        struct OwnedFrame<'a, 'o> {
            text: &'a str,
            nested: Nested<'o>,
            locals: Locals<'a, 'o>,
            offset: u32,
            outer: (u32, u32),
            next_item: usize,
            calls_done: bool,
        }
        let mut owned = GuardedVec::new_in(self.alloc);
        let locals = Locals::index(text, &nested, self.alloc);
        owned.push(OwnedFrame { text, nested, locals, offset: 0, outer: (0, 0), next_item: 0, calls_done: false });
        loop {
            let Some(here) = owned.len().checked_sub(1) else {
                return None;
            };
            if let Some(top) = owned.last_mut().filter(|top| !top.calls_done) {
                top.calls_done = true;
                let mut views: blaze_own::FixedVec<Frame<'a, '_, 'o>, MAX_FRAMES> = blaze_own::FixedVec::new();
                for f in owned.iter() {
                    let view = Frame { text: f.text, nested: &f.nested, locals: &f.locals, offset: f.offset, outer: f.outer };
                    if views.push(view).is_err() {
                        return Some(SurfaceWhy::Deep { call: Range::new(f.offset, f.offset) });
                    }
                }
                let nested = views.as_slice()[here].nested;
                let heads = nested.head_calls.iter().map(|call| (None::<u32>, call));
                let blocks = nested.calls.iter().map(|call| (Some(call.block), call));
                for (block, call) in heads.chain(blocks) {
                    if let Some(why) = self.call(views.as_slice(), here, block, call) {
                        return Some(why);
                    }
                }
            }
            let mut next_frame: Option<OwnedFrame<'a, 'o>> = None;
            let owned_len = owned.len();
            if let Some(top) = owned.last_mut() {
                while let Some(item) = top.nested.items.get(top.next_item).copied() {
                    top.next_item += 1;
                    // Kinds whose own text is read when lowered and may hold calls: everything but an
                    // impl and an extern block (already surface by text), a `use`, an `extern crate`,
                    // and a macro definition (its calls are its own callers').
                    if matches!(item.kind, NestedKind::Impl | NestedKind::ExternBlock | NestedKind::Use | NestedKind::ExternCrate | NestedKind::MacroRules | NestedKind::Macro) {
                        continue;
                    }
                    let Some(own) = item_text(top.text, item.range) else { return Some(SurfaceWhy::NotRead { call: item.range }) };
                    if !own.contains('!') {
                        continue;
                    }
                    let at = Range::new(top.offset + item.range.start, top.offset + item.range.end);
                    if item.kind == NestedKind::Mod {
                        // A named child module has its own path scope.
                        return Some(SurfaceWhy::NotRead { call: at });
                    }
                    if owned_len >= MAX_FRAMES {
                        return Some(SurfaceWhy::Deep { call: at });
                    }
                    let inner = with alloc = self.alloc { scan(own) };
                    if inner.surface_by_text {
                        return Some(SurfaceWhy::Text);
                    }
                    next_frame = Some(OwnedFrame {
                        text: own,
                        locals: Locals::index(own, &inner, self.alloc),
                        nested: inner,
                        offset: top.offset + item.range.start,
                        outer: (item.block, item.range.start),
                        next_item: 0,
                        calls_done: false,
                    });
                    break;
                }
            }
            if let Some(frame) = next_frame {
                owned.push(frame);
            } else {
                owned.pop();
            }
        }
    }

    /// Why the call `call` of frame `here` makes the body a surface body.
    fn call(&mut self, frames: &[Frame<'a, '_, '_>], here: usize, block: Option<u32>, call: &NestedCall) -> Option<SurfaceWhy> {
        let f = frames[here];
        let range = Range::new(f.offset + call.range.start, f.offset + call.range.end);
        let Some((path, inert)) = call_path(f.text, call, self.alloc) else { return Some(SurfaceWhy::NotRead { call: range }) };
        if !inert {
            return Some(SurfaceWhy::NotRead { call: range });
        }
        let at = At { frame: here, block, pos: call.range.start };
        let effect = self.effect_at(frames, at, path);
        if effect.emits_surface {
            return Some(SurfaceWhy::Emits { call: range });
        }
        if effect.binds_at_top {
            return Some(SurfaceWhy::Binds { call: range });
        }
        let offset = f.offset;
        let alloc = self.alloc;
        let mark = input_mark(
            f.text,
            call,
            &mut |p: WrittenPath<'a>, _: Range| {
                let e = self.effect_at(frames, at, p);
                !e.emits_surface && !e.binds_at_top
            },
            alloc,
        )?;
        let at = match mark {
            InputMark::ItemWord(_) => InputAt::ItemWord,
            InputMark::Attribute => InputAt::Attribute,
            InputMark::Call(r) => InputAt::Call(Range::new(offset + r.start, offset + r.end)),
            InputMark::Unread => InputAt::Unread,
        };
        Some(SurfaceWhy::Input { call: range, at })
    }

    /// The effect of the macro `path` names, read at `at`.
    fn effect_at(&mut self, frames: &[Frame<'a, '_, '_>], at: At, path: WrittenPath<'a>) -> MacroEffect {
        if self.plant == Plant::SkipEffect {
            return path.segments().last().map_or(MacroEffect::ANY, |&n| builtin_effect(n));
        }
        self.effect_of(frames, at, path, 0)
    }

    fn effect_of(&mut self, frames: &[Frame<'a, '_, '_>], at: At, path: WrittenPath<'a>, depth: u32) -> MacroEffect {
        if depth > MAX_USE_DEPTH {
            return MacroEffect::ANY;
        }
        let segments = path.segments();
        let Some(&first) = segments.first() else { return MacroEffect::ANY };
        if path.kind != PathKind::Plain {
            // `crate::`, `self::`, `super::`, `::`: a block is no module, so these are read at
            // the body's module (the Reference, "Paths", "Path qualifiers").
            return self.module_effect(path, MacroEffect::ANY);
        }
        let single = segments.len() == 1;
        if single && depth == 0 {
            if let Some(effect) = self.textual(frames, at, first) {
                return effect;
            }
        }
        // Path-based: each block around the call, innermost first, through the frames.
        let mut found: Option<MacroEffect> = None;
        let mut point = Some(at);
        let name = if single { LocalName::Macro(unraw(first)) } else { LocalName::Type(unraw(first)) };
        let mut misses = 0;
        while let Some(p) = point {
            let Some(&f) = frames.get(p.frame) else { break };
            let mut block = p.block;
            while let Some(start) = block {
                let pos = f.nested.blocks[idx(start)].open;
                let named = f.locals.nearest(name, pos);
                let glob = f.locals.nearest(LocalName::Glob, pos);
                let Some(b) = named.max(glob).max(f.locals.nearest(LocalName::Unread, pos)) else { break };
                match self.block_binding(frames, p.frame, b, path, single, depth) {
                    Binding::None => {
                        // Only a glob that does not supply this name can miss.
                        // Bound repeated misses just like chained imports.
                        misses += 1;
                        if misses > MAX_USE_DEPTH {
                            return MacroEffect::ANY;
                        }
                        block = f.nested.blocks[idx(b)].parent;
                    }
                    Binding::Some(effect) => {
                        found = Some(effect);
                        break;
                    }
                }
            }
            if found.is_some() {
                break;
            }
            point = (p.frame > 0).then(|| At { frame: p.frame - 1, block: Some(f.outer.0), pos: f.outer.1 });
        }
        match found {
            // A one-segment name bound in a block may still be read in the module's textual
            // scope first (a `macro_rules!` before the fn): both readings, joined.
            Some(effect) if single && depth == 0 => {
                effect.or(self.module_effect(path, MacroEffect::NONE))
            }
            Some(effect) => effect,
            None if single && depth > 0 => {
                let module = self.names.macro_in(self.module, PathKind::SelfMod, segments);
                self.def_effect(module)
            }
            None => self.module_effect(path, MacroEffect::ANY),
        }
    }

    fn module_effect(&mut self, path: WrittenPath<'a>, absent: MacroEffect) -> MacroEffect {
        match self.names.macro_in_body(self.module, self.cut, path.kind, path.segments()) {
            Ok(Some(def)) => self.def_effect(Some(def)),
            Ok(None) => absent,
            Err(_) => MacroEffect::ANY,
        }
    }

    /// A definition's effect; nothing named, or no source, is [`MacroEffect::ANY`].
    fn def_effect(&mut self, def: Option<ItemKey>) -> MacroEffect {
        let Some(def) = def else { return MacroEffect::ANY };
        let Some(src) = self.names.source(def) else { return MacroEffect::ANY };
        let scratch = self.alloc;
        self.effects.of(self.names, def, src, scratch)
    }

    /// The body's own `macro_rules!` named `name` in textual scope at `at`: the one written
    /// last before it in a block around it, through the frames (a local item's text sees the
    /// definitions before the item). Cache its effect for the life of this frame.
    fn textual(&mut self, frames: &[Frame<'a, '_, '_>], at: At, name: &str) -> Option<MacroEffect> {
        let name = unraw(name);
        let mut point = Some(at);
        while let Some(p) = point {
            let &f = frames.get(p.frame)?;
            let nearest = p.block.and_then(|_| {
                f.locals.nearest(&[LocalName::Rule(name), LocalName::Unread], p.pos)
            });
            if let Some(b) = nearest {
                if f.locals.unread.binary_search(&b).is_ok() {
                    return Some(MacroEffect::ANY);
                }
                let rules = &f.locals.rules;
                let end = rules.partition_point(|r| (r.block, r.name, r.range.end) <= (b, name, p.pos));
                if let Some(rule) = rules[..end].last().filter(|r| (r.block, r.name) == (b, name)) {
                    if let Some(effect) = rule.effect.get() {
                        return Some(effect);
                    }
                    let mut h = Hasher::new("blaze-scope surface local macro 1");
                    h.update(&self.module.0.0).update(&(f.offset + rule.range.start).to_le_bytes()).update(rule.text.as_bytes());
                    let effect = self.effects.of_local(self.names, ItemKey(h.finish()), self.root, rule.text, self.alloc);
                    rule.effect.set(Some(effect));
                    return Some(effect);
                }
            }
            point = (p.frame > 0).then(|| At { frame: p.frame - 1, block: Some(f.outer.0), pos: f.outer.1 });
        }
        None
    }

    /// Imports resolve by path, even when the imported name has one segment.
    /// A textual rule at the use site does not participate in import resolution.
    fn block_binding(&mut self, frames: &[Frame<'a, '_, '_>], fi: usize, b: u32, path: WrittenPath<'a>, single: bool, depth: u32) -> Binding {
        let locals = frames[fi].locals;
        if locals.unread.binary_search(&b).is_ok() {
            return Binding::Some(MacroEffect::ANY);
        }
        let first = unraw(path.segments()[0]);
        let mut named = None;
        for &(_, _, local) in locals.bindings(b, first) {
            match local {
                Local::Macro if single => return Binding::Some(MacroEffect::ANY),
                Local::Type if !single => return Binding::Some(MacroEffect::ANY),
                Local::Macro | Local::Type => {}
                Local::Import(index) => {
                    if named.is_some() {
                        // Distinct namespaces may bind the same spelling. Only the
                        // full scope solver can decide which import supplies it.
                        return Binding::Some(MacroEffect::ANY);
                    }
                    named = Some(index);
                }
            }
        }
        if let Some(index) = named {
            let Some(through) = path.through(&locals.paths[index]) else { return Binding::Some(MacroEffect::ANY) };
            let at = At { frame: fi, block: Some(b), pos: 0 };
            return Binding::Some(self.effect_of(frames, at, through, depth + 1));
        }
        let globs = locals.bindings(b, "");
        let Some(&(_, _, binding)) = globs.first() else { return Binding::None };
        let glob = match binding {
            Local::Import(index) if globs.len() == 1 => locals.paths[index],
            Local::Import(_) | Local::Macro | Local::Type => return Binding::Some(MacroEffect::ANY),
        };
        // A plain glob may itself introduce a binding of the first segment
        // of its source. Only the block solver can prove that fixed point.
        if glob.kind == PathKind::Plain {
            return Binding::Some(MacroEffect::ANY);
        }
        let Some(module) = self.names.module_in(self.module, glob.kind, glob.segments()) else {
            return Binding::Some(MacroEffect::ANY);
        };
        let ns = if single { Namespace::Macros } else { Namespace::Types };
        if self.names.lookup(module, ns, first).is_none() {
            return Binding::None;
        }
        let def = self.names.macro_in(module, PathKind::SelfMod, path.segments());
        Binding::Some(self.def_effect(def))
    }
}

/// What one block binds a path's first segment to.
enum Binding {
    None,
    Some(MacroEffect),
}

#[cfg(test)]
mod tests {
    use core::cell::Cell;
    use std::vec::Vec;

    use blaze_id::{ContentId, ItemKey};
    use blaze_surface::{Namespace, PathKind, Range};

    use super::{BodyAt, BodyNames, FileSurface, Plant, SurfaceWhy, file_surface, file_surface_placed, surface_key, surface_key_placed};
    use crate::macro_effect::EffectNames;
    use crate::task::{MacroBody, MacroSrc};

    fn key(name: &str) -> ItemKey {
        ItemKey(ContentId::of("a surface test key", name.as_bytes()))
    }

    #[test]
    fn surface_key_tracks_body_text_across_source_shifts() {
        let root = key("root");
        let body = "{ impl Trait for Type {} }";
        let original = std::format!("fn f() {body}");
        let shifted = std::format!("{}// preceding comment\n{original}", "\n".repeat(100));
        let edited = shifted.replace("Type", "Next");
        let keyed = |text: &str| {
            let start = u32::try_from(text.find('{').expect("body start")).expect("body offset");
            let body = BodyAt { range: Range::new(start, u32::try_from(text.len()).expect("fixture length")), module: root };
            surface_key(root, text, &[body])
        };
        assert_eq!(keyed(&original), keyed(&shifted));
        assert_ne!(keyed(&original), keyed(&edited));
    }

    /// Two crates' finished names: `dep` (`format!`, an expression; `emits_impl!`, whose
    /// `$crate` callee writes an impl; `binds!`, a `macro_rules!` at the top) and `user`, whose
    /// root solved `use dep::emits_impl as format;` (so `format` there IS `emits_impl`) and
    /// `use dep::format as fmt_ok;`, and binds the crate name `dep`.
    struct World {
        names: Vec<(ItemKey, Namespace, &'static str, ItemKey)>,
        defs: Vec<(ItemKey, ItemKey, MacroSrc<'static>)>,
        cut_queries: Cell<u32>,
        member_cut: Option<u32>,
    }

    fn rules(name: &'static str, text: &'static str) -> MacroSrc<'static> {
        MacroSrc { name, body: MacroBody::Rules(text), module: key("dep"), export: true, local_inner: false, dollar_crate: None }
    }

    fn world() -> World {
        let dep = key("dep");
        let user = key("user");
        let export = key("dep::__export");
        let mut names = Vec::new();
        let mut defs = Vec::new();
        let mut def = |name: &'static str, src: MacroSrc<'static>, at: ItemKey| {
            names.push((at, Namespace::Macros, name, key(name)));
            defs.push((key(name), dep, src));
        };
        def("format", rules("format", "($($a:tt)*) => { $crate::__export::inner!($($a)*) }"), dep);
        def("inner", rules("inner", "($($a:tt)*) => { 0 }"), export);
        def("emits_impl", rules("emits_impl", "() => { $crate::__export::writes!() }"), dep);
        def("writes", rules("writes", "() => { { impl $crate::Marker for u8 {} 0 } }"), export);
        def("binds", rules("binds", "() => { macro_rules! local { () => {} } }"), dep);
        names.push((dep, Namespace::Types, "__export", export));
        // The user crate's solved root: the rename, the plain name, the crate.
        names.push((user, Namespace::Macros, "format", key("emits_impl")));
        names.push((user, Namespace::Macros, "fmt_ok", key("format")));
        names.push((user, Namespace::Macros, "binds", key("binds")));
        names.push((user, Namespace::Macros, "emits_impl", key("emits_impl")));
        names.push((user, Namespace::Types, "dep", dep));
        World { names, defs, cut_queries: Cell::new(0), member_cut: Some(0) }
    }

    impl World {
        fn find(&self, module: ItemKey, ns: Namespace, name: &str) -> Option<ItemKey> {
            self.names.iter().find(|n| n.0 == module && n.1 == ns && n.2 == name).map(|n| n.3)
        }

        fn walk(&self, module: ItemKey, kind: PathKind, segments: &[&str], last: Namespace) -> Option<ItemKey> {
            let mut m = match kind {
                PathKind::Plain | PathKind::SelfMod => module,
                PathKind::Crate => key("user"),
                PathKind::Abs | PathKind::Super(_) | PathKind::DollarCrate(_) => return None,
            };
            let (&name, through) = segments.split_last()?;
            for s in through {
                m = self.find(m, Namespace::Types, s)?;
            }
            self.find(m, last, name)
        }
    }

    impl<'a> EffectNames<'a> for World {
        fn root_of(&self, def: ItemKey) -> Option<ItemKey> {
            self.defs.iter().find(|d| d.0 == def).map(|d| d.1)
        }
        fn lookup(&self, module: ItemKey, ns: Namespace, name: &'a str) -> Option<ItemKey> {
            self.find(module, ns, name)
        }
        fn source(&self, def: ItemKey) -> Option<MacroSrc<'a>> {
            self.defs.iter().find(|d| d.0 == def).map(|d| d.2)
        }
    }

    impl<'a> BodyNames<'a> for World {
        fn body_cut(&self, body: BodyAt, text: &'a str, _alloc: blaze_own::Alloc<'_>) -> Option<u32> {
            self.cut_queries.set(self.cut_queries.get() + 1);
            if text.starts_with("fn member") {
                return None;
            }
            Some(u32::from(body.range.start != 0))
        }

        fn owner_cut(&self, module: ItemKey, owner: ItemKey) -> Option<u32> {
            self.cut_queries.set(self.cut_queries.get() + 1);
            assert_eq!(module, key("user"));
            assert_eq!(owner, key("impl"));
            self.member_cut
        }

        fn macro_in_body(&self, module: ItemKey, cut: Option<u32>, kind: PathKind, segments: &[&'a str]) -> Result<Option<ItemKey>, crate::names::PathError> {
            if kind == PathKind::Plain && segments == ["ordered"] {
                return Ok(cut.map(|n| if n == 0 { key("format") } else { key("emits_impl") }));
            }
            Ok(self.macro_in(module, kind, segments))
        }

        fn macro_in(&self, module: ItemKey, kind: PathKind, segments: &[&'a str]) -> Option<ItemKey> {
            self.walk(module, kind, segments, Namespace::Macros)
        }
        fn module_in(&self, module: ItemKey, kind: PathKind, segments: &[&'a str]) -> Option<ItemKey> {
            self.walk(module, kind, segments, Namespace::Types)
        }
    }

    fn surface(text: &str, plant: Plant) -> FileSurface<'static> {
        let heap = blaze_own::testing::heap();
        let body = BodyAt { range: Range::new(0, u32::try_from(text.len()).unwrap_or(u32::MAX)), module: key("user") };
        file_surface(&world(), key("user"), text, &[body], plant, heap.alloc())
    }

    fn why(text: &str) -> Option<SurfaceWhy> {
        surface(text, Plant::None).rows.first().map(|r| r.why)
    }

    #[test]
    fn member_owner_places_the_call_and_records_its_prefix() {
        let mut names = world();
        let alloc = blaze_own::testing::heap().alloc();
        let text = "impl T { fn member() { ordered!(); } }";
        let module = key("user");
        let start = u32::try_from(text.find("fn member").expect("member")).expect("short file");
        let end = u32::try_from(text.len() - 2).expect("short file");
        let body = BodyAt { module, range: Range::new(start, end) };
        let unplaced = file_surface(&names, module, text, &[body], Plant::None, alloc);
        assert!(unplaced.is_surface(0));
        let bodies = [body.with_owner(key("impl"))];
        let early = file_surface_placed(&names, module, text, &bodies, Plant::None, alloc);
        assert!(!early.is_surface(0));
        let explicit = file_surface_placed(&names, module, text, &[body.with_cut(0)], Plant::None, alloc);
        assert_eq!(early.reads.len(), explicit.reads.len() + 1);
        assert!(explicit.reads.iter().all(|read| early.reads.contains(read)));
        names.member_cut = Some(1);
        let late = file_surface_placed(&names, module, text, &bodies, Plant::None, alloc);
        assert!(late.is_surface(0));
        assert!(early.reads.iter().any(|a| late.reads.iter().any(|b| a.question == b.question && a.answer != b.answer)));
        names.member_cut = None;
        let missing = file_surface_placed(&names, module, text, &bodies, Plant::None, alloc);
        assert!(missing.is_surface(0));
        assert_ne!(missing.reads_digest(), unplaced.reads_digest());
        assert_eq!(names.cut_queries.get(), 4);
    }

    #[test]
    fn supplied_cuts_straddle_a_textual_rule_without_placement_queries() {
        let names = world();
        let module = key("user");
        let text = "fn member() { ordered!(); }";
        let body = BodyAt { module, range: Range::new(0, u32::try_from(text.len()).expect("short body")) };
        let bodies = [body.with_cut(0), body.with_cut(1)];
        let record = file_surface_placed(&names, module, text, &bodies, Plant::None, blaze_own::testing::heap().alloc());
        assert!(!record.is_surface(0));
        assert!(record.is_surface(1));
        assert_eq!(names.cut_queries.get(), 0);
    }

    #[test]
    fn placement_and_payload_are_part_of_the_surface_key() {
        let module = key("user");
        let body = BodyAt { module, range: Range::new(0, 2) };
        let inputs = [body.placed(), body.with_owner(key("impl")), body.with_owner(key("trait")), body.with_cut(0), body.with_cut(1)];
        for (i, &input) in inputs.iter().enumerate() {
            let digest = surface_key_placed(module, "{}", &[input]);
            assert_ne!(digest, surface_key(module, "{}", &[body]));
            for &prior in &inputs[..i] {
                assert_ne!(digest, surface_key_placed(module, "{}", &[prior]));
            }
        }
    }

    #[test]
    fn module_textual_order_is_shared_by_nested_calls_in_one_body() {
        let first = "fn f() { fn inner() { ordered!(); } }";
        let text = "fn f() { fn inner() { ordered!(); } }fn g() { ordered!(); }";
        let split = u32::try_from(first.len()).expect("short body");
        let module = key("user");
        let bodies = [
            BodyAt { module, range: Range::new(0, split) },
            BodyAt { module, range: Range::new(split, u32::try_from(text.len()).expect("short file")) },
        ];
        let record = file_surface(&world(), module, text, &bodies, Plant::None, blaze_own::testing::heap().alloc());
        assert!(!record.is_surface(0));
        assert!(record.is_surface(1));
    }

    #[test]
    fn nested_scopes_restore_textual_and_path_bindings_on_exit() {
        assert_eq!(why("fn f() { { macro_rules! fmt_ok { () => { impl X for Y {} } } } fmt_ok!(); }"), None);
        assert!(why("fn f() { { use dep::format as emits_impl; emits_impl!(); } emits_impl!(); }").is_some());
        let mut text = std::string::String::from("fn f() { use dep::format as ok;");
        for _ in 0..256 {
            text.push_str("{ ok!();");
        }
        for _ in 0..256 {
            text.push('}');
        }
        text.push('}');
        assert_eq!(why(&text), None);
    }

    #[test]
    fn head_calls_see_enclosing_scopes_but_never_their_own_body() {
        assert!(why("const N: usize = emits_impl!();").is_some());
        assert_eq!(why("const N: usize = fmt_ok!();"), None);
        assert!(why("fn f(_: [u8; emits_impl!()]) { use dep::format as emits_impl; }").is_some());
        assert!(why("fn f() { use dep::emits_impl as fmt_ok; const N: usize = fmt_ok!(); }").is_some());
        assert!(why("fn f() { fmt_ok!(").is_some());
    }

    #[test]
    fn textual_order_and_imports_have_distinct_lookup_rules() {
        assert_eq!(why("fn f() { macro_rules! m { () => { 1 } } m!(); m!(); macro_rules! m { () => { impl X for Y {} } } }"), None);
        assert!(why("fn f() { macro_rules! r#fmt_ok { () => { impl X for Y {} } } fmt_ok!(); }").is_some());
        assert!(why("fn f() { #[cfg(any())] macro_rules! emits_impl { () => { 1 } } emits_impl!(); }").is_some());
        assert!(why("fn f() { macro_rules! emits_impl { () => { 1 } } use emits_impl as e; e!(); }").is_some());
        assert_eq!(why("fn f() { macro_rules! fmt_ok { () => { impl X for Y {} } } use fmt_ok as e; e!(); }"), None);
        assert!(why("fn f() { use dep::emits_impl as r#fmt_ok; fmt_ok!(); }").is_some());
    }

    #[test]
    fn each_surface_case_and_its_twin() {
        assert_eq!(why("fn f() { impl T for X {} }"), Some(SurfaceWhy::Text));
        assert_eq!(why("fn f() { struct S; let s = S; }"), None, "twin: a block struct alone");
        assert!(matches!(why("fn f() { emits_impl!(); }"), Some(SurfaceWhy::Emits { .. })));
        assert_eq!(why("fn f() { fmt_ok!(); }"), None, "twin: a format!-shaped definition");
        assert!(matches!(why("fn f() { binds!(); }"), Some(SurfaceWhy::Binds { .. })));
        assert!(matches!(why("fn f() { fmt_ok!(impl X for Y {}); }"), Some(SurfaceWhy::Input { .. })));
        assert_eq!(why("fn f() { fmt_ok!(1 + 2); }"), None, "twin: an expression input");
        assert!(matches!(why("fn f() { fmt_ok!(emits_impl!()); }"), Some(SurfaceWhy::Input { .. })));
        assert_eq!(why("fn f() { fmt_ok!(fmt_ok!(1)); }"), None, "twin: a nested call proven");
        assert!(matches!(why("fn f() { use dep::emits_impl as e; e!(); }"), Some(SurfaceWhy::Emits { .. })));
        assert_eq!(why("fn f() { use dep::format as e; e!(); }"), None, "twin: a block use of a safe macro");
        assert!(matches!(why("fn f() { macro_rules! m { () => { impl X for Y {} } } m!(); }"), Some(SurfaceWhy::Emits { .. })));
        assert_eq!(why("fn f() { macro_rules! m { () => { 1 } } m!(); }"), None, "twin: a local macro writing an expression");
        assert!(matches!(why("fn f() { fn inner() { emits_impl!(); } inner(); }"), Some(SurfaceWhy::Emits { .. })));
        assert_eq!(why("fn f() { fn inner() { fmt_ok!(); } inner(); }"), None, "twin: a safe call in a local fn");
        assert!(matches!(why("fn f() { nothing_named!(); }"), Some(SurfaceWhy::Emits { .. })), "a path naming nothing may do anything");
    }

    /// D189's proof (2): `use dep::emits_impl as format; fn g() { format!(); }` is a surface
    /// body: the module's solved names bind `format` to `emits_impl`. THE PLANTED BUG: the
    /// pass judging the call by its name (`Plant::SkipEffect`: `format` is a builtin's name
    /// whose effect is NONE) misses it, so this test fails under it. The record is the same
    /// for the same input, its reads sorted and not empty. Prints nothing.
    #[test]
    fn a_renamed_macro_is_read_by_its_definition() {
        let text = "fn g() { format!(); }";
        let real = surface(text, Plant::None);
        assert!(real.is_surface(0), "format! is emits_impl!: {:?}", real.rows);
        assert!(matches!(real.rows[0].why, SurfaceWhy::Emits { .. }));
        let planted = surface(text, Plant::SkipEffect);
        assert!(!planted.is_surface(0), "the planted bug must miss it, or this test proves nothing");
        let again = surface(text, Plant::None);
        assert_eq!(again.rows.as_slice(), real.rows.as_slice());
        assert_eq!(again.reads_digest(), real.reads_digest(), "the read list is deterministic");
        assert!(!real.reads.is_empty() && real.reads.windows(2).all(|w| w[0] < w[1]), "reads sorted, without repeats");
    }
}
