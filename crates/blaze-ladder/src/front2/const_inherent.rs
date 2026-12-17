//! Inherent constant leaves of a head's constant expression: `[u8; InlineExtension::MAX]` (http's
//! `struct InlineExtension([u8; InlineExtension::MAX], u8)`), `[u8; Self::MAX_SIZE]` (const-oid's
//! `ObjectIdentifier`), `-> [u8; Self::ENCODED_LEN]` (a method of the impl that declares it),
//! `<W>::N * 8`.
//!
//! The Reference, "Array types": "The size is a constant expression of type `usize`"; "Constant
//! evaluation", "Const context": array type length expressions are const contexts, and "Paths",
//! "`Self`": in an implementation `Self` "refers to the type being implemented"; in a struct
//! definition it is the struct. "Associated Items", "Associated Constants": an inherent impl's
//! `const NAME: T = e;` is a constant associated with the type. So the value of the leaf is the
//! value of THAT constant item: an impl member with its own key and its own body.
//!
//! Why here and not in the anonymous constant's own check ([`super::anon`]): checked as the
//! body `const _: usize = InlineExtension::MAX;`, the path's prefix is a type, and the checker
//! reads that type's whole row to find out whether `MAX` is one of its variants (blaze-typeck
//! rules/lit_path.rs, `Def::Adt`), which lowers its field types, which hold this very length:
//! the evaluation needed itself (census 14: "Self::MAX_SIZE: constant ..: a body it needs:
//! checking ..: the constant .. an array length names: Nested"). rustc keeps an ADT's variants
//! apart from its fields' types; here the leaf is answered without the type's row at all:
//!
//! 1. [`substitute`] finds each path `T::NAME` (and `<T>::NAME`) of the text whose prefix is
//!    `Self` naming a ground ADT, or a path the names library resolves to a struct, enum or
//!    union with no generic parameters; each is asked under its need key ([`need_key`]: the
//!    ADT's key and the name, nothing else, so every head that writes it shares one value),
//!    and the text is written with each answered leaf replaced by its value as a typed literal
//!    (`39usize`), as [`super::const_qpath`] writes a qualified leaf's;
//! 2. the driver's `check::eval_len` calls [`eval_asked`] (and the evaluator's work list
//!    calls [`first`], consts.rs `Consts::first`), which makes the type's inherent impl HEADERS
//!    (`Fill::Inherent`, the body check's own fill: an impl's header needs the type's generics,
//!    never its fields), finds the one associated constant of that name among them, and
//!    evaluates it by its own key (`Consts::value`, the one route a constant item's body takes).
//!
//! A leaf the type's inherent impls declare no constant for (a variant `E::A`, a trait's
//! constant), and a constant whose type is not `bool`, `char` or an integer (`Date::MIN:
//! Date` in `{ Date::MIN.to_julian_day() }`: no literal can stand for it), is NOT a leaf: the
//! text keeps it and the anonymous constant reads it as written (with that machine's own
//! refusal, by name, where it has none). Refused, each by name, filed TYPED in the table under
//! the need key ([`InherentFail`], read by [`refusal`]; the head is refused naming the leaf and
//! this): a refused inherent impl of the type (the constant may be in it), two inherent
//! constants of one name, a constant with no head or no type node, its evaluation's own
//! refusal, a leaf that needs itself. NOT taken (the head's refusal stays as before, by name):
//! `Self` that is generic or not an ADT (`impl<T> W<T> { fn f() -> [u8; Self::N] }` needs an
//! unevaluated const term in blaze-typeck's type form, which has none: owed), an absolute path.
//! More than [`MOST_LEAVES`] leaves in one store is refused by name (rule 18).

use blaze_id::ItemKey as LibKey;
use blaze_ids::ContentId;
use blaze_scope::body_macros::Prepares;
use blaze_own::{Alloc, String};
use crate::guarded::OwnedVec;
use blaze_typeck as tc;
use blaze_typeck::{ItemKey, Name, PNode, PTys, Shape};

use super::anon::prim_name;
use super::check::{Records, make_for};
use super::const_qpath::LeafTy;
use super::consts::{ConstFail, Consts, HeadEval, defining_layout};
use super::keys::{anon_const_key, checker_of};
use super::source::NamesSource;
use super::types::{Env, Heads, SelfTy};
use super::world_items::Fill;
use crate::resolve::{Kind, ResolveError, Target};

/// The most inherent leaves one store keeps (rule 18): past it a head is refused by name.
pub const MOST_LEAVES: usize = 512;

/// The most segments of a leaf's path (rule 18); a longer path is left in the text.
const MOST_SEGS: usize = 8;

/// The most candidate paths read in one expression (rule 18): past it the head is refused by
/// name ([`Stop::Full`]).
const MOST_IN_TEXT: usize = 32;

/// Where one leaf is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    /// Asked by a head; not answered yet.
    Asked,
    /// Being answered now (a head made meanwhile that asks it again needs itself).
    Running,
    /// Answered: its bits are in `Maps::const_bits` under the need key, of this type.
    Answered(LeafTy),
    /// The type's inherent impls declare no constant of that name: no leaf; the text keeps it.
    NotLeaf,
    /// Refused: the typed refusal is kept in the table ([`refusal`]).
    Refused,
}

/// One asked leaf.
#[derive(Clone, Copy, Debug)]
pub struct Entry {
    /// What `Why::NeedConst` and `Maps::const_bits` are keyed by ([`need_key`]).
    pub need: LibKey,
    /// The type's checker key.
    pub adt: ItemKey,
    /// The type's library key, where the leaf wrote a path (`None` for `Self`, whose type's
    /// key is filed already: its head is the one being made).
    pub lib: Option<LibKey>,
    /// The head's module: determines which traits are in scope when no inherent constant matches.
    pub module: LibKey,
    /// The enclosing trait impl's trait (when `Self::NAME` is written inside `impl Tr for T`).
    pub impl_trait: Option<LibKey>,
    pub name: Name,
    pub state: State,
}

/// The asked leaves, kept with the heads (`Maps::inherents`), at most [`MOST_LEAVES`] (rule
/// 18). In the store's allocator, never inline: a fixed array of `MOST_LEAVES` entries made
/// the heads `Store` some 70 KB by value, and its default, built on the stack in a debug build,
/// overflowed a test thread's stack (wave 1119, `engine_body_reads_memory_tests`).
pub struct Table {
    entries: OwnedVec<'static, Entry>,
    /// Each refused leaf's typed refusal, by need key: made at the first refusal, in the
    /// allocator of the store's type table (`PortableTys::alloc`), which the driver hands in.
    refusals: Option<OwnedVec<'static, (LibKey, InherentFail)>>,
}

impl Table {
    /// No leaf asked yet; the entries in `alloc` (the store's, `Maps::new_in`).
    pub fn new_in(alloc: Alloc<'static>) -> Table {
        Table { entries: OwnedVec::new_in(alloc), refusals: None }
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty() && self.refusals.as_ref().map_or(true, |v| v.is_empty())
    }

    pub fn clear(&mut self) {
        let Table { entries, refusals } = self;
        entries.clear();
        *refusals = None;
    }
}

/// Reads the typed refusal of the leaf `need` (`None`: not refused) with `f`, while the table
/// is borrowed: the head that wrote the leaf is refused naming the leaf and this.
pub fn refusal<R>(table: &core::cell::RefCell<Table>, need: LibKey, f: impl FnOnce(Option<&InherentFail>) -> R) -> R {
    let t = table.borrow();
    let found = t.refusals.as_ref().and_then(|v| v.as_slice().iter().find(|(k, _)| *k == need)).map(|(_, why)| why);
    f(found)
}

/// The leaf being evaluated now ([`State::Running`]) of the type `adt` whose name `declares`
/// says the impl being made declares: a constant of that impl whose type names it waits for
/// its value, and the impl's header is made without that constant's row (heads.rs
/// `Store::impl_`, `ConstWait`). `None`: no such leaf.
pub fn running_sibling(table: &core::cell::RefCell<Table>, adt: ItemKey, declares: &dyn Fn(Name) -> bool) -> Option<LibKey> {
    let t = table.borrow();
    t.entries.iter().find(|e| e.state == State::Running && e.adt == adt && declares(e.name)).map(|e| e.need)
}

impl Table {
    fn find(&self, need: LibKey) -> Option<&Entry> {
        self.entries.iter().find(|e| e.need == need)
    }

    fn set(&mut self, need: LibKey, state: State) {
        if let Some(e) = self.entries.iter_mut().find(|e| e.need == need) {
            e.state = state;
        }
    }

    /// Whether `need` is a leaf's need key asked here.
    pub fn has(&self, need: LibKey) -> bool {
        self.find(need).is_some()
    }

    /// The state of the leaf `need`, once asked.
    pub fn state(&self, need: LibKey) -> Option<State> {
        self.find(need).map(|e| e.state)
    }

    /// Keeps `entry` (one asked twice is kept once); `false` when the table is full.
    fn ask(&mut self, entry: Entry) -> bool {
        if self.has(entry.need) {
            return true;
        }
        if self.entries.len() == MOST_LEAVES {
            return false;
        }
        self.entries.push_in(entry);
        true
    }

    /// The `i`th entry still [`State::Asked`] at or after slot `from`, with its slot.
    fn next_asked(&self, from: usize) -> Option<(usize, Entry)> {
        self.entries.as_slice().get(from..)?.iter().enumerate().find(|(_, e)| e.state == State::Asked).map(|(j, e)| (from + j, *e))
    }
}

/// The need key of the associated constant leaf `NAME` of the type `adt` in `module` (with
/// optional enclosing `impl_trait` for `Self::NAME` in a trait impl): a function of all four
/// inputs so heads in different modules with different traits in scope never collide (rule 21).
/// Bytes 0..8 keep `adt`'s crate prefix (as `anon_const_key` does) so `tables/task.rs` and the
/// names library always resolve its crate in multi-crate workspaces.
pub fn need_key(adt: ItemKey, module: LibKey, impl_trait: Option<LibKey>, name: &str) -> LibKey {
    let base = anon_const_key(adt, name).0.to_be_bytes();
    let mut buf = [0u8; 16 + 32 + 1 + 32];
    let trait_bytes = impl_trait.map_or([0; 32], |tr| tr.0.0);
    let key = base.iter().chain(module.0.0.iter()).copied()
        .chain(core::iter::once(u8::from(impl_trait.is_some())))
        .chain(trait_bytes.iter().copied());
    for (dst, byte) in buf.iter_mut().zip(key) {
        *dst = byte;
    }
    let first = ContentId::of("blaze-ladder front2 inherent constant need 2a", &buf);
    let rest = ContentId::of("blaze-ladder front2 inherent constant need 2b", &buf);
    let mut bytes = [0u8; 32];
    let digest = base.iter().take(8).chain(first.0.iter().take(8)).chain(rest.0.iter());
    for (dst, src) in bytes.iter_mut().zip(digest) {
        *dst = *src;
    }
    blaze_id::ItemKey(ContentId(bytes))
}

/// The checker key of `Self` where it is an ADT with no generic arguments (a struct's own
/// definition, an inherent impl of a non-generic type and its members); `None` otherwise.
pub fn ground_self_adt(tys: PTys<'_>, env: &Env<'_>) -> Option<ItemKey> {
    let SelfTy::Ty(t, _) = env.self_ else { return None };
    match tys.get(t).copied()? {
        PNode::Adt(k, args) if args.len == 0 => Some(k),
        PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str | PNode::Never | PNode::Tuple(..)
        | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..)
        | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. }
        | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer
        | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..)
        | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => None,
    }
}

/// Why [`substitute`] has no text yet.
#[derive(Debug)]
pub enum Stop {
    /// A leaf has no value yet: the driver answers this need key (and every leaf asked with
    /// it) and the head is made again.
    Need(LibKey),
    /// The leaf at `start..end` was tried and refused: its typed refusal is read by
    /// [`refusal`] under `need`.
    Failed { start: usize, end: usize, need: LibKey },
    /// The leaf at `start..end` is asked while it is being answered: it needs itself.
    Cycle { start: usize, end: usize },
    /// The table holds [`MOST_LEAVES`] already, or the text has more than [`MOST_IN_TEXT`]
    /// candidate paths.
    Full,
}

/// One candidate: `prefix::NAME` at `start..end` of the text; `prefix` is `segs[..n - 1]`.
struct Candidate<'t> {
    start: usize,
    end: usize,
    segs: [&'t str; MOST_SEGS],
    n: usize,
}

/// Only identifier tokens can form segments. The parser keeps literals (including
/// their suffixes) and lifetimes indivisible, and reports original byte spans.
fn candidates<'t>(text: &'t str, out: &mut [Option<Candidate<'t>>; MOST_IN_TEXT]) -> Option<usize> {
    use parser::SyntaxKind as K;

    let lexed = parser::LexedStr::new(parser::Edition::CURRENT, text);
    let kind = |i: usize| (i < lexed.len()).then(|| lexed.kind(i));
    let significant = |from: usize| {
        (from..lexed.len()).find(|&j| !lexed.kind(j).is_trivia()).unwrap_or(lexed.len())
    };
    // The colons in `::` must be joint.
    let separator = |i: usize| kind(i) == Some(K::COLON) && kind(i + 1) == Some(K::COLON);
    let mut count = 0usize;
    let mut depth = 0u32;
    let mut no_struct_depth = None;
    let mut i = significant(0);
    while i < lexed.len() {
        let start = i;
        let token = lexed.kind(start);
        i = significant(start + 1);
        if matches!(token, K::L_PAREN | K::L_BRACK) {
            depth = depth.saturating_add(1);
        } else if matches!(token, K::R_PAREN | K::R_BRACK) {
            depth = depth.saturating_sub(1);
        } else if token == K::L_CURLY && no_struct_depth == Some(depth) {
            no_struct_depth = None;
        }
        let qualified = token == K::L_ANGLE;
        if !qualified && !token.is_any_identifier() {
            continue;
        }
        let previous = (0..start).rev().find(|&j| !lexed.kind(j).is_trivia());
        let prev = previous.map(|j| lexed.kind(j));
        let mut segment = start;
        if qualified {
            // A comparison or shift after an operand cannot open `<T>::N`.
            if prev.is_some_and(|k| {
                (k.is_any_identifier() && !matches!(k, K::IF_KW | K::WHILE_KW | K::MATCH_KW | K::RETURN_KW | K::BREAK_KW))
                    || k.is_literal() || matches!(k, K::R_PAREN | K::R_BRACK)
            }) {
                continue;
            }
            segment = i;
        } else if previous.is_some_and(|j| {
            // Exclude continuations of a path or field access, but keep
            // expressions after a field initializer colon or range operator.
            (j > 0 && separator(j - 1))
                || (prev == Some(K::DOT) && (j == 0 || kind(j - 1) != Some(K::DOT)))
        }) {
            continue;
        } else if matches!(lexed.text(start), "if" | "while" | "match") {
            // A trailing brace opens the branch, not a struct literal.
            no_struct_depth = Some(depth);
            continue;
        }

        let mut segs = [""; MOST_SEGS];
        let mut n = 0;
        let mut inside_angles = qualified;
        while kind(segment).is_some_and(K::is_any_identifier) {
            let word = text.get(lexed.text_range(segment))?;
            if n < MOST_SEGS {
                *segs.get_mut(n)? = word.strip_prefix("r#").unwrap_or(word);
            }
            n += 1;
            i = significant(segment + 1);
            if inside_angles && kind(i) == Some(K::R_ANGLE) {
                let after = significant(i + 1);
                if !separator(after) || !kind(significant(after + 2)).is_some_and(K::is_any_identifier) {
                    break;
                }
                inside_angles = false;
                segment = significant(after + 2);
            } else if separator(i) && (!qualified || inside_angles) {
                segment = significant(i + 2);
            } else {
                break;
            }
        }
        if inside_angles {
            // The second '<' in a shift may have consumed the right operand.
            // Leave the type prefix of <T as Trait>::N to trait resolution.
            if kind(i) != Some(K::AS_KW) || (start > 0 && kind(start - 1) == Some(K::L_ANGLE)) {
                i = significant(start + 1);
            }
            continue;
        }
        if !(2..=MOST_SEGS).contains(&n) || separator(i)
            || kind(i) == Some(K::L_PAREN)
            || (kind(i) == Some(K::BANG) && kind(i + 1) != Some(K::EQ))
            || (kind(i) == Some(K::L_CURLY) && no_struct_depth != Some(depth))
        {
            continue;
        }
        *out.get_mut(count)? = Some(Candidate {
            start: lexed.text_start(start),
            end: lexed.text_range(segment).end,
            segs,
            n,
        });
        count += 1;
    }
    Some(count)
}

/// The type a candidate's prefix names, if it is one a leaf is answered for: its checker key
/// and its library key (`None` for `Self`).
fn leaf_type<H: Heads + ?Sized>(heads: &H, resolve: &dyn Fn(bool, &[&str]) -> Result<Target, ResolveError>, self_adt: Option<ItemKey>, prefix: &[&str]) -> Option<(ItemKey, Option<LibKey>)> {
    if prefix == ["Self"] {
        return self_adt.map(|k| (k, None));
    }
    if prefix.iter().any(|s| *s == "Self") {
        return None;
    }
    let found = resolve(false, prefix).ok()?;
    if usize::try_from(found.consumed).ok()? != prefix.len() || !matches!(found.kind, Kind::Struct | Kind::Enum | Kind::Union) {
        return None;
    }
    match heads.adt_generics(found.key) {
        // `W::N` with `W<T>`: not a ground type as written.
        Some((n, _)) if n != 0 => None,
        Some(_) | None => Some((checker_of(found.key), Some(found.key))),
    }
}

/// `text` with every answered inherent leaf replaced by its value (a typed literal).
/// `Ok(None)`: the text has no leaf (or only ones that are none: [`State::NotLeaf`]), or these
/// heads have no evaluator behind them ([`Heads::inherent_leaves`] is `None`): the text is then
/// read as written. `resolve` reads a path in the head's module, in the type namespace;
/// `self_adt` is [`ground_self_adt`].
pub fn substitute<'a, H: Heads + ?Sized>(
    heads: &H,
    resolve: &dyn Fn(bool, &[&str]) -> Result<Target, ResolveError>,
    self_adt: Option<ItemKey>,
    module: LibKey,
    impl_trait: Option<LibKey>,
    text: &str,
    alloc: Alloc<'a>,
) -> Result<Option<String<Alloc<'a>>>, Stop> {
    substitute_mapped(heads, resolve, self_adt, module, impl_trait, text, alloc, None)
}

/// [`substitute`], optionally recording each leaf replacement's byte mapping into `edits`
/// so head-level anonymous constants keep their enclosing item's block coordinates.
#[expect(clippy::too_many_arguments, reason = "module and enclosing trait scope leaf lookup")]
pub fn substitute_mapped<'a, H: Heads + ?Sized>(
    heads: &H,
    resolve: &dyn Fn(bool, &[&str]) -> Result<Target, ResolveError>,
    self_adt: Option<ItemKey>,
    module: LibKey,
    impl_trait: Option<LibKey>,
    text: &str,
    alloc: Alloc<'a>,
    mut edits: Option<&mut crate::guarded::Covariant<'static, blaze_own::cap::Vec<super::anon::TextEdit>>>,
) -> Result<Option<String<Alloc<'a>>>, Stop> {
    let Some(table) = heads.inherent_leaves() else { return Ok(None) };
    const EMPTY: Option<Candidate<'static>> = None;
    let mut found: [Option<Candidate<'_>>; MOST_IN_TEXT] = [EMPTY; MOST_IN_TEXT];
    let Some(count) = candidates(text, &mut found) else { return Err(Stop::Full) };
    let mut out = String::new_in(alloc);
    let mut copied = 0usize;
    let mut first_need: Option<LibKey> = None;
    let mut any = false;
    for c in found.get(..count).ok_or(Stop::Full)?.iter().flatten() {
        let (&name, prefix) = c.segs.get(..c.n).and_then(|s| s.split_last()).ok_or(Stop::Full)?;
        let Some((adt, lib)) = leaf_type(heads, resolve, self_adt, prefix) else { continue };
        let leaf_trait = if prefix == ["Self"] { impl_trait } else { None };
        let need = need_key(adt, module, leaf_trait, name);
        let state = table.borrow().state(need);
        match state {
            Some(State::Answered((ty, layout))) => {
                let Some(bits) = heads.const_bits(need) else { continue };
                let Some(before) = text.get(copied..c.start) else { return Ok(None) };
                out.push_str(before);
                let sub_start = out.len();
                if !super::const_qpath::push_literal(&mut out, ty, bits, layout) {
                    return Ok(None);
                }
                let sub_end = out.len();
                if let Some(edits) = edits.as_deref_mut() {
                    if let (Ok(sub_start), Ok(sub_end), Ok(orig_start), Ok(orig_end)) = (
                        u32::try_from(sub_start),
                        u32::try_from(sub_end),
                        u32::try_from(c.start),
                        u32::try_from(c.end),
                    ) {
                        with alloc = edits.get().1 {
                            edits.push(super::anon::TextEdit { sub_start, sub_end, orig_start, orig_end });
                        }
                    }
                }
                copied = c.end;
                any = true;
            }
            Some(State::NotLeaf) => {}
            Some(State::Running) => return Err(Stop::Cycle { start: c.start, end: c.end }),
            Some(State::Refused) => return Err(Stop::Failed { start: c.start, end: c.end, need }),
            Some(State::Asked) => {
                first_need = first_need.or(Some(need));
            }
            None => {
                if !table.borrow_mut().ask(Entry { need, adt, lib, module, impl_trait: leaf_trait, name: Name::of(name), state: State::Asked }) {
                    return Err(Stop::Full);
                }
                first_need = first_need.or(Some(need));
            }
        }
    }
    if let Some(need) = first_need {
        return Err(Stop::Need(need));
    }
    if !any {
        return Ok(None);
    }
    let Some(tail) = text.get(copied..) else { return Ok(None) };
    out.push_str(tail);
    Ok(Some(out))
}

/// Why a leaf is refused.
#[derive(Debug)]
pub enum InherentFail {
    /// Making the type's inherent impl headers failed.
    Fill { adt: ItemKey, error: super::check::CheckFail },
    /// The type's library key has no checker key of its own (rule 21).
    Key { adt: LibKey, clash: super::keys::KeyClash },
    /// An inherent impl of the type is refused (its own refusal is the impl index's gap of
    /// the type, `Buckets::inherent_gap`): the constant may be declared in it.
    /// `why` is the gap's own words (`Buckets::inherent_gap`), printed with it (rule 19).
    RefusedImpl { adt: ItemKey, impl_: LibKey, why: std::boxed::Box<str> },
    /// The constant's own row was refused (its type), by why: a constant whose type needs
    /// its own value (the Reference, "Constant evaluation": "Recursively defining constants is
    /// not allowed") or any other refusal of that row alone (heads.rs `Store::impl_const`).
    OwnRow { constant: ItemKey, why: std::boxed::Box<str> },
    /// The inherent impls were made and the index holds no answer for the type.
    NoAnswer { adt: ItemKey },
    /// Two inherent impls of the type declare a constant of the name (E0592).
    Two { adt: ItemKey, a: ItemKey, b: ItemKey },
    /// The constant has no signature row, or its type no node (a constant of a type that is
    /// not `bool`, `char` or an integer is no leaf at all: `find`).
    Type { constant: ItemKey },
    /// Its value is not an integer of at most 16 bytes.
    NotInteger { constant: ItemKey },
    /// Its evaluation's own refusal.
    Eval { constant: ItemKey, error: ConstFail },
    /// It was asked while no constant evaluator is at hand.
    NoEvaluator { need: ItemKey },
}

impl core::fmt::Display for InherentFail {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            InherentFail::Fill { adt, error } => write!(f, "the inherent impls of the type {adt:?}: {error}"),
            InherentFail::Key { adt, clash } => write!(f, "the type {adt:?}: {clash}"),
            InherentFail::RefusedImpl { adt, impl_, why } => write!(f, "the inherent impl {impl_:?} of the type {adt:?} is refused, and the constant may be declared there: {why}"),
            InherentFail::OwnRow { constant, why } => write!(f, "the inherent constant {constant:?}: its own head was refused: {why}"),
            InherentFail::NoAnswer { adt } => write!(f, "the inherent impls of the type {adt:?} were made and the impl index holds no answer for it"),
            InherentFail::Two { adt, a, b } => write!(f, "two inherent impls of the type {adt:?} declare a constant of this name ({a:?}, {b:?}): E0592"),
            InherentFail::Type { constant } => write!(f, "the inherent constant {constant:?} has no signature row, or its type no node in the records' table"),
            InherentFail::NotInteger { constant } => write!(f, "the inherent constant {constant:?}: its value is not an integer of at most 16 bytes"),
            InherentFail::Eval { constant, error } => write!(f, "the inherent constant {constant:?}: {error}"),
            InherentFail::NoEvaluator { need } => write!(f, "the inherent constant leaf {need:?} is asked where no constant evaluator is at hand"),
        }
    }
}

/// Resolved associated constant leaf: either an inherent impl's constant or an in-scope trait
/// impl's associated constant.
enum FoundConst {
    Inherent { constant: ItemKey, ty: LeafTy },
    Trait { declared: ItemKey, self_node: PNode, ty: LeafTy },
}

/// Whether `error` is a `ConstFail::Nested` wrapped in a `CheckFail::Const` (so the evaluator's
/// work list must evaluate that inner constant first instead of filing a refusal).
fn is_fill_nested(error: &super::check::CheckFail) -> bool {
    matches!(error, super::check::CheckFail::Const { error: ce, .. } if matches!(**ce, ConstFail::Nested { .. }))
}

/// The associated constant `name` of `adt`: first an inherent impl's constant, then (if no
/// inherent constant and no enum variant of that name exists) a uniquely applicable in-scope
/// trait's associated constant on `adt`. `None` when none applies or its type is not primitive.
fn find<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    e: Entry,
    eval_const: &mut dyn FnMut(&mut Records<'_, 'n, S>, LibKey) -> Result<(), ConstFail>,
) -> Result<Option<FoundConst>, InherentFail> {
    if let Some(lib) = e.lib {
        // Filed in the key map, as a qualified leaf's type is (const_qpath.rs `eval_one`), so
        // the inherent fill finds the type's crate.
        r.keys.item(lib).map_err(|clash| InherentFail::Key { adt: lib, clash })?;
        // `W::N` whose head was not made when the leaf was asked: a generic `W` is no leaf.
        if r.store.maps.adt_generics(lib).is_some_and(|(n, _)| n != 0) {
            return Ok(None);
        }
    }
    let shape = Shape::Adt(e.adt);
    make_for(r, Fill::Inherent(shape, e.name), checker_of(e.need)).map_err(|error| InherentFail::Fill { adt: e.adt, error })?;
    let Some(b) = r.buckets.as_ref() else { return Err(InherentFail::NoAnswer { adt: e.adt }) };
    if let Some((impl_, why)) = b.inherent_gap(shape, e.name) {
        return Err(InherentFail::RefusedImpl { adt: e.adt, impl_, why });
    }
    let items = b.inherent(shape, e.name).ok_or(InherentFail::NoAnswer { adt: e.adt })?;
    // A constant is counted by its key: two entries of one key are one constant.
    let mut consts = items.iter().filter(|a| matches!(a.kind, tc::AssocKind::Const));
    if let Some(one) = consts.next() {
        if let Some(other) = consts.find(|a| a.item != one.item) {
            return Err(InherentFail::Two { adt: e.adt, a: one.item, b: other.item });
        }
        let constant = one.item;
        // `Store::impl_` defers any associated constant whose head hits `Why::NeedConst` while
        // any constant of the same impl is `State::Running` — including this constant itself when
        // its own type names an external constant (e.g. `impl Stage { pub const ALL: [Stage;
        // STAGES] = ... }` needing module const `STAGES`). Resolve those waits now before
        // treating `fn_gaps` as a refusal.
        if !r.store.fns.contains_key(&constant)
            && matches!(r.store.fn_gaps.get(&constant), Some(super::types::Why::NeedConst(c, _)) if *c != e.need)
        {
            let mut deferred_err = None;
            remake_waiting(r, e.need, Some((constant, &mut deferred_err)), eval_const)
                .map_err(|error| InherentFail::Eval { constant, error })?;
            if let Some(error) = deferred_err {
                return Err(InherentFail::Eval { constant, error });
            }
        }
        // A row refused alone (its impl's head made without it: heads.rs `Store::impl_`) is that
        // refusal, by its words, never "no signature row".
        if !r.store.fns.contains_key(&constant) {
            if let Some(why) = r.store.fn_gaps.get(&constant) {
                return Err(InherentFail::OwnRow { constant, why: std::format!("{why:?}").into_boxed_str() });
            }
        }
        let head = r.store.fns.get(&constant).ok_or(InherentFail::Type { constant })?;
        let ty = r.store.tys.view().node(head.output).map_err(|_| InherentFail::Type { constant })?;
        // A constant of any other type (time's `Date::MIN: Date` in `ri32<{
        // Date::MIN.to_julian_day() }, ..>`) has no literal to stand in the text: it is no leaf,
        // and the whole expression is the anonymous constant's, which reads the constant as a
        // value of its type and goes on.
        if prim_name(ty).is_none() {
            return Ok(None);
        }
        let layout = defining_layout(r, constant).map_err(|error| InherentFail::Eval { constant, error })?;
        return Ok(Some(FoundConst::Inherent { constant, ty: (ty, layout) }));
    }
    // No inherent constant of that name: check if `e.adt` is an enum with a variant named `e.name`
    // (variants shadow trait associated items, and reading `names.variants` does not lower fields).
    let adt_lib = e.lib.or_else(|| r.keys.library_in(r.names, e.adt));
    if let Some(lib) = adt_lib {
        if let Some(vs) = r.names.variants(lib) {
            if vs.iter().any(|v| Name::of(v.name) == e.name) {
                return Ok(None);
            }
        }
    }
    // Fall back to associated constants of in-scope traits implemented for `e.adt` (and the
    // enclosing trait impl's trait when `Self::NAME` is written inside a trait impl).
    let alloc = r.store.work_alloc();
    let Ok(traits) = r.names.traits_in_scope(e.module, alloc) else {
        return Ok(None);
    };
    // The names query already returns sorted, distinct keys. Splice in the
    // enclosing trait without growing or re-sorting the producer's buffer.
    let (at, extra) = match e.impl_trait {
        Some(tr) => match traits.binary_search(&tr) {
            Ok(_) => (traits.len(), None),
            Err(at) => (at, Some(tr)),
        },
        None => (traits.len(), None),
    };
    let self_node = PNode::Adt(e.adt, tc::List::EMPTY);
    let mut matched: Option<(ItemKey, PNode)> = None;
    let mut non_prim_match = false;
    for tr_lib in traits.iter().take(at).copied().chain(extra).chain(traits.iter().skip(at).copied()) {
        if !super::member_names::may_declare(r.names, tr_lib, e.name) {
            continue;
        }
        for want in [super::heads::Want::Head(tr_lib), super::heads::Want::Members(tr_lib)] {
            if let Err(error) = make_for(r, Fill::Store(want), checker_of(e.need)) {
                if super::consts::check_infra_head_error(&error).is_some() || is_fill_nested(&error) {
                    return Err(InherentFail::Fill { adt: e.adt, error });
                }
                continue;
            }
        }
        let tr_ck = r.keys.item(tr_lib).map_err(|clash| InherentFail::Key { adt: tr_lib, clash })?;
        let Some(th) = r.store.maps.traits.get(&tr_lib) else { continue };
        if th.generics != 1 {
            continue;
        }
        let Some(declared) = r.store.trait_defs.probe(tr_ck).loaded().and_then(|d| d.consts.iter().find(|(n, _)| *n == e.name).map(|&(_, k)| k)) else {
            continue;
        };
        if let Err(error) = make_for(r, Fill::Impls(tr_ck, shape, super::buckets::Seen::Program), checker_of(e.need)) {
            if super::consts::check_infra_head_error(&error).is_some() || is_fill_nested(&error) {
                return Err(InherentFail::Fill { adt: e.adt, error });
            }
            continue;
        }
        let mut ground = tc::PortableTys::new_in(alloc);
        let Ok(self_arg) = ground.intern(self_node) else { continue };
        let Ok(args) = ground.intern_list(&[self_arg]) else { continue };
        match super::const_select::select_made(r, declared, tr_ck, args, &mut ground, alloc) {
            Ok(_) => {
                let Some(head) = r.store.fns.get(&declared) else { continue };
                let Ok(ty) = r.store.tys.view().node(head.output) else { continue };
                if prim_name(ty).is_none() {
                    non_prim_match = true;
                    continue;
                }
                match matched {
                    None => matched = Some((declared, ty)),
                    Some((prev, _)) if prev == declared => {}
                    Some((prev, _)) => return Err(InherentFail::Two { adt: e.adt, a: prev, b: declared }),
                }
            }
            Err(ConstFail::NoImplConst { .. }) => {}
            Err(err) if err.infra_head_error().is_some() || super::const_open::needed_first(&err).is_some() => {
                return Err(InherentFail::Eval { constant: declared, error: err });
            }
            Err(_) => {}
        }
    }
    if non_prim_match && matched.is_none() {
        return Ok(None);
    }
    let Some((declared, ty)) = matched else { return Ok(None) };
    let layout = defining_layout(r, declared).map_err(|error| InherentFail::Eval { constant: declared, error })?;
    Ok(Some(FoundConst::Trait { declared, self_node, ty: (ty, layout) }))
}

/// The most need/const-eval steps one waiting impl constant may take when remade after its
/// waited-on sibling leaf finishes (rule 18).
const MOST_REMAKE_STEPS: u32 = 64;

/// Ensures a waiting impl constant's dependency, returning only a program refusal for filing.
fn ensure_for_remake<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    item: ItemKey,
    dep: LibKey,
    steps: &mut u32,
    eval_const: &mut dyn FnMut(&mut Records<'_, 'n, S>, LibKey) -> Result<(), ConstFail>,
) -> Result<Option<super::types::Why>, ConstFail> {
    use super::heads::HeadError;
    use super::types::Why;
    loop {
        match r.store.ensure(r.names, r.keys, super::heads::Want::Head(dep)) {
            Ok(()) => return Ok(None),
            Err(error) if super::consts::head_infra_error(&error).is_some() => {
                return Err(ConstFail::Body { item, error: super::body::BodyError::Head { item: dep, error } });
            }
            Err(HeadError::Item(_, why)) if *steps < MOST_REMAKE_STEPS => {
                let Why::NeedConst(c, range) = *why else { return Ok(Some(*why)) };
                *steps += 1;
                if let Err(err) = eval_const(r, c) {
                    if err.infra_head_error().is_some() {
                        return Err(err);
                    }
                    return Ok(Some(Why::ConstPath(std::format!("{err}").into_boxed_str(), range)));
                }
            }
            Err(HeadError::Item(_, why)) => return Ok(Some(*why)),
            Err(err) => return Ok(Some(Why::Program(std::format!("{err}").into_boxed_str(), blaze_surface::Range::new(0, 0)))),
        }
    }
}

/// Remakes the impl constants that waited on the leaf `need` (`Store::const_waits`), evaluating
/// any anonymous or referenced constants (e.g. `[Row; Row::COUNT - 1]` -> `"6usize - 1"`) and
/// ensuring any heads their types need before filing each constant's `FnHead` or gap.
fn remake_waiting<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    need: LibKey,
    mut propagate_target: Option<(ItemKey, &mut Option<ConstFail>)>,
    eval_const: &mut dyn FnMut(&mut Records<'_, 'n, S>, LibKey) -> Result<(), ConstFail>,
) -> Result<(), ConstFail> {
    use super::types::Why;
    // Nested evaluation skips this leaf: it is Running during find, or already
    // answered/refused during file. Only Asked leaves start another remake.
    let due = r.store.pending_const_waits(need);
    for (mk, w) in due {
        let failed = |source| {
            let error = super::heads::HeadError::rows(super::heads::Want::Impl(w.impl_), source);
            ConstFail::Body { item: mk, error: super::body::BodyError::Head { item: w.impl_, error } }
        };
        let mut steps = 0u32;
        loop {
            let why = match r.store.remake_const(r.names, r.keys, w, mk) {
                Ok(()) => {
                    r.store.finish_const_wait(mk);
                    break;
                }
                Err(Why::Need(dep)) if steps < MOST_REMAKE_STEPS => {
                    steps += 1;
                    match ensure_for_remake(r, mk, dep, &mut steps, eval_const)? {
                        None => continue,
                        Some(why) => why,
                    }
                }
                Err(Why::NeedConst(c, range)) if steps < MOST_REMAKE_STEPS => {
                    steps += 1;
                    match eval_const(r, c) {
                        Ok(()) => continue,
                        Err(err) if err.infra_head_error().is_some() => return Err(err),
                        Err(err) => {
                            if let Some((target, out_err)) = propagate_target.as_mut() {
                                if *target == mk && super::const_open::needed_first(&err).is_some() {
                                    r.store.record_remake_refusal(mk, w, Why::NeedConst(c, range)).map_err(failed)?;
                                    **out_err = Some(err);
                                    break;
                                }
                            }
                            Why::ConstPath(std::format!("{err}").into_boxed_str(), range)
                        }
                    }
                }
                Err(why) => why,
            };
            if let Some(error) = super::consts::why_infra_head_error(&why, w.impl_) {
                return Err(ConstFail::Body { item: mk, error: super::body::BodyError::Head { item: w.impl_, error } });
            }
            r.store.record_remake_refusal(mk, w, why).map_err(failed)?;
            break;
        }
    }
    Ok(())
}

/// Files the outcome of one leaf: its value and type, or its refusal by name.
fn file<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    need: LibKey,
    out: Result<Option<(u128, LeafTy)>, InherentFail>,
    eval_const: &mut dyn FnMut(&mut Records<'_, 'n, S>, LibKey) -> Result<(), ConstFail>,
) -> Result<(), ConstFail> {
    let state = match out {
        Ok(Some((bits, ty))) => {
            // Delay recording the result in the proof batch until the remake commits.
            r.store.maps.const_bits.insert(need, bits);
            State::Answered(ty)
        }
        Ok(None) => State::NotLeaf,
        Err(e) => {
            // Kept typed, in the allocator of the store's type table (the store's own).
            let alloc = r.store.work_alloc();
            let mut t = r.store.maps.inherents.borrow_mut();
            t.refusals.get_or_insert_with(|| OwnedVec::new_in(alloc)).push_in((need, e));
            State::Refused
        }
    };
    r.store.maps.inherents.borrow_mut().set(need, state);
    // The impl constants whose rows waited on this leaf (heads.rs `ConstWait`: a sibling
    // constant's type named it while it was evaluated) are made now, with its value or its
    // refusal in the text, evaluating any anonymous constant expressions (such as
    // `Row::COUNT - 1`) that substituting the leaf produces.
    if let Err(error) = remake_waiting(r, need, None, eval_const) {
        // The outcome had to be visible to sibling rows. Withdraw only this
        // leaf's provisional data, preserving nested evaluations and finished rows.
        let maps = &mut r.store.maps;
        let table = maps.inherents.get_mut();
        match state {
            State::Answered(_) => {
                maps.const_bits.remove(&need);
            }
            State::Refused => {
                if let Some(refusals) = &mut table.refusals {
                    refusals.retain_mut(|(key, _)| *key != need);
                }
            }
            State::NotLeaf | State::Asked | State::Running => {}
        }
        table.set(need, State::Asked);
        return Err(error);
    }
    if matches!(state, State::Answered(_)) {
        r.store.maps.noted_const_result(need);
    }
    Ok(())
}

/// Answers the leaf under need key `c` and every other asked leaf with no answer yet (one round
/// for a head of many leaves), with the evaluator `r` holds. `None`: `c` is no leaf's need key
/// (nothing done). Called by `check::eval_len` before it evaluates `c` as a constant.
/// An infrastructure failure (`HeadError::NoText`, `Cfg`, `Filed`) is propagated as `Some(Err(..))`
/// instead of being filed as a leaf refusal.
pub fn eval_asked<'n, S: NamesSource<'n>>(r: &mut Records<'_, 'n, S>, c: LibKey) -> Option<Result<(), ConstFail>> {
    if !r.store.maps.inherents.borrow().has(c) {
        return None;
    }
    let mut from = 0usize;
    loop {
        let next = r.store.maps.inherents.borrow().next_asked(from);
        let Some((slot, e)) = next else { break };
        from = slot + 1;
        r.store.maps.inherents.borrow_mut().set(e.need, State::Running);
        let active_before = r.store.active_consts_len();
        r.store.push_active_const(e.need);
        let out = match find(r, e, &mut |r, need_c| super::check::eval_len(r, need_c)) {
            Ok(Some(FoundConst::Inherent { constant, ty })) => match r.consts.take() {
                Some((consts, prepared)) => {
                    let got = consts.head_bits(r, prepared, constant, None, HeadEval::Standalone);
                    r.consts = Some((consts, prepared));
                    match got {
                        Ok(Some(bits)) => Ok(Some((bits, ty))),
                        Ok(None) => Err(InherentFail::NotInteger { constant }),
                        Err(error) => Err(InherentFail::Eval { constant, error }),
                    }
                }
                None => Err(InherentFail::NoEvaluator { need: checker_of(e.need) }),
            },
            Ok(Some(FoundConst::Trait { declared, self_node, ty })) => match r.consts.take() {
                Some((consts, prepared)) => {
                    let got = consts.head_bits(r, prepared, declared, Some(self_node), HeadEval::Standalone);
                    r.consts = Some((consts, prepared));
                    match got {
                        Ok(Some(bits)) => Ok(Some((bits, ty))),
                        Ok(None) => Err(InherentFail::NotInteger { constant: declared }),
                        Err(error) => Err(InherentFail::Eval { constant: declared, error }),
                    }
                }
                None => Err(InherentFail::NoEvaluator { need: checker_of(e.need) }),
            },
            Ok(None) => Ok(None),
            Err(e) => Err(e),
        };
        r.store.truncate_active_consts(active_before);
        if r.store.clear_provisional_for(e.need) {
            if let Some(b) = r.buckets.as_ref() {
                b.clear_provisional();
            }
        }
        match out {
            Err(InherentFail::Key { clash, .. }) if matches!(&clash.cause, super::keys::KeyFailure::Rows(_)) => {
                r.store.maps.inherents.borrow_mut().set(e.need, State::Asked);
                return Some(Err(ConstFail::QPathKey { need: checker_of(e.need), clash }));
            }
            Err(InherentFail::Eval { error, .. }) if error.infra_head_error().is_some() => {
                r.store.maps.inherents.borrow_mut().set(e.need, State::Asked);
                return Some(Err(error));
            }
            Err(InherentFail::Fill { error, .. }) if super::consts::check_infra_head_error(&error).is_some() => {
                r.store.maps.inherents.borrow_mut().set(e.need, State::Asked);
                return Some(Err(ConstFail::Check { item: checker_of(e.need), error }));
            }
            out => {
                if let Err(error) = file(r, e.need, out, &mut |r, need_c| super::check::eval_len(r, need_c)) {
                    return Some(Err(error));
                }
            }
        }
    }
    Some(Ok(()))
}

/// The evaluator's work list (consts.rs `Consts::first`) asks the leaf `c` while an evaluation
/// is under way: answered with that evaluator. `None`: `c` is no leaf's need key. `Some(Err)`:
/// the leaf's constant needs another constant first (`const_open::needed_first`): the leaf
/// stays asked and the work list evaluates that one, then asks again.
pub fn first<'n, S: NamesSource<'n>>(consts: &mut Consts<'n>, r: &mut Records<'_, 'n, S>, prepared: &Prepares<'n>, c: LibKey) -> Option<Result<(), ConstFail>> {
    let e = *r.store.maps.inherents.borrow().find(c)?;
    if e.state != State::Asked {
        return Some(Ok(()));
    }
    r.store.maps.inherents.borrow_mut().set(c, State::Running);
    let out = match find(r, e, &mut |r, need_c| consts.eval_const_need(r, prepared, need_c)) {
        Ok(Some(FoundConst::Inherent { constant, ty })) => match consts.head_bits(r, prepared, constant, None, HeadEval::Dependency) {
            Ok(Some(bits)) => Ok(Some((bits, ty))),
            Ok(None) => Err(InherentFail::NotInteger { constant }),
            Err(error) if super::const_open::needed_first(&error).is_some() || error.infra_head_error().is_some() => {
                r.store.maps.inherents.borrow_mut().set(c, State::Asked);
                return Some(Err(error));
            }
            Err(error) => Err(InherentFail::Eval { constant, error }),
        },
        Ok(Some(FoundConst::Trait { declared, self_node, ty })) => match consts.head_bits(r, prepared, declared, Some(self_node), HeadEval::Dependency) {
            Ok(Some(bits)) => Ok(Some((bits, ty))),
            Ok(None) => Err(InherentFail::NotInteger { constant: declared }),
            Err(error) if super::const_open::needed_first(&error).is_some() || error.infra_head_error().is_some() => {
                r.store.maps.inherents.borrow_mut().set(c, State::Asked);
                return Some(Err(error));
            }
            Err(error) => Err(InherentFail::Eval { constant: declared, error }),
        },
        Ok(None) => Ok(None),
        Err(InherentFail::Key { clash, .. }) if matches!(&clash.cause, super::keys::KeyFailure::Rows(_)) => {
            r.store.maps.inherents.borrow_mut().set(c, State::Asked);
            return Some(Err(ConstFail::QPathKey { need: checker_of(c), clash }));
        }
        Err(InherentFail::Eval { error, .. }) if super::const_open::needed_first(&error).is_some() || error.infra_head_error().is_some() => {
            r.store.maps.inherents.borrow_mut().set(c, State::Asked);
            return Some(Err(error));
        }
        Err(InherentFail::Fill { error, .. }) if super::consts::check_infra_head_error(&error).is_some() || is_fill_nested(&error) => {
            r.store.maps.inherents.borrow_mut().set(c, State::Asked);
            return Some(Err(ConstFail::Check { item: checker_of(c), error }));
        }
        Err(e) => Err(e),
    };
    Some(file(r, c, out, &mut |r, need_c| consts.eval_const_need(r, prepared, need_c)))
}

#[cfg(test)]
mod tests {
    use super::need_key;
    use crate::front2::heads::{Store, Want};
    use crate::front2::index::Index;
    use crate::front2::keys::{Keys, MemberKind, checker_of, member_key_of};
    use crate::front2::project::{BodyRef, ProjectWorld};
    use crate::front2::source::NamesSource;
    use crate::front2::tables::head::{HeadSource, SeededHeads, SeededHeadsOpts, StoreConsts, file_frozen};
    use crate::front2::tables::head_tests::{a, world_of};
    use blaze_id::ItemKey as LibKey;
    use blaze_ids::ContentId;
    use blaze_scope::body_macros::Prepares;
    use blaze_surface::ItemDetail;
    use blaze_typeck::ItemKey;

    #[test]
    fn only_code_paths_are_substituted() {
        use super::{Entry, Kind, Name, PNode, State, Target, substitute};
        use crate::front2::heads::Maps;

        let module = LibKey(ContentId([1; 32]));
        let key = LibKey(ContentId([2; 32]));
        let adt = checker_of(key);
        let need = need_key(adt, module, None, "N");
        let mut maps = Maps::new_in(a());
        maps.file_bits(need, 1);
        assert!(maps.inherents.get_mut().ask(Entry {
            need, adt, lib: Some(key), module, impl_trait: None, name: Name::of("N"),
            state: State::Answered((PNode::Uint(blaze_typeck::UintTy::Usize), blaze_ty::TargetLayout::new(blaze_ty::PtrBytes::B4))),
        }));
        let resolve = |_: bool, prefix: &[&str]| {
            assert_eq!(prefix, ["S"]);
            Ok(Target { key, kind: Kind::Struct, consumed: 1 })
        };
        let protected = r###""S::N".len(), "\"S::N\\", b"\"S::N", c"\"S::N",
            r"S::N", r#"S::N"#, r##""# S::N"##, br"S::N", br#" "S::N"#, cr"S::N", cr#" "S::N"#,
            'a', '\'', b'x', '"', b'"', // S::N <S>::N
            /* S::N /* S::N */ S::N */"###;
        assert!(crate::must_ok(substitute(&maps, &resolve, None, module, None, protected, a()), "protect non-code text").is_none());
        let shift = "1 << S::N as usize + <T as Trait>::N";
        let rewritten = crate::must_some(crate::must_ok(substitute(&maps, &resolve, None, module, None, shift, a()), "substitute paths"), "shift operand");
        assert_eq!(rewritten.as_str(), "1 << 1usize as usize + <T as Trait>::N");
        let expr = "if <S>::N != 0 { X { n: S::N, r: 0..S::N } }";
        let rewritten = crate::must_some(crate::must_ok(substitute(&maps, &resolve, None, module, None, expr, a()), "substitute paths"), "conditional paths");
        assert_eq!(rewritten.as_str(), "if 1usize != 0 { X { n: 1usize, r: 0..1usize } }");
        let text = r#""S::N".len() + S::N /* S::N */ + <S>::N // S::N
            + ('"' as usize) + S::N, &'a S::N, &'static S::N"#;
        let rewritten = crate::must_some(crate::must_ok(substitute(&maps, &resolve, None, module, None, text, a()), "substitute paths"), "code paths");
        assert_eq!(rewritten.as_str(), r#""S::N".len() + 1usize /* S::N */ + 1usize // S::N
            + ('"' as usize) + 1usize, &'a 1usize, &'static 1usize"#);
    }

    const ROW_APP: &str = "#![no_std]
pub enum Row {
    Expander,
    Lowering,
    BodyChecker,
    Names,
    CodeBuilder,
    Whole,
}
impl Row {
    pub const COUNT: usize = 6;
    pub const ALL: [Row; Row::COUNT] =
        [Row::Expander, Row::Lowering, Row::BodyChecker, Row::Names, Row::CodeBuilder, Row::Whole];
    pub const FROM_SOURCE: [Row; Row::COUNT - 1] =
        [Row::Expander, Row::Lowering, Row::BodyChecker, Row::Names, Row::CodeBuilder];
}
pub fn five() -> [Row; 5] { Row::FROM_SOURCE }
pub fn six() -> [Row; 6] { Row::FROM_SOURCE }
";

    fn find_impl(names: crate::front2::tables::head_tests::Src) -> LibKey {
        let mut found = None;
        NamesSource::each_item(names, 0, &mut |key, _| {
            if matches!(NamesSource::detail_of(names, key), Some(ItemDetail::Impl)) {
                found = Some(key);
            }
        });
        crate::must_some(found, "impl in fixture")
    }

    fn find_impl_containing(names: crate::front2::tables::head_tests::Src, needle: &str) -> LibKey {
        let mut found = None;
        NamesSource::each_item(names, 0, &mut |key, _| {
            if matches!(NamesSource::detail_of(names, key), Some(ItemDetail::Impl))
                && NamesSource::text_of(names, key).is_some_and(|t| t.text.contains(needle))
            {
                found = Some(key);
            }
        });
        found.unwrap_or_else(|| panic!("impl containing `{needle}` not found"))
    }

    fn find_fn(names: crate::front2::tables::head_tests::Src, name: &str) -> LibKey {
        let mut found = None;
        NamesSource::each_item(names, 0, &mut |key, _| {
            if NamesSource::name_of(names, key) == Some(name) {
                found = Some(key);
            }
        });
        found.unwrap_or_else(|| panic!("fn `{name}` not found"))
    }

    #[test]
    fn sibling_const_expr_in_impl_const_type_checks_and_freezes_cleanly() {
        let (names, sized, frame) = world_of(ROW_APP);
        let impl_lib = find_impl(names);
        let impl_ck = checker_of(impl_lib);

        // 1. Direct body checks of all three associated constants + callers.
        let mut world = crate::must_ok(ProjectWorld::from_records(names, frame, &[1], a()), "project world");
        for name in ["COUNT", "ALL", "FROM_SOURCE"] {
            let v = world.check(BodyRef::Member { container: impl_lib, is_trait: false, kind: MemberKind::Const, name }, a());
            assert!(v.refused.is_none(), "`Row::{name}` was refused: {:?}", v.refused);
            assert!(v.gaps.is_empty(), "`Row::{name}` had gaps: {:?}", v.gaps);
            assert!(v.diagnostics.is_empty(), "`Row::{name}` had diags: {:?}", v.diagnostics);
        }
        let five = world.check(BodyRef::Free(find_fn(names, "five")), a());
        assert!(five.refused.is_none() && five.gaps.is_empty() && five.diagnostics.is_empty(), "`five` failed: {:?}", (&five.refused, &five.gaps, &five.diagnostics));
        // Negative type-check control: `[Row; 5]` vs `[Row; 6]` must report E0308.
        let six = world.check(BodyRef::Free(find_fn(names, "six")), a());
        assert!(six.refused.is_none(), "`six` was refused: {:?}", six.refused);
        assert!(six.diagnostics.iter().any(|d| d.code == "E0308"), "expected E0308 for `six`, got {:?}", six.diagnostics);

        // 2. Seeded freeze + re-import round-trip (the Stage-2 path that hit `NoHead`):
        // freezing `Want::Impl` must remake `FROM_SOURCE` (`[Row; Row::COUNT - 1]`) and export its
        // `FnHead` so a fresh seeded store has it in `store.fns` and checks its body cleanly.
        let index = crate::must_ok(Index::from_source_in(names, &[1], a()), "index");
        let bump = frame.alloc(blaze_own::Erased::new(frame)).bump();
        let prepared = Prepares::new_in(bump);
        let mut store_consts = StoreConsts { names, index: &index, prepared: &prepared };
        let mut seeded = SeededHeads::new(SeededHeadsOpts {
            names,
            sized,
            pointers: crate::front2::receiver::Pointers::NOT_LOOKED_UP,
            frame,
            scratch: a(),
            alloc: a(),
            consts: Some(&mut store_consts),
            known: None,
            owners: None,
        });
        let frozen = crate::must_ok(seeded.frozen(Want::Impl(impl_lib)), "freeze `impl Row`");
        let fresh = Store::new(sized, frame, a());
        let keys = Keys::new_in(a());
        crate::must_ok(file_frozen(names, Want::Impl(impl_lib), frozen, &fresh, &keys, a()), "import frozen `impl Row`");
        let from_source_key = member_key_of(impl_ck, MemberKind::Const, "FROM_SOURCE");
        assert!(fresh.fns.contains_key(&from_source_key), "`Row::FROM_SOURCE` head missing after freeze/import");
        assert!(fresh.fn_gaps.get(&from_source_key).is_none(), "`Row::FROM_SOURCE` unexpectedly in fn_gaps: {:?}", fresh.fn_gaps.get(&from_source_key));
    }

    #[test]
    fn cyclic_sibling_const_preserves_refusal_across_freeze_instead_of_no_head() {
        const CYCLE_APP: &str = "#![no_std]
pub struct Bad;
impl Bad {
    pub const A: [u8; Bad::B] = [0; 2];
    pub const B: usize = Bad::A.len();
}
";
        let (names, sized, frame) = world_of(CYCLE_APP);
        let impl_lib = find_impl(names);
        let impl_ck = checker_of(impl_lib);
        let mut world = crate::must_ok(ProjectWorld::from_records(names, frame, &[1], a()), "project world");
        let v = world.check(BodyRef::Member { container: impl_lib, is_trait: false, kind: MemberKind::Const, name: "A" }, a());
        assert!(v.refused.is_some(), "cyclic `Bad::A` must be refused, not clean");

        // Freezing `impl Bad` must either refuse the impl or export `Bad::A`'s `FnRefused` gap
        // so a seeded store never reports a silent `NoHead`.
        let index = crate::must_ok(Index::from_source_in(names, &[1], a()), "index");
        let bump = frame.alloc(blaze_own::Erased::new(frame)).bump();
        let prepared = Prepares::new_in(bump);
        let mut store_consts = StoreConsts { names, index: &index, prepared: &prepared };
        let mut seeded = SeededHeads::new(SeededHeadsOpts {
            names,
            sized,
            pointers: crate::front2::receiver::Pointers::NOT_LOOKED_UP,
            frame,
            scratch: a(),
            alloc: a(),
            consts: Some(&mut store_consts),
            known: None,
            owners: None,
        });
        if let Ok(frozen) = seeded.frozen(Want::Impl(impl_lib)) {
            let fresh = Store::new(sized, frame, a());
            let keys = Keys::new_in(a());
            crate::must_ok(file_frozen(names, Want::Impl(impl_lib), frozen, &fresh, &keys, a()), "import frozen `impl Bad`");
            let a_key = member_key_of(impl_ck, MemberKind::Const, "A");
            assert!(fresh.fn_gaps.contains_key(&a_key), "refused `Bad::A` must preserve its fn_gaps entry across freeze, not drop to NoHead");
        }
    }

    #[test]
    fn self_inherent_bool_const_before_if_brace_in_struct_field_array_len() {
        const ZMIJ_LIKE: &str = "#![no_std]
pub struct ExpShiftTable([u8; if Self::ENABLE { 4 } else { 0 }]);
impl ExpShiftTable {
    const ENABLE: bool = true;
}
pub fn take(t: ExpShiftTable) -> [u8; 4] { t.0 }
pub fn wrong(t: ExpShiftTable) -> [u8; 2] { t.0 }
";
        let (names, _sized, frame) = world_of(ZMIJ_LIKE);
        let mut world = crate::must_ok(ProjectWorld::from_records(names, frame, &[1], a()), "project world");
        let take = world.check(BodyRef::Free(find_fn(names, "take")), a());
        assert!(
            take.refused.is_none() && take.gaps.is_empty() && take.diagnostics.is_empty(),
            "`take` should check cleanly when `Self::ENABLE` precedes `{{`: {:?}",
            (&take.refused, &take.gaps, &take.diagnostics)
        );
        let wrong = world.check(BodyRef::Free(find_fn(names, "wrong")), a());
        assert!(wrong.refused.is_none(), "`wrong` was refused: {:?}", wrong.refused);
        assert!(wrong.diagnostics.iter().any(|d| d.code == "E0308"), "expected E0308 for `wrong`, got {:?}", wrong.diagnostics);
    }

    #[test]
    fn issue_2915_trait_assoc_const_in_struct_field_checks_and_rejects_mismatch() {
        const APP: &str = "#![no_std]
pub struct Digest([u8; Self::LEN]);
pub trait Port: Sized {
    const LEN: usize;
    fn make() -> Self;
}
impl Port for Digest {
    const LEN: usize = 32;
    fn make() -> Self { Self([0; Self::LEN]) }
}
impl Digest {
    pub fn as_bytes(&self) -> &[u8; Self::LEN] { &self.0 }
}
pub fn ok() -> [u8; 32] { *Digest::make().as_bytes() }
pub fn wrong() -> [u8; 16] { *Digest::make().as_bytes() }
";
        let (names, _sized, frame) = world_of(APP);
        let mut world = crate::must_ok(ProjectWorld::from_records(names, frame, &[1], a()), "project world");
        let ok = world.check(BodyRef::Free(find_fn(names, "ok")), a());
        assert!(
            ok.refused.is_none() && ok.gaps.is_empty() && ok.diagnostics.is_empty(),
            "`ok` should check cleanly: {:?}",
            (&ok.refused, &ok.gaps, &ok.diagnostics)
        );
        let wrong = world.check(BodyRef::Free(find_fn(names, "wrong")), a());
        assert!(wrong.refused.is_none(), "`wrong` was refused: {:?}", wrong.refused);
        assert!(wrong.diagnostics.iter().any(|d| d.code == "E0308"), "expected E0308 for `wrong`, got {:?}", wrong.diagnostics);
        // Also check the impl methods (`Digest::make` and `Digest::as_bytes`) themselves.
        for (impl_lib, fn_name) in [
            (find_impl_containing(names, "impl Port for Digest"), "make"),
            (find_impl_containing(names, "impl Digest"), "as_bytes"),
        ] {
            let res = world.check(BodyRef::Member { container: impl_lib, is_trait: false, kind: MemberKind::Fn, name: fn_name }, a());
            assert!(
                res.refused.is_none() && res.gaps.is_empty() && res.diagnostics.is_empty(),
                "impl method `{fn_name}` should check cleanly: {:?}",
                (&res.refused, &res.gaps, &res.diagnostics)
            );
        }
    }

    #[test]
    fn multi_hop_trait_assoc_consts_and_cycles() {
        const MULTI: &str = "#![no_std]
pub trait PortA: Sized { const A: usize; }
pub trait PortB: Sized { const B: usize; }
pub struct Multi([u8; Self::A + Self::B]);
impl PortA for Multi { const A: usize = 8; }
impl PortB for Multi { const B: usize = Self::A * 2; }
pub struct QualSelf([u8; <Self as PortA>::A]);
impl PortA for QualSelf { const A: usize = 12; }
pub struct Wrap<T>(T);
pub trait GenLen { const LEN: usize; }
impl GenLen for u8 { const LEN: usize = 5; }
impl<T: GenLen> GenLen for Wrap<T> { const LEN: usize = <T as GenLen>::LEN + 3; }
pub struct UsesGen([u8; <Wrap<u8> as GenLen>::LEN]);
pub enum TagBuf { Bytes([u8; Self::A]) }
impl PortA for TagBuf { const A: usize = 6; }
// Soundness control: an unsized tail struct must NOT satisfy `Sized`.
pub struct UnsizedTail([u8]);
pub fn need_sized<T: Sized>(_: &T) {}
pub fn bad_sized(u: &UnsizedTail) { need_sized(u); }
pub fn m_ok(m: Multi) -> [u8; 24] { m.0 }
pub fn m_bad(m: Multi) -> [u8; 20] { m.0 }
pub fn q_ok(q: QualSelf) -> [u8; 12] { q.0 }
pub fn q_bad(q: QualSelf) -> [u8; 11] { q.0 }
pub fn g_ok(g: UsesGen) -> [u8; 8] { g.0 }
pub fn g_bad(g: UsesGen) -> [u8; 7] { g.0 }
pub fn e_ok(b: TagBuf) -> [u8; 6] { match b { TagBuf::Bytes(x) => x } }
pub fn e_bad(b: TagBuf) -> [u8; 5] { match b { TagBuf::Bytes(x) => x } }
";
        let (names, _sized, frame) = world_of(MULTI);
        let mut world = crate::must_ok(ProjectWorld::from_records(names, frame, &[1], a()), "project world");
        for name in ["m_ok", "q_ok", "g_ok", "e_ok"] {
            let v = world.check(BodyRef::Free(find_fn(names, name)), a());
            assert!(
                v.refused.is_none() && v.gaps.is_empty() && v.diagnostics.is_empty(),
                "`{name}` should check cleanly: {:?}",
                (&v.refused, &v.gaps, &v.diagnostics)
            );
        }
        for name in ["m_bad", "q_bad", "g_bad", "e_bad"] {
            let v = world.check(BodyRef::Free(find_fn(names, name)), a());
            assert!(v.refused.is_none(), "`{name}` was refused: {:?}", v.refused);
            assert!(v.diagnostics.iter().any(|d| d.code == "E0308"), "expected E0308 for `{name}`, got {:?}", v.diagnostics);
        }
        // Soundness check: `UnsizedTail` must NOT satisfy `Sized` via `always_sized` fast path.
        let unsized_res = world.check(BodyRef::Free(find_fn(names, "bad_sized")), a());
        assert!(
            unsized_res.refused.is_none() && unsized_res.diagnostics.iter().any(|d| d.code == "E0277"),
            "`bad_sized` on `UnsizedTail` must fail with E0277, got: {:?}",
            (&unsized_res.refused, &unsized_res.gaps, &unsized_res.diagnostics)
        );

        const CYCLIC: &str = "#![no_std]
const A: usize = B;
const B: usize = A;
pub struct Bad([u8; Self::LEN]);
pub trait Port: Sized { const LEN: usize; }
impl Port for Bad { const LEN: usize = Self::LEN; }
pub fn use_mutual(x: [u8; A]) -> [u8; 1] { x }
pub fn use_bad(b: Bad) -> [u8; 1] { b.0 }
";
        let (names2, _sized2, frame2) = world_of(CYCLIC);
        let mut world2 = crate::must_ok(ProjectWorld::from_records(names2, frame2, &[1], a()), "project world");
        for name in ["use_mutual", "use_bad"] {
            let v = world2.check(BodyRef::Free(find_fn(names2, name)), a());
            assert!(v.refused.is_some(), "cyclic `{name}` must be refused cleanly, got: {:?}", (&v.refused, &v.gaps, &v.diagnostics));
        }
    }

    #[test]
    fn need_key_preserves_adt_crate_prefix_and_distinguishes_scope() {
        let adt = ItemKey(0x0102_0304_0506_0708_aaaa_bbbb_cccc_dddd);
        let mod_a = LibKey(ContentId([0x11; 32]));
        let mod_b = LibKey(ContentId([0x22; 32]));
        let tr = LibKey(ContentId([0x33; 32]));
        let k_a = need_key(adt, mod_a, None, "MAX_U64_LEN");
        let k_b = need_key(adt, mod_b, None, "MAX_U64_LEN");
        let k_tr = need_key(adt, mod_a, Some(tr), "MAX_U64_LEN");
        assert_eq!(&k_a.0.0[..8], &adt.0.to_be_bytes()[..8], "need_key must keep adt crate prefix");
        assert_eq!(&k_b.0.0[..8], &adt.0.to_be_bytes()[..8], "need_key must keep adt crate prefix");
        assert_eq!(&k_tr.0.0[..8], &adt.0.to_be_bytes()[..8], "need_key must keep adt crate prefix");
        assert_ne!(k_a, k_b, "different modules must produce distinct need keys");
        assert_ne!(k_a, k_tr, "enclosing trait impl must produce distinct need key");
    }

    #[test]
    fn issue_2919_inherent_array_const_typed_by_module_const_in_struct_field_len() {
        const APP: &str = "#![no_std]
pub enum Stage {
    Units,
    Scripts,
    Outlines,
    Names,
    Heads,
    Bodies,
    Lints,
}
impl Stage {
    pub const ALL: [Stage; STAGES] = [
        Stage::Units,
        Stage::Scripts,
        Stage::Outlines,
        Stage::Names,
        Stage::Heads,
        Stage::Bodies,
        Stage::Lints,
    ];
}
pub const STAGES: usize = 7;
pub struct Accounts {
    pub jobs: [u32; Stage::ALL.len()],
}
pub fn ok(a: Accounts) -> [u32; 7] { a.jobs }
pub fn wrong(a: Accounts) -> [u32; 6] { a.jobs }
";
        let (names, _sized, frame) = world_of(APP);
        let mut world = crate::must_ok(ProjectWorld::from_records(names, frame, &[1], a()), "project world");
        let ok = world.check(BodyRef::Free(find_fn(names, "ok")), a());
        assert!(
            ok.refused.is_none() && ok.gaps.is_empty() && ok.diagnostics.is_empty(),
            "`ok` should check cleanly when `Stage::ALL` is typed by module const `STAGES`: {:?}",
            (&ok.refused, &ok.gaps, &ok.diagnostics)
        );
        let wrong = world.check(BodyRef::Free(find_fn(names, "wrong")), a());
        assert!(wrong.refused.is_none(), "`wrong` was refused: {:?}", wrong.refused);
        assert!(
            wrong.diagnostics.iter().any(|d| d.code == "E0308"),
            "expected E0308 for `wrong`, got {:?}",
            wrong.diagnostics
        );
    }
}
