//! Anonymous constants of heads: a constant EXPRESSION written where a head needs a value (an
//! array length `[u8; A + 1]`, an enum discriminant `_Align1Shl0 = 1 << 0`, a const argument
//! `Buf<{ CAP * 2 }>`, a pattern type's range end `u32 is 0..u32::MAX`). The Reference, "Constant
//! evaluation", "Const context": "Array type length expressions", "Array repeat length
//! expressions", "Enumeration discriminants", "Const generic arguments" are const contexts,
//! and their values are computed as a constant item's is.
//!
//! So one is MADE a constant item: the text `const _: TY = EXPR;` in the module the head is
//! written in, with a head in `Store::fns` (no inputs, output `TY`, a body), lowered by
//! `body::lower_member`, checked by `check::check_body` and evaluated by the same machine as
//! any constant item's body (`consts::Consts::value`). Nothing here evaluates.
//!
//! Its key includes the module, type and expression text. A body constant also includes its
//! enclosing item and block when it uses their names, and a marked expression includes the
//! positions and identities of its token marks. Two unmarked module heads that write
//! `1 << 0` at `usize` share one record. Its NEED key is that checker key widened to a
//! library key ([`need_key`]): `Why::NeedConst` carries it through every driver loop that
//! already evaluates a constant item a head names (`check::eval_len`), unchanged.
//!
//! What is NOT taken (each stays the head's refusal, by name):
//! - an expression that mentions a generic parameter in scope, or a `Self` that is not a
//!   ground type ([`mentions`]): it has no value at the head (`[u8; N + 1]`,
//!   `size_of::<Self>()` in `impl<T> G<T>`); blaze-typeck's type form has `ConstParam` and
//!   `ConstValue` only, no node for an unevaluated expression. An expression over a GROUND
//!   `Self` (`size_of::<Self>()` in `impl u16`) IS taken, filed with that `Self` in scope
//!   ([`Ask::of_self`]; front2/const_open.rs, where the three states are told apart);
//! - a type that is not `bool`, `char` or an integer ([`prim_name`]): the item text spells its
//!   type, and only those are spelled the same in every module. A type the caller does not
//!   know is spelled `_` when the expression's type is its own ([`written_ty`]), and refused
//!   otherwise (an unsuffixed number would take a type the context never gave it).
//! A BODY's expression that names an item declared in the body (`[0; 2 + SEP_LEN]`) is filed
//! under the body and the block it is written in ([`Ask::in_body`]), its names read there
//! first; every other expression is the module's. OWED: a block's glob `use` and a block's
//! `use .. as _` trait are not seen from such a constant's body (front2/glob_uses.rs and
//! front2/block_traits.rs walk local items' heads only).

use std::alloc::Global;
use std::boxed::Box;
use std::format;
use std::vec::Vec;

use blaze_expand::origin_column::{ColumnError, OriginsRef};
use blaze_id::ItemKey as LibKey;
use blaze_ids::ContentId;
use blaze_zir::body::mark_site::TextMark;
use blaze_own::{AVec, Alloc, cap::{String as CapString, Vec as CapVec}};
use crate::guarded::{Covariant, format_into, guard};
use blaze_scope::crate_roots::TextMarks;
use blaze_typeck as tc;
use blaze_typeck::{ItemKey, Name, PNode};

use super::heads::{FnHead, FnQualifiers, Store};
use super::keys::{KeyClash, Keys, MemberKind, anon_const_key, checker_of};
use super::preds::Preds;
use super::types::{PRIMS, SelfTy, Why, intern};

/// One leaf replacement applied while preparing a head anonymous constant's text
/// (`const_inherent::substitute_mapped` / `const_qpath::substitute_mapped`): maps byte offsets
/// in the substituted text back to byte offsets in the original enclosing item's text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TextEdit {
    pub sub_start: u32,
    pub sub_end: u32,
    pub orig_start: u32,
    pub orig_end: u32,
}

/// Maps byte offset `pos` in a leaf-substituted expression back to its byte offset in the
/// original unmodified expression slice (rounding into an edit's `orig_start` if `pos` lies
/// inside a replaced range).
pub(super) fn orig_offset(edits: &[TextEdit], pos: u32) -> Option<u32> {
    let mut sub_cur = 0u32;
    let mut orig_cur = 0u32;
    for &e in edits {
        if pos < e.sub_start {
            return orig_cur.checked_add(pos.checked_sub(sub_cur)?);
        }
        if pos < e.sub_end {
            return Some(e.orig_start);
        }
        sub_cur = e.sub_end;
        orig_cur = e.orig_end;
    }
    orig_cur.checked_add(pos.checked_sub(sub_cur)?)
}

/// Exclusive end-bound counterpart to [`orig_offset`]: if `pos` equals `e.sub_start` it maps
/// strictly before `e` (`e.orig_start`); if `e.sub_start < pos <= e.sub_end` it rounds up to
/// `e.orig_end`.
fn orig_offset_end(edits: &[TextEdit], pos: u32) -> Option<u32> {
    let mut sub_cur = 0u32;
    let mut orig_cur = 0u32;
    for &e in edits {
        if pos <= e.sub_start {
            return orig_cur.checked_add(pos.checked_sub(sub_cur)?);
        }
        if pos <= e.sub_end {
            return Some(e.orig_end);
        }
        sub_cur = e.sub_end;
        orig_cur = e.orig_end;
    }
    orig_cur.checked_add(pos.checked_sub(sub_cur)?)
}

/// Composes two substitution passes (`first`: `mid -> orig`, `second`: `final -> mid`) into a
/// single sorted, non-overlapping edit list (`final -> orig`). When a `second` edit spans over
/// one or more `first` edits (e.g. an inherent constant `A::N` substituted inside a qualified
/// associated constant `<[u8; A::N] as Tr>::C`), the outer `second` edit supersedes the
/// contained `first` edits while non-overlapping `first` edits stay intact.
pub(super) fn compose_edits(first: &[TextEdit], second: &[TextEdit], out: &mut AVec<'static, TextEdit>) -> Option<()> {
    compose_into(first, second, |edit| out.push(edit))
}

fn compose_into(first: &[TextEdit], second: &[TextEdit], mut emit: impl FnMut(TextEdit)) -> Option<()> {
    let (mut i, mut j) = (0usize, 0usize);
    let (mut mid_cur, mut final_cur) = (0u32, 0u32);
    while let (Some(&e1), Some(&e2)) = (first.get(i), second.get(j)) {
        if e2.orig_end <= e1.sub_start {
            let orig_start = orig_offset(first, e2.orig_start)?;
            let orig_end = orig_offset_end(first, e2.orig_end)?;
            emit(TextEdit { sub_start: e2.sub_start, sub_end: e2.sub_end, orig_start, orig_end });
            mid_cur = e2.orig_end;
            final_cur = e2.sub_end;
            j += 1;
        } else if e1.sub_end <= e2.orig_start {
            let gap = e1.sub_start.checked_sub(mid_cur)?;
            let sub_start = final_cur.checked_add(gap)?;
            let sub_len = e1.sub_end.checked_sub(e1.sub_start)?;
            let sub_end = sub_start.checked_add(sub_len)?;
            emit(TextEdit { sub_start, sub_end, orig_start: e1.orig_start, orig_end: e1.orig_end });
            i += 1;
        } else {
            // `e2` overlaps `e1`: require every overlapping `first` edit to be fully contained
            // inside `e2`'s `[orig_start, orig_end)` so bytes outside composed edits still match
            // the original source verbatim.
            while let Some(&inner) = first.get(i) {
                if inner.sub_start >= e2.orig_end {
                    break;
                }
                if inner.sub_start < e2.orig_start || inner.sub_end > e2.orig_end {
                    return None;
                }
                i += 1;
            }
            let orig_start = orig_offset(first, e2.orig_start)?;
            let orig_end = orig_offset_end(first, e2.orig_end)?;
            emit(TextEdit { sub_start: e2.sub_start, sub_end: e2.sub_end, orig_start, orig_end });
            mid_cur = e2.orig_end;
            final_cur = e2.sub_end;
            j += 1;
        }
    }
    while let Some(&e2) = second.get(j) {
        let orig_start = orig_offset(first, e2.orig_start)?;
        let orig_end = orig_offset_end(first, e2.orig_end)?;
        emit(TextEdit { sub_start: e2.sub_start, sub_end: e2.sub_end, orig_start, orig_end });
        mid_cur = e2.orig_end;
        final_cur = e2.sub_end;
        j += 1;
    }
    while let Some(&e1) = first.get(i) {
        let gap = e1.sub_start.checked_sub(mid_cur)?;
        let sub_start = final_cur.checked_add(gap)?;
        let sub_len = e1.sub_end.checked_sub(e1.sub_start)?;
        let sub_end = sub_start.checked_add(sub_len)?;
        emit(TextEdit { sub_start, sub_end, orig_start: e1.orig_start, orig_end: e1.orig_end });
        i += 1;
    }
    Some(())
}

/// Observable source position of a macro-bearing head anonymous constant (`line!()`, `column!()`,
/// `file!()`, or a macro expanding to them), hashed into the anonymous constant key so inserting a
/// blank line or moving a module between `#[path]` files invalidates cached values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HeadSite<'a> {
    pub line: u32,
    pub col: u32,
    pub file: Option<&'a str>,
}

/// Expansion-call provenance when a head-level anonymous constant came from expanding a type
/// macro in the enclosing item's head (e.g. `type A = ty!();` where `ty!()` expands to
/// `[u8; { enum E {} core::mem::size_of::<E>() }]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HeadExpansion {
    /// The `blaze-scope` `MacroCall` key whose `statements_as_items` fragment holds this
    /// expansion's block modules (`__blaze_block_x<tag(call)>_<ord>`).
    pub call: LibKey,
    /// Byte offset in the enclosing item's scanned owner text of the outermost macro call
    /// (where `line!()`/`column!()`/`file!()` report their call-site position).
    pub root_call_offset: u32,
}

/// The enclosing library item whose scanned text (`blaze_scope::blocks`) owns the block modules
/// of a head-level anonymous constant expression (`where (): Trait<{ pub enum Tag .. }>`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HeadOwner {
    pub item: LibKey,
    /// Byte offset of the original unmodified expression inside `item`'s scanned text
    /// (`impl_header` for an impl, `trait_head` for a trait, whole text for other items/members),
    /// or inside the expansion text when [`Self::expansion`] is `Some`.
    pub offset: u32,
    /// Byte length of the original unmodified expression inside that scanned text.
    pub len: u32,
    /// `Some` when the expression came from expanding a type macro in `item`'s head rather than
    /// standing verbatim in `item`'s scanned text.
    pub expansion: Option<HeadExpansion>,
}

struct HeadOwned {
    owner: HeadOwner,
    exp_text: Option<Covariant<'static, CapString>>,
    edits: Covariant<'static, CapVec<TextEdit>>,
    member: Covariant<'static, CapString>,
}

impl Clone for HeadOwned {
    fn clone(&self) -> Self {
        let clone_text = |text: &Covariant<'static, CapString>| {
            let alloc = text.get().1;
            with alloc = alloc {
                Covariant::new(CapString::from_str(text.as_str()), alloc)
            }
        };
        let edits = self.edits.get().1;
        Self {
            owner: self.owner,
            exp_text: self.exp_text.as_ref().map(clone_text),
            edits: with alloc = edits {
                Covariant::new(self.edits.clone_in(), edits)
            },
            member: clone_text(&self.member),
        }
    }
}

impl core::fmt::Debug for HeadOwned {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("HeadOwned")
            .field("owner", &self.owner)
            .field("exp_text", &self.exp_text.as_ref().map(|text| text.as_str()))
            .field("edits", &self.edits.as_slice())
            .field("member", &self.member.as_str())
            .finish()
    }
}

/// One anonymous constant a head asked for: filed as a head by [`file_asked`] before the
/// evaluator is asked its value.
#[derive(Clone, Debug)]
pub struct Ask {
    /// What `Why::NeedConst` and `Maps::const_bits` are keyed by ([`need_key`]).
    pub need: LibKey,
    /// The module the head is written in: the scope its names are read in.
    pub module: LibKey,
    /// Its type: `bool`, `char` or an integer.
    pub ty: PNode,
    /// Originating crate's Rust edition for lexing `text` (PR #3072 / `#3043`).
    pub edition: parser::Edition,
    /// Its member name under the module: the type's name, then the text.
    pub name: Box<str, Global>,
    /// The expression as written, trimmed.
    pub text: Box<str, Global>,
    /// What `Self` is in the expression, for one that names it where `Self` is a ground type
    /// ([`Ask::of_self`]): a type of the store's table (the enclosing head's own self type,
    /// made before the ask). `None`: the expression names no `Self`.
    pub self_ty: Option<tc::PTy>,
    /// The body and the block (its `ScopeId`) the expression is written in, for one that names
    /// an item declared in the body ([`Ask::in_body`]): its names are read there first, then
    /// at the module. `None`: a constant of the module.
    pub body: Option<(ItemKey, u32)>,
    /// The enclosing library item whose `blaze-scope` block modules hold items declared inside
    /// this head-level anonymous constant expression ([`Ask::in_head_item`]).
    head_owner: Option<HeadOwned>,
    /// Marks are relative to the expression, independent of its position in the enclosing text.
    marked: Option<Marked>,
    /// Enclosing item's generic parameters carried into a macro-bearing head anonymous constant
    /// whose unexpanded macro arguments mention a parameter name (e.g. zerocopy's
    /// `cryptocorrosion_derive_traits!(@struct_padding_check #[repr(transparent)] ([W; 4]))`):
    /// if the macro expands away the parameter (`0`), evaluation succeeds; if the expanded body
    /// still references a parameter, it shadows any same-named module item and `consts.rs` refuses
    /// it loudly as an expression over a generic parameter (sound, zero shadowing).
    shadowed_params: Option<ShadowedParams>,
}

struct ShadowedParams {
    member: Covariant<'static, CapString>,
    params: Covariant<'static, CapVec<(Name, u32)>>,
    consts: Covariant<'static, CapVec<(u32, tc::PTy)>>,
}

impl Clone for ShadowedParams {
    fn clone(&self) -> Self {
        let alloc = self.params.get().1;
        with alloc = alloc {
            ShadowedParams {
                member: Covariant::new(CapString::from_str(self.member.as_str()), alloc),
                params: Covariant::new(self.params.clone_in(), alloc),
                consts: Covariant::new(self.consts.clone_in(), alloc),
            }
        }
    }
}

impl core::fmt::Debug for ShadowedParams {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ShadowedParams")
            .field("member", &self.member.as_str())
            .field("params", &self.params.as_slice())
            .field("consts", &self.consts.as_slice())
            .finish()
    }
}

struct Marked {
    member: Covariant<'static, CapString>,
    rows: Covariant<'static, CapVec<(u32, TextMark)>>,
}

impl Clone for Marked {
    fn clone(&self) -> Self {
        let alloc = self.rows.get().1;
        with alloc = alloc {
            Marked {
                member: Covariant::new(CapString::from_str(self.member.as_str()), alloc),
                rows: Covariant::new(self.rows.clone_in(), alloc),
            }
        }
    }
}

impl core::fmt::Debug for Marked {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Marked")
            .field("member", &self.member.as_str())
            .field("rows", &self.rows.as_slice())
            .finish()
    }
}

/// The synthetic members whose expressions contain marked tokens. Both the synthetic text
/// and the opened column live in the command frame.
pub(super) type Columns<'n> = blaze_hash::HashMap<ItemKey, TextMarks<'n>, &'n blaze_mem::Frame>;

/// Why an asked anonymous constant could not be filed.
#[derive(Debug)]
pub enum FileFail {
    /// Its key is another item's (rule 21).
    Clash(KeyClash),
    /// Its type could not be put in the records' table.
    Type(Why),
    /// Its type has no name to write (never: [`Ask::of`] refuses such a type).
    NoName(PNode),
    Marks { item: ItemKey, error: blaze_expand::origin_column::ColumnError },
}

impl core::fmt::Display for FileFail {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            FileFail::Clash(c) => write!(f, "an anonymous constant's key: {c}"),
            FileFail::Type(why) => write!(f, "an anonymous constant's type: {why:?}"),
            FileFail::NoName(n) => write!(f, "an anonymous constant of the type {n:?}, which has no name to write"),
            FileFail::Marks { item, error } => write!(f, "origin marks of anonymous constant {item:?}: {error}"),
        }
    }
}

/// The written name of `ty` if it is `bool`, `char` or an integer type.
pub fn prim_name(ty: PNode) -> Option<&'static str> {
    if !matches!(ty, PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_)) {
        return None;
    }
    PRIMS.iter().find(|(_, n)| *n == ty).map(|&(name, _)| name)
}

/// The type an anonymous constant of type `ty` with the expression `text` is written with:
/// the name of `bool`, `char` or an integer type ([`prim_name`]), or `_` for a type the
/// caller does not know (`PNode::Infer`: a const argument whose parameter is not known where
/// a body is converted, alloy-sol-types' `<U96>::from_be_bytes::<{ U96::BYTES }>(..)`) when
/// the expression's type is its own ([`self_typed`]): the checker infers it from the
/// expression alone, as for `let n = U96::BYTES;`, and the value is in that type's width.
/// `None` for every other type, and for an unknown type of an expression that is not
/// self-typed (`1 << 3` would be an `i32` without the parameter's type: a wrong width).
pub fn written_ty(ty: PNode, edition: parser::Edition, text: &str) -> Option<&'static str> {
    match ty {
        PNode::Infer if self_typed(edition, text) => Some("_"),
        _ => prim_name(ty),
    }
}

/// The integer suffixes (the Reference, "Literal expressions", "Integer literal
/// expressions").
const INT_SUFFIXES: [&str; 12] = ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"];

/// Whether the constant expression `text` has a type that is a function of the expression
/// alone: it holds no number without an integer suffix and no `_` as a word. The Reference,
/// "Literal expressions", "Integer literal expressions": "If the token has no suffix, the
/// expression's type is determined by type inference", from the type the context expects; an
/// anonymous constant with no expected type would make it `i32`. A `_` (`as _`, `::<_>`) asks
/// the same of the context. Every other part of an expression (a path to a constant, a call,
/// a method call, an operator over such parts) has its type from what its names resolve to.
/// The words are front2/const_words.rs `words`', so a literal's text (`"1".len()`) holds no
/// number. Careful by construction: a tuple index (`x.0`) or a float with no suffix (`1.5`) is
/// taken for an unsuffixed number, and the expression is not self-typed.
pub fn self_typed(edition: parser::Edition, text: &str) -> bool {
    use super::const_words::Word;
    super::const_words::words(edition, text).all(|w| match w {
        Word::Head(n) | Word::Tail(n) => n != "_",
        Word::Number(n) => INT_SUFFIXES.iter().any(|s| n.len() > s.len() && n.ends_with(s)),
    })
}

/// What a constant expression names that has no value at the head: `Self`, and one of the
/// generic parameters in scope ([`named`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Named {
    /// `Self` is a path head of the expression (`Self::BITS`, `size_of::<Self>()`).
    pub self_ty: bool,
    /// A generic parameter in scope is a path head of the expression (`N + 1`, `<T as Tr>::K`).
    pub param: bool,
}

impl Named {
    /// Whether the expression names `Self` or a parameter: it has no value at the head unless
    /// `Self` is ground (front2/const_open.rs `ground_self`).
    pub fn any(self) -> bool {
        self.self_ty || self.param
    }
}

/// Which of `Self` and `params` (the generic parameters in scope) the constant expression
/// `text` names. Only a PATH HEAD names anything in scope (front2/const_words.rs): in
/// unsynn 0.3.0's `const MAX: usize = { usize::MAX }` the `MAX` after `::` is the associated
/// constant of `usize`, not the parameter `MAX`, so the default has its value (it was refused
/// as an expression over a parameter, indexable-inc/blaze#3043). A word in a literal, a
/// lifetime, a comment and a number's digits and suffix (`1usize`) name nothing.
pub fn named(edition: parser::Edition, text: &str, params: &[(Name, u32)]) -> Named {
    let (outside, inside) = named_by_macro(edition, text, params);
    Named { self_ty: outside.self_ty || inside.self_ty, param: outside.param || inside.param }
}

/// Like [`named`], separating occurrences outside macro-invocation token trees (first) from
/// occurrences inside macro-invocation token trees (second).
pub fn named_by_macro(edition: parser::Edition, text: &str, params: &[(Name, u32)]) -> (Named, Named) {
    let mut outside = Named { self_ty: false, param: false };
    let mut inside = Named { self_ty: false, param: false };
    for (w, in_macro) in super::const_words::words_with_macro(edition, text) {
        let super::const_words::Word::Head(head) = w else { continue };
        let target = if in_macro { &mut inside } else { &mut outside };
        if head == "Self" {
            target.self_ty = true;
        } else if params.iter().any(|(n, _)| *n == Name::of(head)) {
            target.param = true;
        }
    }
    (outside, inside)
}

/// The need key of the anonymous constant whose checker key is `key`: its first 16 bytes are
/// the checker key (so `checker_of` gives it back and the names library finds its crate by
/// the prefix), the rest a hash under this module's own domain, so no library item has it.
pub fn need_key(key: ItemKey) -> LibKey {
    request_key(key, "blaze-ladder front2 anonymous constant need 1")
}

// Head discovery may probe a candidate that the checker never selects. Its
// evaluator files a refusal for that candidate. A lexical body's request is
// mandatory: eval_len and Consts::first must return its typed error to the
// requesting body. Both request classes project to the same checker key.
fn body_need_key(key: ItemKey) -> LibKey {
    request_key(key, "blaze-ladder front2 required body constant 1")
}

fn request_key(key: ItemKey, domain: &'static str) -> LibKey {
    let first = key.0.to_be_bytes();
    let rest = ContentId::of(domain, &first);
    let mut bytes = [0u8; 32];
    bytes[..16].copy_from_slice(&first);
    bytes[16..].copy_from_slice(&rest.0[..16]);
    blaze_id::ItemKey(ContentId(bytes))
}

impl Ask {
    /// The anonymous constant `text` of type `ty` written in `module`; `None` when `ty` has no
    /// written name ([`written_ty`]) or the text is empty.
    pub fn of(module: LibKey, ty: PNode, edition: parser::Edition, text: &str) -> Option<Ask> {
        let text = text.trim();
        let prim = written_ty(ty, edition, text)?;
        if text.is_empty() {
            return None;
        }
        let name = format!("{prim}: {text}").into_boxed_str();
        let need = need_key(anon_const_key(checker_of(module), &name));
        Some(Ask { need, module, ty, edition, name, text: text.into(), self_ty: None, body: None, head_owner: None, marked: None, shadowed_params: None })
    }

    /// The anonymous constant `text` of type `ty` written in block `scope` of the body `owner`
    /// (in `module`), for an expression that names an item declared in the body (alloy's
    /// `FixedBytes` `Display`: "const SEP_LEN: usize = '…'.len_utf8(); let mut buf = [0; 2 + 4 +
    /// SEP_LEN + 4];"). The Reference, "Statements", "Item declarations": "Declaring an item
    /// within a statement block restricts its scope to the block containing the statement",
    /// so the constant's names are read in that block and the blocks around it before the
    /// module ([`super::locals::Locals::find`], through `Locals::file_anon`). Its key is a
    /// function of (the module, the type, the text, the body, the block): the block's id is
    /// an ordinal of the body's lowering, a function of the body's text alone, as a local
    /// item's key is. `self_` is `Self` where the expression names it and `Self` is ground
    /// (front2/const_open.rs `ground_self`; der's `impl DecodeValue for u128`: "let mut buf =
    /// [0u8; (Self::BITS as usize / 8) + UNSIGNED_HEADROOM];" beside a body's `const
    /// UNSIGNED_HEADROOM`): the head is filed with both the block and that `Self` in scope,
    /// and the key says what `Self` is as [`Ask::of_self`]'s does. `None` as [`Ask::of`], or
    /// when `self_`'s node is neither a built-in type nor an ADT with no arguments.
    pub fn in_body(module: LibKey, ty: PNode, edition: parser::Edition, text: &str, owner: ItemKey, scope: u32, self_: Option<(tc::PTy, PNode)>) -> Option<Ask> {
        let text = text.trim();
        let prim = written_ty(ty, edition, text)?;
        if text.is_empty() {
            return None;
        }
        let name = match self_ {
            None => format!("{prim}: {text} in the body {:x} at block {scope}", owner.0),
            Some((_, PNode::Adt(adt, args))) if args.len == 0 => format!("{prim}: {text} in the body {:x} at block {scope} where Self is the type {:x}", owner.0, adt.0),
            Some((_, other)) => format!("{prim}: {text} in the body {:x} at block {scope} where Self is {}", owner.0, PRIMS.iter().find(|(_, n)| *n == other)?.0),
        }
        .into_boxed_str();
        let need = body_need_key(anon_const_key(checker_of(module), &name));
        Some(Ask { need, module, ty, edition, name, text: text.into(), self_ty: self_.map(|(t, _)| t), body: Some((owner, scope)), head_owner: None, marked: None, shadowed_params: None })
    }

    /// The anonymous constant `text` of type `ty` written in `module` where `Self` is the
    /// ground type `self_ty` (its node `self_node`: a built-in type, or an ADT with no generic
    /// arguments: front2/const_open.rs `ground_self`). The pinned core, library/core/src/num/
    /// uint_macros.rs, in `impl u16`: "pub const fn from_le_bytes(bytes: [u8;
    /// size_of::<Self>()]) -> Self". Its head is filed with that `Self` in scope
    /// ([`file_asked`]), so the expression is lowered and checked as written. Its key is a
    /// function of (the module, the type, the text, WHAT `Self` IS): `Self` by its built-in
    /// name or its ADT's key (a key from text), so `size_of::<Self>()` of `impl u16` and of
    /// `impl u32` in one module are two records (rule 21), and one head asked from two
    /// places is one. `None` as [`Ask::of`], or when `self_node` is neither.
    pub fn of_self(module: LibKey, ty: PNode, edition: parser::Edition, text: &str, self_ty: tc::PTy, self_node: PNode) -> Option<Ask> {
        let text = text.trim();
        let prim = written_ty(ty, edition, text)?;
        if text.is_empty() {
            return None;
        }
        let name = match self_node {
            PNode::Adt(adt, args) if args.len == 0 => format!("{prim}: {text} where Self is the type {:x}", adt.0),
            other => format!("{prim}: {text} where Self is {}", PRIMS.iter().find(|(_, n)| *n == other)?.0),
        }
        .into_boxed_str();
        let need = need_key(anon_const_key(checker_of(module), &name));
        Some(Ask { need, module, ty, edition, name, text: text.into(), self_ty: Some(self_ty), body: None, head_owner: None, marked: None, shadowed_params: None })
    }

    pub(super) fn in_head_item(
        self,
        owner: HeadOwner,
        exp_text: Option<&str>,
        site: Option<HeadSite<'_>>,
        edits: AVec<'static, TextEdit>,
        alloc: Alloc<'static>,
    ) -> Self {
        self.attach_head(owner, exp_text, site, edits.as_slice(), *edits.allocator(), alloc)
    }

    fn attach_head(
        mut self,
        owner: HeadOwner,
        exp_text: Option<&str>,
        site: Option<HeadSite<'_>>,
        edits: &[TextEdit],
        edits_alloc: Alloc<'static>,
        alloc: Alloc<'static>,
    ) -> Self {
        let mut hash = blaze_ids::Hasher::new("blaze-ladder head item anonymous constant 1");
        hash.part(self.member_name().as_bytes());
        hash.update(&owner.item.0.0);
        hash.update(&owner.offset.to_le_bytes());
        hash.update(&owner.len.to_le_bytes());
        match owner.expansion {
            Some(exp) => {
                hash.update(&[1]);
                hash.update(&exp.call.0.0);
                hash.update(&exp.root_call_offset.to_le_bytes());
            }
            None => {
                hash.update(&[0]);
            }
        }
        // Include the full substitution mapping: `BodyHost::place_of_call` remaps call columns
        // through `edits`, so replacing a long qualified constant with its literal value changes
        // later `column!()` positions even when the substituted text, owner, offset, and start
        // site are identical.
        for e in edits.iter() {
            hash.update(&[1]);
            hash.update(&e.sub_start.to_le_bytes());
            hash.update(&e.sub_end.to_le_bytes());
            hash.update(&e.orig_start.to_le_bytes());
            hash.update(&e.orig_end.to_le_bytes());
        }
        hash.update(&[0]);
        match site {
            Some(s) => {
                hash.update(&[1]);
                hash.update(&s.line.to_le_bytes());
                hash.update(&s.col.to_le_bytes());
                match s.file {
                    Some(f) => {
                        hash.update(&[1]);
                        hash.part(f.as_bytes());
                    }
                    None => {
                        hash.update(&[0]);
                    }
                }
            }
            None => {
                hash.update(&[0]);
            }
        }
        let mut member = Covariant::new(CapString::new(), alloc);
        with alloc = alloc {
            format_into(&mut member, format_args!("head {:x}", hash.finish()));
        }
        let key = anon_const_key(checker_of(self.module), member.as_str());
        self.need = if self.body.is_some() { body_need_key(key) } else { need_key(key) };
        let exp_text = with alloc = alloc {
            exp_text.map(|t| Covariant::new(CapString::from_str(t), alloc))
        };
        let edits = with alloc = edits_alloc {
            Covariant::new(CapVec::from_slice(edits), edits_alloc)
        };
        self.head_owner = Some(HeadOwned { owner, exp_text, edits, member });
        self
    }

    pub(super) fn head_owner(&self) -> Option<(HeadOwner, Option<&str>, &[TextEdit])> {
        self.head_owner.as_ref().map(|h| (h.owner, h.exp_text.as_ref().map(|text| text.as_str()), h.edits.as_slice()))
    }

    pub(super) fn carry_marks(self, rows: AVec<'static, (u32, TextMark)>) -> Self {
        self.attach_marks(rows.as_slice(), *rows.allocator())
    }

    fn attach_marks(mut self, rows: &[(u32, TextMark)], alloc: Alloc<'static>) -> Self {
        if !rows.is_empty() {
            let mut hash = blaze_ids::Hasher::new("blaze-ladder marked anonymous constant 1");
            hash.part(self.member_name().as_bytes());
            for &(offset, mark) in rows {
                hash.update(&offset.to_le_bytes()).update(&mark.to_bytes());
            }
            with alloc = alloc {
                let mut member = Covariant::new(CapString::new(), alloc);
                format_into(&mut member, format_args!("marked {:x}", hash.finish()));
                let key = anon_const_key(checker_of(self.module), member.as_str());
                self.need = if self.body.is_some() { body_need_key(key) } else { need_key(key) };
                let rows = Covariant::new(CapVec::from_slice(rows), alloc);
                self.marked = Some(Marked { member, rows });
            }
        }
        self
    }

    pub(super) fn with_shadowed_params(
        mut self,
        params: &[(Name, u32)],
        consts: &[(u32, tc::PTy)],
        alloc: Alloc<'static>,
    ) -> Self {
        if params.is_empty() {
            return self;
        }
        let mut hash = blaze_ids::Hasher::new("blaze-ladder shadowed params anonymous constant 1");
        hash.part(self.member_name().as_bytes());
        for &(name, idx) in params {
            let is_const = consts.iter().any(|(c, _)| *c == idx);
            hash.update(&name.0.to_le_bytes())
                .update(&idx.to_le_bytes())
                .update(&[u8::from(is_const)]);
        }
        with alloc = alloc {
            let mut member = Covariant::new(CapString::new(), alloc);
            format_into(&mut member, format_args!("shadowed {:x}", hash.finish()));
            let key = anon_const_key(checker_of(self.module), member.as_str());
            self.need = if self.body.is_some() { body_need_key(key) } else { need_key(key) };
            let params_vec = Covariant::new(CapVec::from_slice(params), alloc);
            let consts_vec = Covariant::new(CapVec::from_slice(consts), alloc);
            self.shadowed_params = Some(ShadowedParams { member, params: params_vec, consts: consts_vec });
        }
        self
    }

    fn member_name(&self) -> &str {
        if let Some(sp) = &self.shadowed_params {
            sp.member.as_str()
        } else if let Some(m) = &self.marked {
            m.member.as_str()
        } else if let Some(h) = &self.head_owner {
            h.member.as_str()
        } else {
            &self.name
        }
    }
}

/// If `text` contains a macro call (`!`), resolves its observable `(line, col)` and shown file
/// path relative to `item`'s scanned owner text (`offset` is the byte offset of `text` inside
/// `item`'s scanned owner text: `it.impl_header` for `Impl`, `it.text` otherwise).
pub(super) fn head_site_of<'n, S: super::source::NamesSource<'n>>(
    names: S,
    item: LibKey,
    offset: u32,
    text: &str,
) -> Option<HeadSite<'n>> {
    if !text.contains('!') {
        return None;
    }
    let header_off = names
        .seeded_text_of(item)
        .and_then(|it| it.impl_header.and_then(|hdr| blaze_scope::expansion_origins::offset_in(it.text, hdr)))
        .unwrap_or(0);
    blaze_mem::frame::task(blaze_mem::Tag::Parse, |frame| {
        let scratch = blaze_own::Erased::new(frame);
        let (krate, file_text, start, by_call) = crate::front2::program::lazy::body_place(names, item, scratch.handle()).ok()?;
        let at = if by_call { start } else { start.checked_add(header_off)?.checked_add(offset)? };
        let at = usize::try_from(at).ok()?;
        let line = blaze_expand::PlaceOf::Line.counted(file_text, at)?;
        let col = blaze_expand::PlaceOf::Column.counted(file_text, at)?;
        let file = super::body_host::body_file(names, krate, item).map(|f| f.shown);
        Some(HeadSite { line, col, file })
    })
}

/// Extracts token marks for each `(prefix_in_decl, slice_in_marks)` segment of a synthetic
/// declaration `decl` (such as `"const _: {ty_text} = {value_text};"` or
/// `"const _: bool = {body_expr};"`) and files the combined `TextMarks` into `columns` under
/// `item`. No-op when `marks` is `None` or no segment carries any marks.
pub(super) fn file_parts_marks<'n>(
    columns: &mut Columns<'n>,
    item: ItemKey,
    decl: &'n str,
    marks: Option<TextMarks<'_>>,
    parts: &[(usize, &str)],
    alloc: Alloc<'_>,
) -> Result<(), ColumnError> {
    let Some(marks) = marks else { return Ok(()) };
    let mut rows = guard(CapVec::new(), alloc);
    for &(prefix, part) in parts {
        let prefix_u32 = u32::try_from(prefix).map_err(|_| ColumnError::TooLarge { at: prefix })?;
        let Ok(slice_marks) = blaze_zir::body::mark_site::ItemMarks::of(part, marks) else { continue };
        for (offset, mark) in slice_marks.marked() {
            let at = prefix_u32.checked_add(offset).ok_or(ColumnError::TooLarge { at: usize::MAX })?;
            with alloc = alloc {
                rows.0.push((at, mark));
            }
        }
    }
    if rows.0.is_empty() {
        return Ok(());
    }
    rows.0.sort_unstable_by_key(|&(at, _)| at);
    let bytes = blaze_zir::body::mark_site::column_of_copy(decl, rows.0.as_slice(), alloc)?;
    let frame = *columns.allocator();
    let (column, _) = OriginsRef::open(frame.alloc_slice_copy(&bytes))?;
    columns.insert(item, TextMarks { text: decl, column });
    Ok(())
}

/// Move the expression's marks past the synthetic declaration prefix before passing the
/// text to the ordinary marked-item lowering.
fn file_marks<'n>(
    columns: &mut Columns<'n>,
    item: ItemKey,
    text: &'n str,
    prefix: usize,
    marked: &Marked,
    alloc: Alloc<'_>,
) -> Result<(), ColumnError> {
    let rows = with alloc = alloc {
        let mut rows = guard(CapVec::with_capacity(marked.rows.len()), alloc);
        for &(offset, mark) in marked.rows.iter() {
            let at = prefix + offset as usize;
            rows.0.push((u32::try_from(at).map_err(|_| ColumnError::TooLarge { at })?, mark));
        }
        rows
    };
    let bytes = blaze_zir::body::mark_site::column_of_copy(text, rows.0.as_slice(), alloc)?;
    let frame = *columns.allocator();
    let (column, _) = OriginsRef::open(frame.alloc_slice_copy(&bytes))?;
    columns.insert(item, TextMarks { text, column });
    Ok(())
}

/// The value of the constant expression `text` of type `ty` that names a ground `Self`
/// ([`Ask::of_self`]), read exactly as `Builder::const_value_bits` reads an anonymous
/// constant of the module: its bits once evaluated (`Heads::const_bits`), the evaluator's
/// refusal by the expression's name once it has refused (`Heads::anon_failed`),
/// [`Why::NeedConst`] naming it until the driver's `eval_len` has filed and evaluated it.
/// An expression whose type is unknown or is not `bool`, `char` or an integer is
/// [`Why::ConstPath`] naming its text.
#[expect(clippy::too_many_arguments, reason = "self-typed anonymous constant lookup with head owner, substitution edits, and token marks")]
pub fn self_value_typed<H: super::types::Heads + ?Sized>(
    heads: &H,
    module: LibKey,
    edition: parser::Edition,
    ty: Option<PNode>,
    orig_source: &str,
    text: &str,
    self_ty: tc::PTy,
    self_node: PNode,
    marks: Option<TextMarks<'_>>,
    head_owner: Option<(HeadOwner, Option<&str>, Option<HeadSite<'_>>)>,
    edits: Option<AVec<'static, TextEdit>>,
    r: blaze_surface::Range,
) -> Result<(u128, Option<PNode>), Why> {
    let source = text.trim();
    let Some(mut ask) = ty.and_then(|ty| Ask::of_self(module, ty, edition, source, self_ty, self_node)) else { return Err(Why::ConstPath(source.into(), r)) };
    if let Some(alloc) = heads.mark_alloc() {
        let carried_marks = if let Some(marks) = marks {
            let mark_edits = edits.as_deref().unwrap_or(&[]);
            match head_marks_with_edits(marks, orig_source.trim(), source, mark_edits, alloc, r)? {
                Some(rows) => Some(rows),
                None if names_crate(source) => {
                    return Err(Why::Unsupported(
                        "a `crate` path in a constant expression of a macro-written head whose text is not the item's (its tokens' marks are not read: anon.rs `self_value`)",
                        r,
                    ));
                }
                None => None,
            }
        } else {
            None
        };
        if let Some((owner, exp_text, site)) = head_owner {
            let edits = edits.unwrap_or_else(|| AVec::new_in(alloc));
            ask = ask.in_head_item(owner, exp_text, site, edits, alloc);
        }
        if let Some(rows) = carried_marks {
            ask = ask.carry_marks(rows);
        }
    }
    if let Some(bits) = heads.const_bits(ask.need) {
        return Ok((bits, heads.const_ty(ask.need)));
    }
    if let Some(why) = heads.anon_failed(ask.need) {
        return Err(Why::ConstPath(format!("{source}: {why}").into_boxed_str(), r));
    }
    let need = ask.need;
    if heads.ask_anon(ask) { Err(Why::NeedConst(need, r)) } else { Err(Why::ConstPath(source.into(), r)) }
}

/// The token marks of a HEAD's constant expression `orig` (a slice of the text `marks` are
/// of: a head a macro wrote), remapped to their positions in `asked` through the sorted,
/// non-overlapping substitution `edits` (from inherent associated-constant substitution,
/// qualified associated-constant substitution, or their composition via [`compose_edits`];
/// marks inside a replaced leaf are dropped with the leaf since its replacement is a literal).
/// `Ok(None)`: `orig` is not a slice of `marks`'s text (e.g. a type macro's expansion lowered
/// inside the head's view), or `edits` is empty while `orig != asked`; the caller decides.
pub(super) fn head_marks_with_edits(
    marks: blaze_scope::crate_roots::TextMarks<'_>,
    orig: &str,
    asked: &str,
    edits: &[TextEdit],
    alloc: Alloc<'static>,
    r: blaze_surface::Range,
) -> Result<Option<AVec<'static, (u32, TextMark)>>, Why> {
    let Ok(item) = blaze_zir::body::mark_site::ItemMarks::of(orig, marks) else { return Ok(None) };
    let mut rows = AVec::new_in(alloc);
    if edits.is_empty() {
        if orig != asked {
            return Ok(None);
        }
        for row in item.marked() {
            rows.push(row);
        }
        return Ok(Some(rows));
    }
    let off = |why: &'static str| Why::Program(format!("a marked constant expression `{orig}` asked as `{asked}`: {why}").into_boxed_str(), r);
    let at = |i: usize| u32::try_from(i).map_err(|_| off("past 4 GiB"));
    let mut marked = item.marked().peekable();
    // Copies `orig[from..to]`, found at `asked[out..]`, with its marks.
    let mut copy = |from: usize, to: usize, out: usize, rows: &mut AVec<'static, (u32, TextMark)>| -> Result<usize, Why> {
        let seg = orig.get(from..to).ok_or_else(|| off("a leaf off a char boundary"))?;
        if !asked.get(out..).is_some_and(|rest| rest.starts_with(seg)) {
            return Err(off("the text between two leaves is not copied"));
        }
        while let Some(&(start, mark)) = marked.peek() {
            let s = usize::try_from(start).map_err(|_| off("past 4 GiB"))?;
            if s >= to {
                break;
            }
            marked.next();
            if s >= from {
                rows.push((at(s - from + out)?, mark));
            }
        }
        Ok(out + seg.len())
    };
    let (mut orig_at, mut sub_at) = (0usize, 0usize);
    for edit in edits {
        let o_s = usize::try_from(edit.orig_start).map_err(|_| off("past 4 GiB"))?;
        let o_e = usize::try_from(edit.orig_end).map_err(|_| off("past 4 GiB"))?;
        let s_s = usize::try_from(edit.sub_start).map_err(|_| off("past 4 GiB"))?;
        let s_e = usize::try_from(edit.sub_end).map_err(|_| off("past 4 GiB"))?;
        if o_s < orig_at || o_e < o_s || s_s < sub_at || s_e < s_s {
            return Err(off("substitution edits are out of order"));
        }
        sub_at = copy(orig_at, o_s, sub_at, &mut rows)?;
        if sub_at != s_s {
            return Err(off("substitution edit start disagrees with copied text"));
        }
        orig_at = o_e;
        sub_at = s_e;
    }
    sub_at = copy(orig_at, orig.len(), sub_at, &mut rows)?;
    if sub_at != asked.len() {
        return Err(off("text past the last leaf"));
    }
    Ok(Some(rows))
}

/// Whether `text` has the word `crate` (a `crate::` path, or the `crate` an expansion wrote for
/// another crate's `$crate`): what a constant expression's missing marks would misread.
pub(super) fn names_crate(text: &str) -> bool {
    let word = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let b = text.as_bytes();
    let mut from = 0usize;
    while let Some(i) = text.get(from..).and_then(|t| t.find("crate")) {
        let (s, e) = (from + i, from + i + 5);
        if (s == 0 || !word(b[s - 1])) && b.get(e).is_none_or(|&c| !word(c)) {
            return true;
        }
        from = e;
    }
    false
}

/// A body's anonymous constant is required. Return its bits or ask the driver
/// to evaluate it. A failure goes directly to the requesting body.
pub fn body_value<H: super::types::Heads + ?Sized>(heads: &H, ask: Ask, r: blaze_surface::Range) -> Result<u128, Why> {
    if let Some(bits) = heads.const_bits(ask.need) {
        return Ok(bits);
    }
    let need = ask.need;
    let text = ask.text.clone();
    if heads.ask_anon(ask) { Err(Why::NeedConst(need, r)) } else { Err(Why::ConstPath(text, r)) }
}

/// Files every anonymous constant the type builder asked for since the last call
/// (`Maps::anon_asked`) as a constant item's head in `store.fns`, its key in `keys`: after
/// this, `Consts::value(checker_of(ask.need))` lowers, checks and evaluates it. One already
/// filed is left as it is (its key says its type and text). Returns the head probes
/// eligible for batch evaluation, in asking order (e.g. enum discriminants).
/// A mandatory body need is evaluated by the driver that requested it.
pub fn file_asked<'n>(store: &mut Store<'n>, keys: &mut Keys) -> Result<Vec<LibKey, Alloc<'static>>, FileFail> {
    let asked = core::mem::replace(&mut *store.maps.anon_asked.borrow_mut(), blaze_own::Vec::new_in(store.tys.alloc()));
    let mut needs = Vec::with_capacity_in(asked.len(), store.tys.alloc());
    for a in asked.iter() {
        if a.body.is_none() {
            needs.push(a.need);
        }
        let module = keys.item(a.module).map_err(FileFail::Clash)?;
        let key = keys.member(module, MemberKind::Anon, a.member_name()).map_err(FileFail::Clash)?;
        // A body's constant reads its names in the block it is written in first.
        if let Some((owner, scope)) = a.body {
            store.locals.file_anon(key, owner, scope);
        }
        let prim = written_ty(a.ty, a.edition, &a.text).ok_or(FileFail::NoName(a.ty))?;
        if let Some((owner, exp_text, edits)) = a.head_owner() {
            let prefix = "const _: ".len() + prim.len() + " = { ".len();
            if let Ok(prefix) = u32::try_from(prefix) {
                store.locals.file_head_anon(key, owner, exp_text, edits, prefix);
            }
        }
        if store.fns.contains_key(&key) {
            continue;
        }
        let alloc = store.tys.alloc();
        let mut declaration = blaze_own::format_in!(alloc, "const _: {prim} = {{ ");
        let prefix = declaration.len();
        declaration.push_str(&a.text);
        declaration.push_str(" };");
        let text = store.locals.keep_text(&declaration);
        if let Some(marked) = &a.marked {
            file_marks(&mut store.anon_marks, key, text, prefix, marked, alloc)
                .map_err(|error| FileFail::Marks { item: key, error })?;
        }
        let output = intern(&mut store.tys, a.ty).map_err(FileFail::Type)?;
        let header = tc::FnPtrHeader::RUST;
        let mut shadowed_params = AVec::new_in(alloc);
        let mut shadowed_consts = AVec::new_in(alloc);
        if let Some(sp) = &a.shadowed_params {
            shadowed_params.extend_from_slice(sp.params.as_slice());
            shadowed_consts.extend_from_slice(sp.consts.as_slice());
        }
        // An array length or a const argument's constant: no clause, no lifetime in scope.
        store.preds.insert(key, Preds::new_in(super::heads_regions::Scope::new_in(alloc)));
        store.fns.insert(
            key,
            FnHead {
                lib: a.module,
                text,
                text_prefix: None,
                text_inline: true,
                container: None,
                parent: 0,
                own: 0,
                declared: 0,
                self_param: false,
                header,
                c_variadic: false,
                qualifiers: FnQualifiers::CONST.note_lifetimes(text),
                const_unstable: None,
                allow_const_fn_unstable: AVec::new_in(alloc),
                cost: tc::CostContract::NONE,
                effects: blaze_effects::ItemRow::Unmarked,
                linear_type_params: 0,
                consumes_params: 0,
                param_views: blaze_own::Vec::new_in(alloc),
                effect_type_params: AVec::new_in(alloc),
                legacy_const_generics: AVec::new_in(alloc),
                inputs: AVec::new_in(alloc),
                output,
                using_params: AVec::new_in(alloc),
                explicit_empty_using: false,
                return_regions: AVec::new_in(alloc),
                param_regions: AVec::new_in(alloc),
                has_body: true,
                module: a.module,
                params: shadowed_params,
                consts: shadowed_consts,
                bounds: AVec::new_in(alloc),
                // `Self` for an expression that names it ([`Ask::of_self`]): the ground type
                // itself, with no trait (the expression is not a member of the impl).
                self_: match a.self_ty {
                    Some(t) => SelfTy::Ty(t, None),
                    None => SelfTy::None,
                },
                self_assoc: AVec::new_in(alloc),
            },
        );
    }
    Ok(needs)
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_expand::origin_column::TextMark;
    use blaze_expand::{DefSite, Edition, Transparency};
    use blaze_id::CrateItemKey;

    #[test]
    fn anonymous_const_key_distinguishes_marked_roots_and_their_positions() {
        // A rendered foreign `$crate` is the word `crate` with an opaque root mark.
        // Either of these roots can be foreign, and the other can belong to the caller.
        let expr = "crate::A == crate::B";
        let ask = Ask::in_body(LibKey(ContentId([3; 32])), PNode::Bool, parser::Edition::Edition2021, expr, ItemKey(7), 1, None).expect("a bool constant in block 1");
        let key = |offset: u32, defining_crate: u8| {
            let marks = [(
                offset,
                TextMark {
                    site: DefSite { krate: CrateItemKey(ContentId([defining_crate; 32])), module: None },
                    transparency: Transparency::Opaque,
                    edition: Edition::E2021,
                    local_inner: false,
                    hygiene: 0,
                },
            )];
            ask.clone().attach_marks(&marks, blaze_own::testing::heap().alloc()).need
        };
        let left = key(0, 4);
        assert_eq!(left, key(0, 4), "identical semantic inputs share the value");
        assert_ne!(left, ask.need, "the unmarked root selects the calling crate");
        assert_ne!(left, key(0, 5), "the left root selects a different defining crate");
        assert_ne!(left, key(expr.rfind("crate").expect("second root") as u32, 4), "the foreign root now qualifies B");
    }

    #[test]
    fn anonymous_const_key_distinguishes_head_owner_and_offset() {
        let alloc = blaze_own::testing::heap().alloc();
        let module = LibKey(ContentId([1; 32]));
        let expr = "pub enum Tag { A } core::mem::size_of::<Tag>()";
        let base = Ask::of(module, PNode::Uint(tc::UintTy::Usize), parser::Edition::Edition2021, expr).expect("usize anon const");
        let item_a = LibKey(ContentId([2; 32]));
        let item_b = LibKey(ContentId([3; 32]));
        let owner = |item, offset| HeadOwner { item, offset, len: expr.len() as u32, expansion: None };
        let a_at_10 = base.clone().attach_head(owner(item_a, 10), None, None, &[], alloc, alloc);
        let a_at_10_again = base.clone().attach_head(owner(item_a, 10), None, None, &[], alloc, alloc);
        let a_at_20 = base.clone().attach_head(owner(item_a, 20), None, None, &[], alloc, alloc);
        let b_at_10 = base.clone().attach_head(owner(item_b, 10), None, None, &[], alloc, alloc);
        let a_line_3 = base.clone().attach_head(owner(item_a, 10), None, Some(HeadSite { line: 3, col: 5, file: Some("src/a.rs") }), &[], alloc, alloc);
        let a_line_4 = base.clone().attach_head(owner(item_a, 10), None, Some(HeadSite { line: 4, col: 5, file: Some("src/a.rs") }), &[], alloc, alloc);
        let a_file_b = base.clone().attach_head(owner(item_a, 10), None, Some(HeadSite { line: 3, col: 5, file: Some("src/b.rs") }), &[], alloc, alloc);
        assert_eq!(a_at_10.need, a_at_10_again.need, "identical head owner and offset share one key");
        assert_ne!(a_at_10.need, base.need, "head-owned anon const differs from unowned");
        assert_ne!(a_at_10.need, a_at_20.need, "different offsets in the same item get distinct keys");
        assert_ne!(a_at_10.need, b_at_10.need, "different enclosing items get distinct keys");
        assert_ne!(a_line_3.need, a_line_4.need, "shifting an enclosing item's line invalidates the cached key");
        assert_ne!(a_line_3.need, a_file_b.need, "changing the enclosing item's shown file invalidates the cached key");
        assert_ne!(a_line_3.need, a_at_10.need, "positioned key differs from unpositioned key");
        // Marks compose with head owner without dropping owner identity.
        let mark = TextMark {
            site: DefSite { krate: CrateItemKey(ContentId([4; 32])), module: None },
            transparency: Transparency::Opaque,
            edition: Edition::E2021,
            local_inner: false,
            hygiene: 0,
        };
        let marks = [(0, mark)];
        assert_ne!(a_at_10.attach_marks(&marks, alloc).need, b_at_10.attach_marks(&marks, alloc).need, "marks preserve head owner distinction");
        // Composed substitution edits map final offsets back to original offsets in either order.
        let first = [TextEdit { sub_start: 15, sub_end: 21, orig_start: 15, orig_end: 19 }];
        let second = [TextEdit { sub_start: 0, sub_end: 6, orig_start: 0, orig_end: 12 }];
        let merged = with alloc = alloc {
            let mut merged = guard(CapVec::new(), alloc);
            compose_into(&first, &second, |edit| merged.0.push(edit)).expect("disjoint passes compose");
            merged
        };
        assert_eq!(orig_offset(merged.0.as_slice(), 18), Some(22));
        // Contained nested edits (e.g. `A::N` -> `2usize` inside `<[u8; 2usize] as Tr>::C` -> `7usize`)
        // supersede the inner `first` edits while preserving non-overlapping sibling edits.
        let nested_first = [
            TextEdit { sub_start: 6, sub_end: 12, orig_start: 6, orig_end: 10 },
            TextEdit { sub_start: 26, sub_end: 32, orig_start: 24, orig_end: 28 },
        ];
        let nested_second = [TextEdit { sub_start: 0, sub_end: 6, orig_start: 0, orig_end: 23 }];
        let nested_merged = with alloc = alloc {
            let mut merged = guard(CapVec::new(), alloc);
            compose_into(&nested_first, &nested_second, |edit| merged.0.push(edit)).expect("contained nested edits compose");
            merged
        };
        assert_eq!(
            nested_merged.0.as_slice(),
            &[
                TextEdit { sub_start: 0, sub_end: 6, orig_start: 0, orig_end: 21 },
                TextEdit { sub_start: 9, sub_end: 15, orig_start: 24, orig_end: 28 },
            ]
        );
        assert_eq!(orig_offset(nested_merged.0.as_slice(), 16), Some(29));
        // Distinct substitution edit lists at identical (text, owner, offset, site) get distinct keys.
        let site = Some(HeadSite { line: 3, col: 5, file: Some("src/a.rs") });
        let sub_edits = [TextEdit { sub_start: 0, sub_end: 7, orig_start: 0, orig_end: 15 }];
        let with_edits = base.clone().attach_head(owner(item_a, 10), None, site, &sub_edits, alloc, alloc);
        assert_ne!(with_edits.need, a_line_3.need, "changing substitution edits must change the head anon const key");
    }
}
