//! An `extern` block declared inside a body: the functions and statics it declares.
//!
//! The Reference, "External blocks": [items.extern.intro] "External blocks provide
//! declarations of items that are not defined in the current crate and are the basis of Rust's
//! foreign function interface." [items.extern.namespace] "The external block defines its
//! functions and statics in the value namespace of the module or block where it is located."
//! [items.extern.fn.body] "Functions within external blocks are declared in the same way as
//! other Rust functions, with the exception that they must not have a body and are instead
//! terminated by a semicolon." [items.extern.fn.safety] "A function declared in an extern block
//! is implicitly unsafe unless the safe function qualifier is present." [items.extern.static]
//! "Statics within external blocks are declared in the same way as statics outside of external
//! blocks, except that they do not have an expression initializing their value."
//! "Statements", "Item declarations": "An item declaration statement has a syntactic form
//! identical to an item declaration within a module."
//!
//! The pinned core's `panic_fmt` (library/core/src/panicking.rs) is the case that asks:
//! `unsafe extern "Rust" { #[lang = "panic_impl"] fn panic_impl(pi: &PanicInfo<'_>) -> !; }`
//! written in its body, then `unsafe { panic_impl(&pi) }`.
//!
//! What is here: the block's text read by the ONE outline every module-level `extern` block is
//! read by (`blaze_zir::file_items::outline_item`): its ABI as written and, per declared fn or
//! static, the name, the text (attributes included, as a module-level foreign item's text is)
//! and whether `safe` is written. [`super::locals`]'s `Locals::keep` files each as a row of its
//! block, of kind fn or static, so the body's path lookup and the store's head (`Store::step`,
//! from the text) are those of any local fn or static: no second path.

use blaze_expand::{CfgAttrError, CfgPredicateError, Delim, TokenKind};
use blaze_zir::body::{Cfg, CfgAnswer};
use blaze_own::{Alloc, cap::{String, Vec}};
use blaze_scope::items_record::wasm_import_attr;
use crate::guarded::Covariant;
use blaze_surface::{AttrKind, Edition, ItemDetail, Range};

/// What a foreign item of a block is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ForeignKind {
    Fn,
    Static,
}

/// One fn or static an `extern` block declares, as ranges and slices of the block's text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Declared<'t> {
    pub kind: ForeignKind,
    /// Its name, without `r#`.
    pub name: &'t str,
    /// Its text: from its first outer attribute or doc comment to its `;`.
    pub text: &'t str,
    /// Where `text` is in the block's text.
    pub at: Range,
    /// The enclosing block's active raw-dylib link list, before filename normalization.
    pub raw_dylib: Option<Result<&'t str, &'static str>>,
    /// The `safe` qualifier is written ("implicitly unsafe unless the safe function qualifier
    /// is present").
    pub safe: bool,
    /// Whether the enclosing `extern` block carries `#[link(wasm_import_module = ...)]`.
    pub wasm_import: bool,
}

/// What a local foreign item's head and the code builder ask beyond its text: its block's ABI
/// and its safety.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LocalForeign<'n> {
    pub kind: ForeignKind,
    /// The block's ABI string as written, quotes included (`"Rust"`); `"C"` for a bare
    /// `extern` (the Reference, "External blocks", "ABI": "By default external blocks assume
    /// that the library they are calling uses the standard C ABI").
    pub abi: &'n str,
    pub raw_dylib: Option<&'n str>,
    pub safe: bool,
    /// Whether the enclosing `extern` block carries `#[link(wasm_import_module = ...)]`.
    pub wasm_import: bool,
}

/// Why an `extern` block in a body was not read: each a form refused by name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// The outline reports a syntax error in the block's text.
    Syntax,
    /// The text is not exactly one `extern` block.
    NotOneBlock,
    /// A range of the outline lies outside the block's text.
    Range,
    /// A `#[cfg]` or `#[cfg_attr]` on a declaration whose tokens are no predicate (or no
    /// `cfg(..)` / `cfg_attr(..)` of one).
    CfgForm,
    /// A `#[cfg]` or `#[cfg_attr]` on a declaration asks an atom the crate's cfg set does not
    /// answer yet.
    CfgAtom,
    /// A comment between a declaration's qualifiers and its name: `safe` is read from the
    /// words there.
    Comment,
    /// A declaration with no name.
    Unnamed,
    /// A macro call in the block: what it declares is its expansion's.
    MacroCall,
    /// Anything else an `extern` block may hold (a foreign type).
    OtherItem,
}

impl Refused {
    /// The refusal's words, for `Why::Unsupported`.
    pub fn form(self) -> &'static str {
        match self {
            Refused::Syntax => "an extern block in a block whose text has a syntax error",
            Refused::NotOneBlock => "an extern block in a block whose text is not one extern block",
            Refused::Range => "an extern block in a block whose outline names a range outside its text",
            Refused::CfgForm => "a `cfg` or `cfg_attr` attribute that is no predicate, on a declaration of an extern block in a block",
            Refused::CfgAtom => "a `cfg` or `cfg_attr` attribute asking a cfg atom the crate's set does not answer, on a declaration of an extern block in a block",
            Refused::Comment => "a comment between the qualifiers and the name of a declaration of an extern block in a block",
            Refused::Unnamed => "a declaration without a name in an extern block in a block",
            Refused::MacroCall => "a macro call in an extern block in a block",
            Refused::OtherItem => "a declaration that is neither a fn nor a static in an extern block in a block",
        }
    }
}

impl core::fmt::Display for Refused {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.form())
    }
}

/// The ABI string of a bare `extern { .. }`.
const C_ABI: &str = "\"C\"";

fn slice(text: &str, r: Range) -> Result<&str, Refused> {
    let start = usize::try_from(r.start).map_err(|_| Refused::Range)?;
    let end = usize::try_from(r.end).map_err(|_| Refused::Range)?;
    text.get(start..end).ok_or(Refused::Range)
}

/// The ABI (as written, quotes included) and the declared fns and statics, in the order
/// written, of `block`: the whole text of one `extern` block item of `edition`, under the
/// crate's `cfg`. The Reference, "Conditional compilation": [cfg.attr.effect] "If any
/// predicate is false, the form is removed from the source code"; [cfg.cfg_attr.behavior]
/// "When the configuration predicate is true, cfg_attr expands out to the attributes listed
/// after the predicate." So a declaration a `#[cfg]` is false for, or a `#[cfg_attr]` expands
/// to a false `cfg` for, is not declared; the other attributes a `cfg_attr` leaves
/// (`link_name`, as the pinned library's `core::arch` writes it) stay in the declaration's
/// text for its signature's lowering, which applies them under the same cfg
/// (`blaze_zir::body::lower_signature`).
pub fn declared<'t, 'a>(block: &'t str, edition: Edition, cfg: &mut dyn Cfg, alloc: Alloc<'a>) -> Result<(&'t str, Covariant<'a, Vec<Declared<'t>>>), Refused> {
    declared_for_target(block, edition, cfg, &[], alloc)
}

pub fn declared_for_target<'t, 'a>(
    block: &'t str, edition: Edition, cfg: &mut dyn Cfg, atoms: &[(&str, Option<&str>)], alloc: Alloc<'a>,
) -> Result<(&'t str, Covariant<'a, Vec<Declared<'t>>>), Refused> {
    let outline = blaze_zir::file_items::outline_with_syntax(
        block, edition, blaze_zir::Bodies::Skipped, parser::Extensions::NONE, cfg.verification_enabled(), alloc,
    );
    if !outline.errors().is_empty() {
        return Err(Refused::Syntax);
    }
    let mut top = outline.children(None);
    let (Some((at, item)), None) = (top.next(), top.next()) else { return Err(Refused::NotOneBlock) };
    let ItemDetail::ExternBlock { abi } = item.detail else { return Err(Refused::NotOneBlock) };
    let abi = match abi {
        None => C_ABI,
        Some(r) => {
            let written = slice(block, Range::new(item.range.start + r.start, item.range.start + r.end))?.trim();
            written.strip_prefix("extern").unwrap_or(written).trim()
        }
    };
    let block_text = slice(block, item.range)?;
    let mut wasm_import = false;
    for a in outline.attrs(item) {
        if matches!(a.kind, AttrKind::Cfg | AttrKind::CfgAttr) {
            let raw = slice(block_text, a.range)?;
            // The expander takes an outer attribute. An inner block attribute
            // applies to this same block, with identical predicate and metas.
            let mut outer = Covariant::new(String::new(), alloc);
            let attr = if a.inner {
                with alloc = alloc {
                    outer.push_str("#[");
                    outer.push_str(blaze_scope::task::strip_attr(raw));
                    // strip_attr trims the newline ending a trailing line comment.
                    outer.push_str("\n]");
                }
                outer.as_str()
            } else {
                raw
            };
            if !attr_keeps(attr, a.kind, edition, cfg, alloc, Some(&mut wasm_import))? {
                return Ok((abi, Covariant::new(Vec::new(), alloc)));
            }
        } else if a.kind == AttrKind::Other {
            wasm_import |= wasm_import_attr(slice(block_text, a.range)?);
        }
    }
    let raw_dylib = if super::links::windows_arm64(atoms) {
        let target = blaze_scope::task::Cfg::from_atoms(atoms, alloc);
        blaze_scope::task::item_attrs(&target, &outline, item, block, alloc).raw_dylib
    } else {
        None
    };
    let mut out = Covariant::new(Vec::new(), alloc);
    for (_, child) in outline.children(Some(at)) {
        // A form the reading refuses is refused only when the cfg keeps it ([cfg.attr.effect]:
        // a removed form is not there to refuse).
        let kind = match child.detail {
            ItemDetail::Fn { .. } => Ok(ForeignKind::Fn),
            ItemDetail::Static { .. } => Ok(ForeignKind::Static),
            ItemDetail::MacroCall { .. } => Err(Refused::MacroCall),
            ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union | ItemDetail::Trait
            | ItemDetail::TraitAlias | ItemDetail::Impl | ItemDetail::Const { .. }
            | ItemDetail::TypeAlias | ItemDetail::Mod { .. } | ItemDetail::Use { .. }
            | ItemDetail::ExternCrate { .. } | ItemDetail::ExternBlock { .. }
            | ItemDetail::MacroRules { .. } | ItemDetail::MacroDef | ItemDetail::Variant { .. }
            | ItemDetail::Field { .. } | ItemDetail::Error | ItemDetail::Unhandled { .. } => Err(Refused::OtherItem),
        };
        let text = slice(block, child.range)?;
        // Where its attributes and doc comments end: its qualifiers start there.
        let mut head = 0u32;
        // Whether every `cfg` on it (written, or left by a `cfg_attr`) holds; the first false
        // one removes it and the rest are not asked, as `all` asks no more after a false one.
        let mut kept = true;
        for a in outline.attrs(child) {
            if kept && !a.inner && matches!(a.kind, AttrKind::Cfg | AttrKind::CfgAttr) {
                kept = attr_keeps(slice(text, a.range)?, a.kind, edition, cfg, alloc, None)?;
            }
            if !a.inner {
                head = head.max(a.range.end);
            }
        }
        if !kept {
            continue;
        }
        let kind = kind?;
        let name = child.name.ok_or(Refused::Unnamed)?;
        if name.start < head {
            return Err(Refused::Range);
        }
        let quals = slice(text, Range::new(head, name.start))?;
        if quals.contains("//") || quals.contains("/*") {
            return Err(Refused::Comment);
        }
        let safe = quals.split_whitespace().any(|w| w == "safe");
        let name = slice(text, name)?;
        let name = name.strip_prefix("r#").unwrap_or(name);
        with alloc = alloc { out.push(Declared { kind, name, text, at: child.range, safe, wasm_import, raw_dylib }) };
    }
    Ok((abi, out))
}

/// Whether the declaration the outer attribute `attr` (its text from the `#`, of kind `kind`:
/// `Cfg` or `CfgAttr`) is written on stays under `cfg`: a `#[cfg(p)]` keeps it when `p` holds;
/// a `#[cfg_attr(p, ..)]` keeps it unless `p` holds and one of the attributes it expands to
/// (nested `cfg_attr`s applied: blaze-expand's `cfg_attr_metas`) is a `cfg(q)` with `q`
/// false. An atom the set does not answer, or tokens that are no such attribute, are refused
/// by name. The predicate's reading is blaze-expand's (`cfg_predicate_at`), the one every
/// `#[cfg]` and `cfg!` is read by.
fn attr_keeps(
    attr: &str, kind: AttrKind, edition: Edition, cfg: &mut dyn Cfg, alloc: Alloc<'_>, mut wasm_import: Option<&mut bool>,
) -> Result<bool, Refused> {
    let tokens = blaze_expand::lex(attr, edition, alloc).map_err(|_| Refused::CfgForm)?;
    let cfg_version = cfg.cfg_version_enabled();
    let mut atom = |name: &str, value: Option<&str>| match cfg.atom(name, value) {
        CfgAnswer::Yes => Ok(true),
        CfgAnswer::No => Ok(false),
        CfgAnswer::Need => Err(()),
    };
    let predicate = |e: CfgPredicateError<()>| match e {
        CfgPredicateError::Atom(()) => Refused::CfgAtom,
        CfgPredicateError::Malformed { .. }
        | CfgPredicateError::NotTakesOne { .. }
        | CfgPredicateError::UnstableCfgVersion { .. } => Refused::CfgForm,
    };
    let list = tokens.tokens();
    let index = |at: usize| u32::try_from(at).map_err(|_| Refused::CfgForm);
    // The metas to test, as token ranges of `attr`: a `#[cfg(..)]`'s own (inside its
    // brackets), or what a `#[cfg_attr(..)]` leaves under `cfg`.
    let single;
    let expanded;
    let metas = match kind {
        AttrKind::Cfg => {
            let is_hash = list.first().is_some_and(|t| matches!(t.kind, TokenKind::Punct { char: '#', .. }));
            let is_bracket = list.get(1).is_some_and(|t| matches!(t.kind, TokenKind::Open(Delim::Bracket)));
            let last = list.len().checked_sub(1).ok_or(Refused::CfgForm)?;
            if !(is_hash && is_bracket && tokens.close_of(1) == Some(last)) {
                return Err(Refused::CfgForm);
            }
            single = index(2)?..index(last)?;
            core::slice::from_ref(&single)
        }
        AttrKind::CfgAttr => {
            expanded = blaze_expand::cfg_attr_metas_with_version(&tokens, cfg_version, alloc, &mut atom).map_err(|e| match e {
                CfgAttrError::Predicate(p) => predicate(p),
                CfgAttrError::NotCfgAttr | CfgAttrError::NoPredicate { .. } => Refused::CfgForm,
            })?;
            expanded.as_slice()
        }
        // Only the two kinds above are asked for (`declared`).
        AttrKind::Doc | AttrKind::Path { .. } | AttrKind::MacroExport | AttrKind::Other => return Err(Refused::CfgForm),
    };
    for m in metas.iter() {
        let start = usize::try_from(m.start).map_err(|_| Refused::CfgForm)?;
        let end = usize::try_from(m.end).map_err(|_| Refused::CfgForm)?;
        let span = list.get(start..end).ok_or(Refused::CfgForm)?;
        let named = span.first().is_some_and(|t| matches!(t.kind, TokenKind::Ident { .. }));
        if !named || tokens.text_at(start) != "cfg" {
            if kind == AttrKind::Cfg || (named && tokens.text_at(start) == "cfg_attr") {
                return Err(Refused::CfgForm);
            }
            // Use exactly the active metas from this expansion. Re-asking the
            // predicate can duplicate cfg reads or lose an unanswered atom.
            if let Some(found) = wasm_import.as_deref_mut() {
                let mut meta = Covariant::new(String::new(), alloc);
                with alloc = alloc {
                    let mut prev = None;
                    for token in span {
                        if prev.is_some_and(|kind| !blaze_expand::glued_in_text(kind, token.kind)) {
                            meta.push(' ');
                        }
                        blaze_expand::write_token(&tokens, token, &mut meta);
                        prev = Some(token.kind);
                    }
                }
                *found |= wasm_import_attr(meta.as_str());
            }
            continue;
        }
        if span.len() < 3 || !matches!(span.get(1).map(|t| t.kind), Some(TokenKind::Open(Delim::Paren))) || tokens.close_of(start + 1) != Some(end - 1) {
            return Err(Refused::CfgForm);
        }
        if !blaze_expand::cfg_predicate_at_with_version(&tokens, start + 2..end - 1, cfg_version, alloc, &mut atom).map_err(predicate)? {
            return Ok(false);
        }
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::super::heads::CrateCfg;
    use super::{Edition, Refused, declared};

    #[test]
    fn body_wasm_import_uses_active_block_attributes() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cfg = CrateCfg::atoms_only(&[("on", None)]);
        for (block, expected) in [
            ("extern { #![cfg(false) // comment\n] fn f(); }", None),
            ("extern { #![cfg_attr(all(), link(wasm_import_module = \"env\") // comment\n)] fn f(); }", Some(true)),
            ("extern { #![cfg_attr(all(), link(wasm_import_module = \"env\")) // comment\n] fn f(); }", Some(true)),
            (r#"#[link(wasm_import_module = "env")] extern "C" { fn f(); }"#, Some(true)),
            (r#"#[cfg_attr(on, cfg_attr(on, link(wasm_import_module = "env")))] extern "C" { fn f(); }"#, Some(true)),
            (r#"#[cfg_attr(off, link(wasm_import_module = "env"))] extern "C" { fn f(); }"#, Some(false)),
            (r#"#[cfg_attr(on, link(name = "wasm_import_module"))] extern "C" { fn f(); }"#, Some(false)),
            (r#"#[cfg_attr(on, link(wasm_import_module = "env"), cfg(off))] extern "C" { fn f(); }"#, None),
            (r#"#[cfg(off)] #[cfg_attr(not(), link(wasm_import_module = "env"))] extern "C" { fn f(); }"#, None),
        ] {
            let (_, rows) = crate::must_ok(declared(block, Edition::E2021, &mut cfg, alloc), "block attributes read");
            assert_eq!(rows.first().map(|row| row.wasm_import), expected, "{block}");
        }
        let invalid = r#"#[cfg_attr(not(), link(wasm_import_module = "env"))] extern "C" { fn f(); }"#;
        assert_eq!(declared(invalid, Edition::E2021, &mut cfg, alloc).err(), Some(Refused::CfgForm));
    }
}
