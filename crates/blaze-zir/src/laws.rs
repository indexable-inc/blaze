//! Direct ZIR extraction for Blaze's 2040 Lawful Traits (`law <name>(<params>): <expr>;` inside
//! `trait` blocks and erased `proof <name> = <expr_or_lean_ref>;` inside `impl` blocks).
//!
//! Zero runtime bytes, zero ABI impact, and strictly gated on Blaze editions
//! (`!view.extensions.is_none()`):
//! - Plain Rust crates (`edition = "2015"`..`"2024"`, `Extensions::NONE`) always yield empty law
//!   and proof lists.
//! - Both `law` and `proof` clauses are parsed as `SPEC_CLAUSE` instructions owned directly by
//!   their enclosing `ItemKind::Trait` / `ItemKind::Impl`, and are erased before runtime body
//!   lowering and codegen (never appearing as `ItemKind::Fn`/`Const`/`Type` children).

#![blaze::sans_io]

use blaze_own::Alloc;
use blaze_own::cap::Vec as CapVec;
use parser::SyntaxKind as K;

use crate::{ItemIdx, ItemKind, RangeU32, ZirInst, ZirTag, ZirView};

/// Extracted erased `law <name>(<params>): <expr>;` item from a lowered `ItemKind::Trait`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ZirTraitLaw<'a> {
    /// Owning `ItemKind::Trait` item index.
    pub trait_item: ItemIdx,
    /// `SPEC_CLAUSE` instruction index inside `ZirView`.
    pub inst: ZirInst,
    /// Law identifier (e.g. `"reflexive"`, `"subset_sound"`).
    pub name: &'a str,
    /// Raw parameter list slice inside `(...)` (trimmed).
    pub params_text: &'a str,
    /// Law predicate expression text between `:` and `;` (trimmed).
    pub expr_text: &'a str,
    /// Full raw-token range covering `law ... ;`.
    pub token_range: RangeU32,
}

/// Classification of the right-hand side of an erased `proof <law_name> = <rhs>;` item.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ZirProofKind<'a> {
    /// External zero-TCB Lean 4 theorem reference: `lean:<Module.Path.theorem>`.
    LeanTheorem(&'a str),
    /// Automatic in-process solver discharge request: `auto`.
    Auto,
    /// Explicit inline proof/witness expression text.
    Expr(&'a str),
}

/// Extracted erased `proof <law_name> = <expr_or_lean_ref>;` item from a lowered `ItemKind::Impl`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ZirImplProof<'a> {
    /// Owning `ItemKind::Impl` item index.
    pub impl_item: ItemIdx,
    /// `SPEC_CLAUSE` instruction index inside `ZirView`.
    pub inst: ZirInst,
    /// Name of the trait law being discharged (e.g. `"reflexive"`, `"subset_sound"`).
    pub law_name: &'a str,
    /// Parsed proof kind (`LeanTheorem`, `Auto`, or `Expr`).
    pub kind: ZirProofKind<'a>,
    /// Full raw-token range covering `proof ... ;`.
    pub token_range: RangeU32,
}

/// Slices source text in `view` spanning raw tokens `first..=last` (inclusive).
fn slice_token_span<'a>(view: ZirView<'a>, first: usize, last: usize) -> Option<&'a str> {
    if first > last || last >= view.token_ranges.len() {
        return None;
    }
    let lo = view.token_ranges.get(first)?.as_range().start;
    let hi = view.token_ranges.get(last)?.as_range().end;
    let Ok(text) = core::str::from_utf8(view.strings.get(lo..hi)?) else { return None };
    Some(text)
}

/// Reject truncated instruction columns before reading clauses.
fn clause_body(view: ZirView<'_>, item: ItemIdx, expected: ItemKind) -> Option<RangeU32> {
    let idx = usize::try_from(item.0).ok()?;
    if ItemKind::from_byte(*view.item_kind.get(idx)?) != Some(expected) {
        return None;
    }
    let body = *view.item_body_range.get(idx)?;
    let range = body.as_range();
    view.tags.get(range.clone())?;
    view.data.get(range.clone())?;
    view.inst_item.get(range.clone())?;
    view.inst_tokens.get(range)?;
    Some(body)
}

/// The checked word slice bounds all subsequent cursor and depth increments.
fn clause<'a>(view: ZirView<'a>, item: ItemIdx, inst: u32) -> Option<(ZirInst, RangeU32, usize, &'a [u32])> {
    let i = usize::try_from(inst).ok()?;
    if *view.inst_item.get(i)? != item.0
        || ZirTag::from_byte(*view.tags.get(i)?) != Some(ZirTag::Syntax)
        || *view.data.get(i)? & 0xffff != u64::from(u16::from(K::SPEC_CLAUSE))
    {
        return None;
    }
    let toks = *view.inst_tokens.get(i)?;
    let range = toks.as_range();
    let words = view.raw_tokens.get(range.clone())?;
    view.token_ranges.get(range.clone())?;
    if !words.iter().all(|&word| crate::body::valid_word(word)) {
        return None;
    }
    Some((ZirInst(inst), toks, range.start, words))
}

/// Validates a qualified dotted Lean 4 theorem path (e.g. `BlazeLir.LawfulTraits.nat_ord_refl`),
/// matching `blaze_verify::laws::LeanTheorem::parse` (at least 2 segments, <= 128 bytes).
fn is_valid_lean_path(path: &str) -> bool {
    if path.is_empty() || path.len() > 128 {
        return false;
    }
    let mut seg_count = 0usize;
    for part in path.split('.') {
        if part.is_empty() {
            return false;
        }
        let bytes = part.as_bytes();
        let Some(&first) = bytes.first() else {
            return false;
        };
        if !(first.is_ascii_alphabetic() || first == b'_') {
            return false;
        }
        if !bytes.iter().all(|&b| b.is_ascii_alphanumeric() || b == b'_' || b == b'\'') {
            return false;
        }
        seg_count += 1;
    }
    seg_count >= 2
}

/// Extracts all erased `law <name>(<params>): <expr>;` clauses declared directly inside
/// `trait_item` from a lowered [`ZirView`] (strictly gated on `!view.extensions.is_none()`).
///
/// Method-level `requires`/`ensures` clauses are owned by their `ItemKind::Fn` child and are
/// never returned here. Any clause whose lead keyword is not exact `"law"` is ignored.
pub fn extract_trait_laws<'a>(
    view: ZirView<'a>,
    trait_item: ItemIdx,
) -> CapVec<ZirTraitLaw<'a>> using alloc: Alloc<'_> {
    if view.extensions.is_none() {
        return CapVec::new();
    }
    let Some(body) = clause_body(view, trait_item, ItemKind::Trait) else { return CapVec::new() };
    let mut out = crate::scratch::vector::<ZirTraitLaw<'a>>(alloc);
    for row in body.start..body.end {
        let Some((inst, toks, start, words)) = clause(view, trait_item, row) else { continue };
        let end = toks.as_range().end;
        if words.len() < 6 {
            continue;
        }
        let kind_at = |index: usize| {
            words.get(index.checked_sub(start)?).copied().map(parser::word_kind)
        };
        // Lead keyword MUST be exact `"law"`.
        if view.raw_token_text(start) != "law" {
            continue;
        }
        if kind_at(start + 1) != Some(K::IDENT) {
            continue;
        }
        let name = view.raw_token_text(start + 1);
        if name.is_empty() { continue; }

        // Locate parameter list `(...)` (skipping optional `<generics>`, respecting `{ ... }` const
        // generic blocks so comparisons like `{ 1 < 2 }` never corrupt angle nesting).
        let mut cursor = start + 2;
        if cursor < end && kind_at(cursor) == Some(K::L_ANGLE) {
            let mut angle_depth = 0usize;
            let mut brace_depth = 0usize;
            while cursor < end {
                let Some(kind) = kind_at(cursor) else { break };
                if kind == K::L_CURLY {
                    brace_depth += 1;
                } else if kind == K::R_CURLY {
                    brace_depth = brace_depth.saturating_sub(1);
                } else if brace_depth == 0 && kind == K::L_ANGLE {
                    angle_depth += 1;
                } else if brace_depth == 0 && kind == K::R_ANGLE {
                    // Raw parser words split both arrows into joint punctuation.
                    // A composite THIN_ARROW or FAT_ARROW never enters this branch.
                    let Some(&prev) = view.raw_tokens.get(cursor - 1) else { break };
                    let arrow = prev & parser::JOINT != 0
                        && matches!(parser::word_kind(prev), K::MINUS | K::EQ);
                    if !arrow {
                        angle_depth -= 1;
                        if angle_depth == 0 {
                            cursor += 1;
                            break;
                        }
                    }
                }
                cursor += 1;
            }
        }
        if cursor >= end || kind_at(cursor) != Some(K::L_PAREN) {
            continue;
        }
        let lparen = cursor;
        let mut paren_depth = 0usize;
        let mut rparen = None;
        for t in lparen..end {
            let Some(kind) = kind_at(t) else { break };
            if kind == K::L_PAREN {
                paren_depth += 1;
            } else if kind == K::R_PAREN {
                paren_depth -= 1;
                if paren_depth == 0 {
                    rparen = Some(t);
                    break;
                }
            }
        }
        let Some(rp) = rparen else { continue };
        let colon = rp + 1;
        if colon >= end || kind_at(colon) != Some(K::COLON) {
            continue;
        }
        let semi = end - 1;
        if kind_at(semi) != Some(K::SEMICOLON) {
            continue;
        }
        if colon + 1 >= semi {
            continue;
        }
        let params_text = if lparen + 1 < rp {
            let Some(params) = slice_token_span(view, lparen + 1, rp - 1) else { continue };
            params.trim()
        } else {
            ""
        };
        let Some(expr_raw) = slice_token_span(view, colon + 1, semi - 1) else {
            continue;
        };
        out.push(ZirTraitLaw {
            trait_item,
            inst,
            name,
            params_text,
            expr_text: expr_raw.trim(),
            token_range: toks,
        });
    }
    out.into_inner()
}

/// Extracts all erased `proof <law_name> = <expr_or_lean_ref>;` clauses declared directly inside
/// `impl_item` from a lowered [`ZirView`] (strictly gated on `!view.extensions.is_none()`).
///
/// Any clause whose lead keyword is not exact `"proof"` is ignored.
pub fn extract_impl_proofs<'a>(
    view: ZirView<'a>,
    impl_item: ItemIdx,
) -> CapVec<ZirImplProof<'a>> using alloc: Alloc<'_> {
    if view.extensions.is_none() {
        return CapVec::new();
    }
    let Some(body) = clause_body(view, impl_item, ItemKind::Impl) else { return CapVec::new() };
    let mut out = crate::scratch::vector::<ZirImplProof<'a>>(alloc);
    for row in body.start..body.end {
        let Some((inst, toks, start, words)) = clause(view, impl_item, row) else { continue };
        let end = toks.as_range().end;
        if words.len() < 5 {
            continue;
        }
        let kind_at = |index: usize| {
            words.get(index.checked_sub(start)?).copied().map(parser::word_kind)
        };
        // Lead keyword MUST be exact `"proof"`.
        if view.raw_token_text(start) != "proof" {
            continue;
        }
        if kind_at(start + 1) != Some(K::IDENT) {
            continue;
        }
        if kind_at(start + 2) != Some(K::EQ) {
            continue;
        }
        let semi = end - 1;
        if kind_at(semi) != Some(K::SEMICOLON) {
            continue;
        }
        let law_name = view.raw_token_text(start + 1);
        if law_name.is_empty() { continue; }
        let rhs_start = start + 3;
        let rhs_end = semi - 1;
        if rhs_start > rhs_end {
            continue;
        }
        let Some(rhs_text) = slice_token_span(view, rhs_start, rhs_end) else {
            continue;
        };
        let rhs = rhs_text.trim();
        // Token-based classification for `<scheme> : <dotted.path>` (handles optional whitespace
        // around `:`, e.g. `lean:BlazeLir.LawfulTraits.nat_ord_refl` or `lean : M.t`).
        // Mirror the parser's single-colon test. A joint `::` starts a path.
        let Some(&colon) = view.raw_tokens.get(rhs_start + 1) else { continue };
        let is_scheme_ref = rhs_start + 2 <= rhs_end
            && kind_at(rhs_start) == Some(K::IDENT)
            && parser::word_kind(colon) == K::COLON
            && !(colon & parser::JOINT != 0
                && kind_at(rhs_start + 2) == Some(K::COLON));
        let kind = if is_scheme_ref {
            if view.raw_token_text(rhs_start) != "lean" {
                continue;
            }
            let Some(path_raw) = slice_token_span(view, rhs_start + 2, rhs_end) else {
                continue;
            };
            let thm = path_raw.trim();
            if is_valid_lean_path(thm) {
                ZirProofKind::LeanTheorem(thm)
            } else {
                continue;
            }
        } else if rhs == "auto" {
            ZirProofKind::Auto
        } else {
            ZirProofKind::Expr(rhs)
        };
        out.push(ZirImplProof {
            impl_item,
            inst,
            law_name,
            kind,
            token_range: toks,
        });
    }
    out.into_inner()
}

#[cfg(test)]
mod tests {
    use super::{ItemIdx, ItemKind, ZirProofKind, ZirView, extract_impl_proofs, extract_trait_laws};
    use crate::{Edition, Extensions, lower_file};
    use crate::scratch::guard;

    fn item_index(view: ZirView<'_>, kind: ItemKind) -> Result<ItemIdx, std::string::String> {
        let index = view.item_kind.iter().position(|&byte| byte == kind.byte())
            .ok_or_else(|| std::format!("missing {kind:?} item"))?;
        u32::try_from(index).map(ItemIdx).map_err(|err| std::format!("{kind:?} index: {err}"))
    }

    #[test]
    fn arrows_inside_law_generics_do_not_close_the_parameter_list() -> Result<(), crate::ParseError> {
        let alloc = blaze_own::testing::heap().alloc();
        let ext = parser::BlazeEdition::Blaze2026_11.default_extensions();
        let src = br#"
            trait T {
                law must<F: Fn() -> bool>(f: F): false;
                law mapped<F: Fn(ty!(x => y))>(g: F): true;
            }
        "#;
        with alloc = alloc {
            let file = guard(lower_file(src, Edition::Edition2024, ext)?, alloc);
            let laws = guard(extract_trait_laws(file.view(), ItemIdx(0)), alloc);
            assert_eq!(laws.len(), 2);
            assert_eq!(laws.as_slice()[0].params_text, "f: F");
            assert_eq!(laws.as_slice()[0].expr_text, "false");
            assert_eq!(laws.as_slice()[1].params_text, "g: F");
        }
        Ok(())
    }

    #[test]
    fn proof_paths_are_expressions_even_with_a_scheme_name() -> Result<(), crate::ParseError> {
        let alloc = blaze_own::testing::heap().alloc();
        let ext = parser::BlazeEdition::Blaze2026_11.default_extensions();
        let src = br#"
            impl T for S {
                proof must = helpers::witness();
                proof other = lean::witness();
                proof external = lean : M.t;
            }
        "#;
        with alloc = alloc {
            let file = guard(lower_file(src, Edition::Edition2024, ext)?, alloc);
            let proofs = guard(extract_impl_proofs(file.view(), ItemIdx(0)), alloc);
            assert_eq!(proofs.len(), 3);
            assert_eq!(proofs.as_slice()[0].kind, ZirProofKind::Expr("helpers::witness()"));
            assert_eq!(proofs.as_slice()[1].kind, ZirProofKind::Expr("lean::witness()"));
            assert_eq!(proofs.as_slice()[2].kind, ZirProofKind::LeanTheorem("M.t"));
        }
        Ok(())
    }

    #[test]
    fn extracts_trait_laws_and_impl_proofs_and_erases_them_from_runtime_items() -> Result<(), std::string::String> {
        let alloc = blaze_own::testing::heap().alloc();
        let ext = parser::BlazeEdition::Blaze2026_11.default_extensions();
        let src = br#"
            trait LawfulOrd<T> {
                fn cmp(&self, a: &T, b: &T) -> Ordering;
                law reflexive(&self, a: &T): self.cmp(a, a) == Ordering::Equal;
                law antisymmetric(&self, a: &T, b: &T): self.cmp(a, b) == self.cmp(b, a).reverse();
                law transitive(&self, a: &T, b: &T, c: &T): true;
            }

            impl LawfulOrd<i64> for NaturalOrd {
                fn cmp(&self, a: &i64, b: &i64) -> Ordering { a.cmp(b) }
                proof reflexive = lean:BlazeLir.LawfulTraits.nat_ord_refl;
                proof antisymmetric = auto;
                proof transitive = a <= b && b <= c;
            }
        "#;

        with alloc = alloc {
            let file = guard(lower_file(src, Edition::Edition2024, ext)
                .map_err(|err| std::format!("lower lawful trait file: {err:?}"))?, alloc);
            let view = file.view();

            let trait_idx = item_index(view, ItemKind::Trait)?;
            let impl_idx = item_index(view, ItemKind::Impl)?;

            // Erasure check: ONLY runtime `fn cmp` items appear as children of Trait and Impl!
            let trait_children: usize = (0..view.item_kind.len())
                .filter(|&i| view.item_parent[i] == trait_idx.0)
                .count();
            let impl_children: usize = (0..view.item_kind.len())
                .filter(|&i| view.item_parent[i] == impl_idx.0)
                .count();
            assert_eq!(trait_children, 1, "laws must be erased from runtime trait children");
            assert_eq!(impl_children, 1, "proofs must be erased from runtime impl children");

            let laws = guard(extract_trait_laws(view, trait_idx), alloc);
            assert_eq!(laws.len(), 3);
            assert_eq!(laws.as_slice()[0].name, "reflexive");
            assert_eq!(laws.as_slice()[0].params_text, "&self, a: &T");
            assert_eq!(laws.as_slice()[0].expr_text, "self.cmp(a, a) == Ordering::Equal");
            assert_eq!(laws.as_slice()[1].name, "antisymmetric");
            assert_eq!(laws.as_slice()[2].name, "transitive");

            let proofs = guard(extract_impl_proofs(view, impl_idx), alloc);
            assert_eq!(proofs.len(), 3);
            assert_eq!(proofs.as_slice()[0].law_name, "reflexive");
            assert_eq!(
                proofs.as_slice()[0].kind,
                ZirProofKind::LeanTheorem("BlazeLir.LawfulTraits.nat_ord_refl")
            );
            assert_eq!(proofs.as_slice()[1].law_name, "antisymmetric");
            assert_eq!(proofs.as_slice()[1].kind, ZirProofKind::Auto);
            assert_eq!(proofs.as_slice()[2].law_name, "transitive");
            assert_eq!(proofs.as_slice()[2].kind, ZirProofKind::Expr("a <= b && b <= c"));
        }
        Ok(())
    }

    #[test]
    fn plain_rust_extensions_none_yields_no_laws_or_proofs_and_ignores_non_law_keywords() -> Result<(), std::string::String> {
        let alloc = blaze_own::testing::heap().alloc();
        let plain_src = br#"
            trait Plain {
                fn law(&self) -> bool;
            }
            impl Plain for () {
                fn law(&self) -> bool { true }
            }
        "#;
        with alloc = alloc {
            let file = guard(lower_file(plain_src, Edition::Edition2024, Extensions::NONE)
                .map_err(|err| std::format!("lower plain Rust file: {err:?}"))?, alloc);
            let view = file.view();
            let laws = guard(extract_trait_laws(view, ItemIdx(0)), alloc);
            assert!(laws.is_empty());

            // In Blaze edition, a bogus lead keyword (`bogus foo(a: i32): true;`) is NOT a law.
            let ext = parser::BlazeEdition::Blaze2026_11.default_extensions();
            let bogus_src = br#"
                trait T {
                    bogus foo(a: i32): true;
                }
                impl T for () {
                    bogus foo = auto;
                }
            "#;
            let bogus_file = guard(lower_file(bogus_src, Edition::Edition2024, ext)
                .map_err(|err| std::format!("lower bogus file: {err:?}"))?, alloc);
            let bv = bogus_file.view();
            let trait_idx = item_index(bv, ItemKind::Trait)?;
            let impl_idx = item_index(bv, ItemKind::Impl)?;
            let blaws = guard(extract_trait_laws(bv, trait_idx), alloc);
            let bproofs = guard(extract_impl_proofs(bv, impl_idx), alloc);
            assert!(blaws.is_empty(), "non-`law` identifier must not extract as a trait law");
            assert!(bproofs.is_empty(), "non-`proof` identifier must not extract as an impl proof");
        }
        Ok(())
    }
}
