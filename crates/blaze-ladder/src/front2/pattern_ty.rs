//! Pattern types: core's built-in `pattern_type!(T is PAT)` (core's `Nanoseconds`,
//! `NonZero*Inner`, `NonNull`), which blaze-expand writes as `builtin # pattern_type(T is PAT)`
//! and the lowering keeps as ONE form, [`lf::TypeRef::Pat`], in every type position.
//!
//! A body is lowered expanding, so its pattern types arrive as that form. A signature is lowered
//! unexpanded: a type macro in it ([`lf::TypeRef::Macro`]) is expanded here, its own text
//! lowered through `blaze_zir::body::lower_type_text_expanding` with the names of the module it is
//! written in, and the result read as any type (a pattern type's base and pattern included).
//! An expansion that leaves a macro call is refused, so a head's type macro is expanded once
//! (bounded; no recursion past one level).
//!
//! The pattern is read by the checker lane's `parse_pattern_type` and `pattern_type` from its
//! written text: integer and `char` ranges with literal or path ends, ors of them, and `!null`.
//! A constant path end (`HALF_USIZE`, `u32::MAX`) is [`Why::ConstPath`] naming it until the
//! constant evaluator has a world over front2's records.

use std::format;
use std::string::String;
use std::vec::Vec;

use blaze_own::Alloc;

use blaze_zir::body::form as lf;
use blaze_typeck::zir::{PatEnd, PatternTypeText, Refused, parse_pattern_type, pattern_type};
use blaze_zir::body::ZirBodyView;
use blaze_surface::Range;
use blaze_typeck::{PTy, PortableTys};

use super::source::NamesSource;
use super::types::{Builder, Env, Heads, Why};

fn refused(what: String, r: Range) -> Why {
    Why::PatternType(what.into_boxed_str(), r)
}

fn normalize_char_ranges(
    text: &mut PatternTypeText<'_>,
    r: Range,
    mut eval: impl FnMut(&str) -> Result<u128, Why>,
) -> Result<(), Why> {
    for range in text.ranges.iter_mut().flatten().filter(|range| !range.inclusive) {
        if let Some(PatEnd::Path(path)) = range.end {
            let scalar = u32::try_from(eval(path)?)
                .map_err(|_| refused(format!("character bound `{path}` exceeds 32 bits"), r))?;
            range.end = Some(PatEnd::Char(scalar));
        }
        // The checker's integer predecessor of U+E000 is a surrogate.
        if range.end == Some(PatEnd::Char(0xe000)) {
            range.end = Some(PatEnd::Char(0xd7ff));
            range.inclusive = true;
        }
    }
    Ok(())
}

impl<'n, H: Heads, S: NamesSource<'n>> Builder<'_, H, S> {
    /// The type the unexpanded type macro `t` of a signature's `v` stands for, written in
    /// `env.module`: its text expanded and lowered, then read as a type (and its region slots
    /// laid onto `sink`, if given).
    pub(super) fn macro_ty(
        &self,
        tys: &mut PortableTys<'_>,
        env: &Env<'_>,
        v: &ZirBodyView<'_>,
        t: lf::TypeId,
        r: Range,
        sink: Option<&mut super::types::RegionSink<'_>>,
    ) -> Result<PTy, Why> {
        let text = v.text_at(v.type_range(t)?)?;
        // Select the token-mark column that covers `text` (`self.marks` or `self.expanded_marks`).
        let text_marks = self.marks_for_slice(text);
        let x = super::type_expand::expand_type_text(self.resolver.names, env.module, self.macro_owner, text, text_marks, r, tys.alloc())?;
        // A fn's return type with a macro in it is expanded whole by `heads.rs` `fn_head`
        // before its opaques are numbered, so no return opaque arrives here. An `impl Trait`
        // a type macro writes anywhere else (a parameter's type, a field, an alias) is refused
        // by name; it is never looked up in `env.anon`, whose ids are the item view's, not
        // this expansion's (a type id carries no view: a lookup could match another type).
        let mut impls: Vec<lf::TypeId, Alloc<'_>> = Vec::new_in(tys.alloc());
        x.impls(text, r, &mut impls)?;
        if !impls.is_empty() {
            return Err(Why::Unsupported("an `impl Trait` a type macro writes outside a fn's return type", r));
        }
        // The expansion is a text of its own, read at `env.module`. Its words' marks (the
        // item's words its input passed on, and the ones the macros wrote) are in its own
        // view, which `resolve_at` reads first (`ZirBodyView::mark_of_path`; type_expand.rs
        // `expand_type_text`).
        // `marks` stays strictly for the view's non-expansion buffer (`text`, covered by
        // `text_marks` when `text` came from an enclosing macro expansion), while `expanded_marks`
        // carries `$crate`/def-site hygiene over `x.view().expanded` for constant expressions
        // written inside the expanded type. Enclosing head ownership is carried through
        // `ExpandedOwner` so item-declaring const blocks in the expansion map back to the
        // `blaze-scope` expansion block modules created under the direct head call.
        let exp_marks = x.expansion_marks();
        let head = self.owner.and_then(|(item, owner_text)| {
            blaze_scope::expansion_origins::offset_in(owner_text, text).map(|base_offset| {
                super::types::ExpandedHead { item, owner_text, base_offset }
            })
        });
        let expanded = Some(super::types::ExpandedOwner { head, view: x.view() });
        let own = Builder {
            resolver: crate::resolve::Paths { names: self.resolver.names },
            heads: self.heads,
            marks: text_marks,
            owner: self.owner,
            macro_owner: self.macro_owner,
            owner_key: self.owner_key,
            expanded,
            expanded_marks: exp_marks,
        };
        let own_env = Env { anon: &[], ..*env };
        match sink {
            Some(s) => {
                let mark = s.mark_expansion();
                let res = own.ty_regions(tys, &own_env, &x.view(), x.root, s);
                s.remap_expansion_ranges(mark, r);
                res
            }
            None => own.ty(tys, &own_env, &x.view(), x.root),
        }
    }

    /// The pattern type over `base` (already built) with the pattern `pat` of `v`.
    pub(super) fn pat_ty(&self, tys: &mut PortableTys<'_>, env: &Env<'_>, v: &ZirBodyView<'_>, base: PTy, pat: lf::TyPat, r: Range) -> Result<PTy, Why> {
        let written = match pat {
            lf::TyPat::NotNull => String::from("_ is !null"),
            lf::TyPat::Of(p) => format!("_ is {}", v.text_at(v.pat_range(p)?)?),
            lf::TyPat::In(c) => format!("_ is in {}", v.text_at(v.const_range(c)?)?),
        };
        let mut text = parse_pattern_type(&written, r).map_err(|e| refused(format!("{e:?}"), r))?;
        let bits = super::types::target_layout(self.resolver.names, env.module)
            .map_err(|why| refused(String::from(why), r))?
            .ptr_bits();
        // A path end (`HALF_USIZE` in core's `UsizeNoHighBit(usize is 0..=HALF_USIZE)`) is a
        // constant item's value, read as an array length's is: `Why::NeedConst` names it until
        // the evaluator has filled it (the caller's `eval_len` loop), then its value.
        // An end that is another constant expression (`u32::MAX`, `A - 1`) is an anonymous
        // constant of the BASE type (`Builder::end_value`), needed and evaluated the same way.
        let base_node = tys.view().get(base).copied();
        if let Some(blaze_typeck::PNode::Char) = base_node {
            normalize_char_ranges(&mut text, r, |p| self.end_value(env, p, r, base_node))?;
        }
        let mut need: Option<Why> = None;
        let mut eval = |p: &str| -> Result<u128, Refused> {
            match self.end_value(env, p, r, base_node) {
                Ok(value) => Ok(value),
                Err(why) => {
                    need = Some(why);
                    Err(Refused::Form { what: "a constant path end", range: r })
                }
            }
        };
        let made = pattern_type(tys, base, &text, bits, r, &mut eval);
        match (made, need) {
            (Ok(t), _) => Ok(t),
            (Err(_), Some(why)) => Err(why),
            (Err(e), None) => Err(refused(format!("{e:?}"), r)),
        }
    }
}

#[test]
fn exclusive_char_end_skips_surrogates() {
    let r = Range::new(0, 1);
    let mut text = crate::must_ok(parse_pattern_type(r"char is 'a'..'\u{e000}'", r), "char range");
    crate::must_ok(normalize_char_ranges(&mut text, r, |p| Err(refused(p.into(), r))), "literal bounds");
    let mut tys = PortableTys::new_in(crate::front2::tables::head_tests::a());
    let base = crate::must_ok(tys.intern(blaze_typeck::PNode::Char), "char");
    let actual = crate::must_ok(pattern_type(&mut tys, base, &text, 64, r, &mut |_| {
        Err(Refused::Form { what: "unexpected path", range: r })
    }), "char pattern");
    let expected = crate::must_ok(tys.pattern(base, base, 32, &[(0x61, 0xd7ff)]), "inclusive range");
    assert_eq!(actual, expected);
}
