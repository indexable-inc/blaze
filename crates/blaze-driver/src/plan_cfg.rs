//! WHAT PLAN TIME KNOWS OF A UNIT'S CFG (D191, cfg-aware holders).
//!
//! A body's rows are planned before any stage runs (engine_check.rs `plan`; engine_bodies.rs
//! `plan_views`), one for each member unit whose module tree reaches its file (engine_body_plan.rs
//! `Reach`). The outline lists every entry whatever its cfg (it stays cfg-blind in what it lists);
//! what it keeps besides is each `#[cfg]` and `#[cfg_attr]` attribute's own bytes (blaze-surface
//! file_items.rs `AttrRow` 2, [`FileItemsView::cfgs`]). Here those are read against what plan
//! time knows of a unit's cfg set, in Kleene's three values (blaze-expand cfg.rs
//! `cfg_predicate_tri`, the one reading of a predicate):
//!
//! - `test` is the one atom known ([`test_atom`]): `Yes` for a test build (the crate list's row,
//!   blaze-world crate_list.rs `test`: blaze-unit-graph resolve.rs `unit_cfg` sets it); `No` for
//!   any other unit with no build script. A unit WITH a build script has `test` `Unknown`: a
//!   script's `cargo:rustc-cfg` lines are its run's answer (the Scripts stage), which no plan has
//!   before it runs, and a script may print `rustc-cfg=test`.
//! - every other atom (`feature = ".."`, `unix`, `target_os`, a script's cfg) is `Unknown`;
//! - a `#[cfg_attr(..)]` whose attributes name `cfg` is `Unknown` (it is not evaluated at plan
//!   time); one that names none cuts nothing; `cfg!` is an expression, never a holder's.
//!
//! An entry's CUT is the conjunction of its own cfg attributes', each enclosing entry's (an
//! inline `mod`, an `impl`, a trait), and its file's own `#![cfg]`s ([`Cut`]); a file's, for the
//! walk, is its `mod` entry's in the file that names it and its own `#![cfg]`s
//! (engine_body_plan.rs `reached_under`). A unit gets no row of a body whose cut is `No` under
//! its `test`: `No` is what every completion of the unknown atoms gives, so no unit that holds
//! the body loses its row (never a wrong `No`). An `Unknown` keeps the row (the unit's records
//! say, as before D191's cfg-aware holders) and is counted: "undecided at plan time: N"
//! (engine_body_plan.rs `Outside::profile`).
//!
//! WHAT A CUT IS A FUNCTION OF (rule 21): the outline record's bytes (its attributes' text) and
//! each unit's `test` and build script, both the crate list's, which the plan reads whole: an
//! edit of a `#[cfg]` re-plans its file, and its rows' names move with the units that reach it.

use blaze_expand::{Delim, Edition, TokenKind, Tri, cfg_predicate_tri, lex};
use blaze_ids::{ContentId, Hasher};
use blaze_own::Alloc;
use blaze_surface::{AttrKind, FileItemsView, Item};
use blaze_tool_rt::guarded::Scratch;
use blaze_world::crate_list::CrateList;

/// The domain of an entry's cumulative `#[cfg]` / `#[cfg_attr]` attribute chain hash
/// (file `#![cfg]`s -> enclosing ancestors' `#[cfg]`s -> entry's own `#[cfg]`s).
const CFG_CHAIN_DOMAIN: &str = "blaze-cli engine body cfg chain 1";

/// What plan time knows of the `test` atom of crate list row `at`'s cfg set (the module doc).
pub fn test_atom(list: &CrateList<'_>, at: usize) -> Tri {
    match (list.test(at), list.script(at).is_some()) {
        (true, _) => Tri::Yes,
        (false, false) => Tri::No,
        (false, true) => Tri::Unknown,
    }
}

/// An entry's cfg outcome under each value plan time can give a unit's `test` (the module doc).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Cut {
    no: Tri,
    yes: Tri,
    unknown: Tri,
}

impl Cut {
    /// No cfg: held under every `test`.
    pub const HOLDS: Cut = Cut { no: Tri::Yes, yes: Tri::Yes, unknown: Tri::Yes };

    /// Every value of `test` gives `outcome` (a predicate that does not read `test`, or one plan
    /// time cannot evaluate).
    const fn all(outcome: Tri) -> Cut {
        Cut { no: outcome, yes: outcome, unknown: outcome }
    }

    /// The outcome for a unit whose `test` is `test` ([`test_atom`]).
    pub fn under(self, test: Tri) -> Tri {
        match test {
            Tri::No => self.no,
            Tri::Yes => self.yes,
            Tri::Unknown => self.unknown,
        }
    }

    /// Whether a unit whose `test` is `test` holds no row of the entry: its cut is `No`.
    pub fn cuts(self, test: Tri) -> bool {
        self.under(test) == Tri::No
    }

    /// Whether `self` cuts under `test` specifically because of the `test` atom (i.e. it does not
    /// cut under both `Yes` and `No`, such as `#[cfg(test)]` in a non-test example target, rather
    /// than an unconditionally false `#[cfg(any())]`).
    pub fn cuts_by_test(self, test: Tri) -> bool {
        self.cuts(test) && (!self.cuts(Tri::Yes) || !self.cuts(Tri::No))
    }

    /// Both hold.
    fn and(self, other: Cut) -> Cut {
        Cut { no: self.no.and(other.no), yes: self.yes.and(other.yes), unknown: self.unknown.and(other.unknown) }
    }
}

/// The cut of one cfg attribute's text `written` (`#[cfg(..)]`, `#![cfg(..)]` or
/// `#[cfg_attr(..)]`), lexed in `edition`, in `g`. Text that does not read as one (a lex error,
/// no `cfg(..)` group, a malformed predicate) is `Unknown` under every `test`: plan time does not
/// know it, and the unit's names step reports it where it is the crate's to report.
fn attr_cut(kind: AttrKind, written: &str, edition: Edition, g: Alloc<'_>) -> Cut {
    let Ok(tokens) = lex(written, edition, g) else { return Cut::all(Tri::Unknown) };
    let list = tokens.tokens();
    let ident = |at: usize, word: &str| matches!(list.get(at).map(|token| token.kind), Some(TokenKind::Ident { .. })) && tokens.text_at(at) == word;
    if kind == AttrKind::CfgAttr {
        // Not evaluated at plan time: a `cfg` among its attributes may cut the entry.
        return match (0..list.len()).any(|at| ident(at, "cfg")) {
            true => Cut::all(Tri::Unknown),
            false => Cut::HOLDS,
        };
    }
    let Some(open) = (0..list.len()).find(|at| ident(*at, "cfg") && matches!(list.get(at + 1).map(|token| token.kind), Some(TokenKind::Open(Delim::Paren)))).map(|at| at + 1) else {
        return Cut::all(Tri::Unknown);
    };
    let Some(close) = tokens.close_of(open) else { return Cut::all(Tri::Unknown) };
    let under = |test: Tri| {
        let outcome = cfg_predicate_tri(&tokens, open + 1..close, g, &mut |name, value| match (name, value) {
            ("test", None) => test,
            (_, Some(_)) | (_, None) => Tri::Unknown,
        });
        outcome.unwrap_or(Tri::Unknown)
    };
    Cut { no: under(Tri::No), yes: under(Tri::Yes), unknown: under(Tri::Unknown) }
}

/// The cut of the cfg attributes of `item` (the file's own, for `None`) in `view`.
fn own_cut(view: &FileItemsView<'_>, item: Option<&Item>, edition: Edition, g: Alloc<'_>) -> Cut {
    view.cfgs(item).fold(Cut::HOLDS, |cut, (kind, written)| cut.and(attr_cut(kind, written, edition, g)))
}

/// Hashes the non-trivia Rust tokens of a `#[cfg(..)]` / `#[cfg_attr(..)]` attribute so
/// whitespace reformatting or comments inside a cfg attribute do not invalidate descendant keys.
pub fn hash_cfg_tokens(h: &mut Hasher, written: &str) {
    let mut end = 0usize;
    let mut count = 0u32;
    for token in blaze_lex::tokenize(written, blaze_lex::FrontmatterAllowed::No, blaze_lex::Cpu::BASELINE) {
        let start = end;
        end += bstd::int::Cast::<u32, usize>::widen(token.len);
        if matches!(
            token.kind,
            blaze_lex::TokenKind::Whitespace | blaze_lex::TokenKind::LineComment { .. } | blaze_lex::TokenKind::BlockComment { .. }
        ) {
            continue;
        }
        if let Some(word) = written.get(start..end) {
            h.part(word.as_bytes());
            count = count.saturating_add(1);
        }
    }
    h.update(&count.to_le_bytes());
}

/// Folds the `#[cfg]` / `#[cfg_attr]` attributes of `item` (or the file's `#![cfg]`s when `None`)
/// onto `above`. Returns `None` when neither `above` nor `item` has any cfg attribute.
fn fold_cfgs(above: Option<ContentId>, view: &FileItemsView<'_>, item: Option<&Item>) -> Option<ContentId> {
    let mut iter = view.cfgs(item);
    let first = iter.next();
    match (above, first) {
        (None, None) => None,
        (Some(prev), None) => Some(prev),
        (prev, Some((kind, written))) => {
            let mut h = Hasher::new(CFG_CHAIN_DOMAIN);
            match prev {
                Some(id) => h.update(&[1]).update(&id.0),
                None => h.update(&[0]),
            };
            let tag = |kind: AttrKind| u8::from(kind == AttrKind::CfgAttr);
            h.update(&[tag(kind)]);
            hash_cfg_tokens(&mut h, written);
            for (kind, written) in iter {
                h.update(&[tag(kind)]);
                hash_cfg_tokens(&mut h, written);
            }
            Some(h.finish())
        }
    }
}

/// One outline's cuts: its file's own, each entry's whose chain cuts anything, and each entry's
/// cumulative cfg-attribute chain digest (file + enclosing ancestors + entry), by the entry's
/// first byte (what a part's `place` is: blaze-cli work.rs), sorted.
pub struct FileCuts<'g> {
    pub own: Cut,
    at: Scratch<'g, (u32, Cut)>,
    cfgs: Scratch<'g, (u32, ContentId)>,
}

impl FileCuts<'_> {
    /// The cut of the part at `place`: the deepest entry starting there (its chain holds every
    /// enclosing entry's); [`Cut::HOLDS`] where no entry that cuts anything starts there (a
    /// data file's include, a part of an entry with no cfg).
    pub fn of(&self, place: u32) -> Cut {
        let past = self.at.partition_point(|one| one.0 <= place);
        match past.checked_sub(1).and_then(|at| self.at.get(at)) {
            Some((start, cut)) if *start == place => *cut,
            Some(_) | None => Cut::HOLDS,
        }
    }

    /// The cumulative cfg-attribute digest of the deepest entry starting at `place`, or `None`
    /// when neither the file, any enclosing ancestor, nor the entry carries a `#[cfg]` / `#[cfg_attr]`.
    pub fn cfg_of(&self, place: u32) -> Option<ContentId> {
        let past = self.cfgs.partition_point(|one| one.0 <= place);
        match past.checked_sub(1).and_then(|at| self.cfgs.get(at)) {
            Some((start, digest)) if *start == place => Some(*digest),
            Some(_) | None => None,
        }
    }
}

/// The cuts of a decoded `FileItemsView`, lexed in `edition`, in `g`: the one home shared by
/// outline planning and `run_ids` (verifying a missing `BodyCheck` row was plan-time
/// cfg-cut by every reaching unit; rule 30).
pub fn cuts_of_view<'g>(view: &FileItemsView<'_>, edition: Edition, g: Alloc<'g>) -> FileCuts<'g> {
    let own = own_cut(view, None, edition, g);
    let own_cfg = fold_cfgs(None, view, None);
    // Each entry's chain, in the file's order: a parent comes before its entries.
    with alloc = g {
        let mut chain: Scratch<'_, (Cut, Option<ContentId>)> = Scratch::with_capacity(view.len());
        let mut at = Scratch::new();
        let mut cfgs = Scratch::new();
        for entry in view.items() {
            let (above, above_cfg) = entry.parent.and_then(|parent| chain.get(parent.at()).copied()).unwrap_or((own, own_cfg));
            let cut = above.and(own_cut(view, Some(&entry.item), edition, g));
            let cfg = fold_cfgs(above_cfg, view, Some(&entry.item));
            chain.push((cut, cfg));
            if cut != Cut::HOLDS {
                at.push((entry.range.start, cut));
            }
            if let Some(digest) = cfg {
                cfgs.push((entry.range.start, digest));
            }
        }
        // FileItemsView::read checks parent containment and sibling order.
        // Filtering preserves increasing starts, with the deepest equal start last.
        FileCuts { own, at, cfgs }
    }
}

pub mod package_selectors {
    //! Package selection for scoped workspace resolution.

    /// Whether all `-p` selectors are plain package names or simple `*`/`?` globs (no Cargo PkgID
    /// `@`/`/`/`:` specifiers or `[...]` character classes). Complex selectors safely fall back to
    /// unscoped workspace resolution.
    pub fn all_selectors_simple(selectors: &[&str]) -> bool {
        selectors.iter().all(|s| !s.is_empty() && !s.bytes().any(|b| matches!(b, b'@' | b':' | b'/' | b'[')))
    }

    /// Matches a `-p` package selector (exact name or simple `*`/`?` glob) against a package name.
    pub fn package_selector_matches(spec: &str, name: &str) -> bool {
        if !spec.bytes().any(|b| matches!(b, b'*' | b'?')) {
            return spec == name;
        }
        glob_match(spec, name)
    }

    fn glob_match(mut pattern: &str, text: &str) -> bool {
        let mut text = text.chars();
        let mut star = None;
        while let Some(ch) = text.next() {
            while let Some(rest) = pattern.strip_prefix('*') {
                star = Some((rest, text.as_str()));
                pattern = rest;
            }
            if let Some(rest) = pattern.strip_prefix('?').or_else(|| pattern.strip_prefix(ch)) {
                pattern = rest;
            } else if let Some((rest, retry)) = star {
                // Let the last star consume one more character and save its next retry.
                text = retry.chars();
                let mut next = text.clone();
                star = next.next().map(|_| (rest, next.as_str()));
                pattern = rest;
            } else {
                return false;
            }
        }
        pattern.chars().all(|ch| ch == '*')
    }

    #[cfg(test)]
    mod tests {
        use super::{all_selectors_simple, package_selector_matches};

        #[test]
        fn complex_selectors_require_workspace_resolution() {
            assert!(all_selectors_simple(&["app", "lib-*", "tool-?"]));
            for spec in ["", "app@1", "app:1", "dir/app", "app[12]"] {
                assert!(!all_selectors_simple(&["app", spec]));
            }
        }

        #[test]
        fn package_globs_match_the_entire_name() {
            assert!(package_selector_matches("app", "app"));
            assert!(!package_selector_matches("app", "app-core"));
            assert!(package_selector_matches("app*", "app"));
            assert!(package_selector_matches("*-lib-?", "my-lib-lib-a"));
            assert!(!package_selector_matches("*-lib-?", "my-lib-ab"));
        }

        #[test]
        fn package_globs_advance_by_unicode_character() {
            assert!(package_selector_matches("?", "é"));
            assert!(!package_selector_matches("??", "é"));
            assert!(package_selector_matches("*é-?", "雪é-é-λ"));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{AttrKind, Edition, Hasher, Tri, attr_cut, hash_cfg_tokens};

    #[test]
    fn test_atom_does_not_decide_an_unknown_feature() {
        let alloc = blaze_own::testing::heap().alloc();
        let cut = attr_cut(AttrKind::Cfg, r#"#[cfg(all(test, feature = "extra"))]"#, Edition::E2024, alloc);
        assert!(cut.cuts_by_test(Tri::No));
        assert_eq!(cut.under(Tri::Yes), Tri::Unknown);
        assert_eq!(cut.under(Tri::Unknown), Tri::Unknown);
    }

    #[test]
    fn hash_cfg_tokens_ignores_comments_and_whitespace() {
        let a = {
            let mut h = Hasher::new("cfg-test");
            hash_cfg_tokens(&mut h, "all(unix, feature = \"foo\")");
            h.finish()
        };
        let b = {
            let mut h = Hasher::new("cfg-test");
            hash_cfg_tokens(&mut h, "all( /* comment */ unix ,\n  // line\n  feature = \"foo\" )");
            h.finish()
        };
        let c = {
            let mut h = Hasher::new("cfg-test");
            hash_cfg_tokens(&mut h, "all(unix, feature = \"bar\")");
            h.finish()
        };
        assert_eq!(a, b, "comments and whitespace inside cfg must not change digest");
        assert_ne!(a, c, "distinct cfg token must change digest");
    }
}
