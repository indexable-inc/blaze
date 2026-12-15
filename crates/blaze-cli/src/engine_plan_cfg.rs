//! WHAT PLAN TIME KNOWS OF A UNIT'S CFG (D191 + full plan-time cfg pruning).
//!
//! A file's module walk (`engine_check.rs::plan`), heads reach (`engine_heads.rs`), and body rows
//! (`engine_body_plan.rs::Reach`, `engine_bodies.rs::plan_views`) all share this single evaluator
//! (rule 30). Outlines stay cfg-blind in what they list; what each outline keeps besides is every
//! `#[cfg]` and `#[cfg_attr]` attribute's own bytes (`FileItemsView::cfgs`). Here those are read
//! against what plan time knows of each unit's cfg set from [`CrateList::cfg`], in Kleene's
//! three-valued logic (`blaze_expand::cfg_predicate_tri`):
//!
//! - Every `(name, Option<value>)` present in a unit's `CrateList::cfg` evaluates to `Tri::Yes`
//!   (build scripts can only add `cargo:rustc-cfg` atoms, never remove pre-script cfgs).
//! - Any atom absent from a unit's `CrateList::cfg` evaluates to `Tri::No` when the unit has NO
//!   build script (`list.script(at).is_none()`), and conservatively to `Tri::Unknown` when the
//!   unit HAS a build script (`list.script(at).is_some()`).
//! - For `#[cfg_attr(pred, attrs...)]`: if `attrs...` do not name `cfg`, it cuts nothing
//!   (`Tri::Yes`); otherwise `pred` is evaluated first — if `pred == Tri::No` it cuts nothing
//!   (`Tri::Yes`), else conservatively `Tri::Unknown`.
//!
//! An entry's CUT is the conjunction of its own cfg attributes', each enclosing entry's (an
//! inline `mod`, an `impl`, a trait), and its file's own `#![cfg]`s ([`Cut`]). A unit gets no row
//! of a body whose cut is `No` under its [`PlanCfgId`]; a `mod` child file whose cut is `No` under
//! EVERY active unit is skipped at outline walk time (`engine_check.rs::plan`).
//!
//! WHAT A CUT IS A FUNCTION OF (rule 21): the outline record's bytes (its attributes' text) and
//! each unit's `cfg` + build-script presence, both in `CrateList` (version 11).

use blaze_drive::{Kind, Locate, Name};
use blaze_expand::{Delim, Edition, TokenKind, Tri, cfg_predicate_tri, lex};
use blaze_ids::{ContentId, Hasher};
use blaze_own::{Alloc, Vec};
use std::alloc::Global;

use crate::guarded::Scratch;
use blaze_surface::{AttrKind, FileItemsView, Item};
use blaze_world::crate_list::CrateList;

use crate::engine_tasks::Outlined;

/// The domain of an entry's cumulative `#[cfg]` / `#[cfg_attr]` attribute chain hash
/// (file `#![cfg]`s -> enclosing ancestors' `#[cfg]`s -> entry's own `#[cfg]`s).
const CFG_CHAIN_DOMAIN: &str = "blaze-cli engine body cfg chain 1";

/// What plan time knows of the `test` atom of crate list row `at`'s cfg set.
pub(crate) fn test_atom(list: &CrateList<'_>, at: usize) -> Tri {
    match (list.test(at), list.script(at).is_some()) {
        (true, _) => Tri::Yes,
        (false, false) => Tri::No,
        (false, true) => Tri::Unknown,
    }
}

/// Index into a [`PlanCfgSet`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) struct PlanCfgId(pub(crate) u16);

impl PlanCfgId {
    /// Synthetic indices inside [`PlanCfgSet::test_only`] for unit tests without a `CrateList`.
    pub(crate) const TEST_NO: PlanCfgId = PlanCfgId(0);
    pub(crate) const TEST_YES: PlanCfgId = PlanCfgId(1);
    pub(crate) const TEST_UNKNOWN: PlanCfgId = PlanCfgId(2);

    pub(crate) fn of_test_tri(test: Tri) -> PlanCfgId {
        match test {
            Tri::No => PlanCfgId::TEST_NO,
            Tri::Yes => PlanCfgId::TEST_YES,
            Tri::Unknown => PlanCfgId::TEST_UNKNOWN,
        }
    }
}

/// One deduplicated unit plan-time cfg profile.
#[derive(Clone, PartialEq, Eq, Debug)]
struct PlanCfgProfile {
    has_script: bool,
    /// `true` only for [`PlanCfgSet::test_only`] (evaluates `test` alone, all other atoms `Unknown`).
    test_only: bool,
    test_atom: Tri,
    /// Packed UTF-8 bytes of all atom names and values in `atoms`.
    text: Vec<u8, Global>,
    /// Sorted, deduplicated `(name_off, name_len, has_val, val_off, val_len)` spans into `text`.
    atoms: Vec<(u32, u32, bool, u32, u32), Global>,
}

impl PlanCfgProfile {
    fn from_list(list: &CrateList<'_>, at: usize) -> Self {
        let has_script = list.script(at).is_some();
        let test = test_atom(list, at);
        let mut text = Vec::new_in(Global);
        let mut atoms = Vec::new_in(Global);
        for (name, val) in list.cfg(at) {
            let n_off = u32::try_from(text.len()).unwrap_or(u32::MAX);
            let n_len = u32::try_from(name.len()).unwrap_or(u32::MAX);
            text.extend_from_slice(name.as_bytes());
            let (has_val, v_off, v_len) = match val {
                Some(v) => {
                    let off = u32::try_from(text.len()).unwrap_or(u32::MAX);
                    let len = u32::try_from(v.len()).unwrap_or(u32::MAX);
                    text.extend_from_slice(v.as_bytes());
                    (true, off, len)
                }
                None => (false, 0, 0),
            };
            atoms.push((n_off, n_len, has_val, v_off, v_len));
        }
        Self { has_script, test_only: false, test_atom: test, text, atoms }
    }

    fn test_only(test_atom: Tri) -> Self {
        Self {
            has_script: test_atom == Tri::Unknown,
            test_only: true,
            test_atom,
            text: Vec::new_in(Global),
            atoms: Vec::new_in(Global),
        }
    }

    fn atom_at(&self, idx: usize) -> (&str, Option<&str>) {
        let (n_off, n_len, has_val, v_off, v_len) = self.atoms[idx];
        let n_s = n_off as usize;
        let n_e = n_s + n_len as usize;
        let name = core::str::from_utf8(self.text.get(n_s..n_e).unwrap_or(&[])).unwrap_or("");
        let val = if has_val {
            let v_s = v_off as usize;
            let v_e = v_s + v_len as usize;
            Some(core::str::from_utf8(self.text.get(v_s..v_e).unwrap_or(&[])).unwrap_or(""))
        } else {
            None
        };
        (name, val)
    }

    fn eval_atom(&self, name: &str, value: Option<&str>) -> Tri {
        if self.test_only {
            return match (name, value) {
                ("test", None) => self.test_atom,
                _ => Tri::Unknown,
            };
        }
        if self.has_atom(name, value) {
            Tri::Yes
        } else if self.has_script {
            Tri::Unknown
        } else {
            Tri::No
        }
    }

    fn has_atom(&self, name: &str, value: Option<&str>) -> bool {
        let (mut lo, mut hi) = (0usize, self.atoms.len());
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            match self.atom_at(mid).cmp(&(name, value)) {
                core::cmp::Ordering::Less => lo = mid + 1,
                core::cmp::Ordering::Greater => hi = mid,
                core::cmp::Ordering::Equal => return true,
            }
        }
        false
    }

    fn eval_atom_with_test(&self, name: &str, value: Option<&str>, test_override: Tri) -> Tri {
        if name == "test" && value.is_none() {
            return test_override;
        }
        self.eval_atom(name, value)
    }
}

/// Owned, deduplicated set of unit plan-time cfg profiles shared across a walk / plan / cache.
#[derive(Clone, Debug)]
pub(crate) struct PlanCfgSet {
    profiles: Vec<PlanCfgProfile, Global>,
}

impl PlanCfgSet {
    pub(crate) fn new() -> Self {
        Self { profiles: Vec::new_in(Global) }
    }

    /// 3-profile `test`-only set (`TEST_NO`, `TEST_YES`, `TEST_UNKNOWN`) for unit tests that
    /// construct synthetic units without a `CrateList`.
    pub(crate) fn test_only() -> Self {
        let mut profiles = Vec::with_capacity_in(3, Global);
        profiles.push(PlanCfgProfile::test_only(Tri::No));
        profiles.push(PlanCfgProfile::test_only(Tri::Yes));
        profiles.push(PlanCfgProfile::test_only(Tri::Unknown));
        Self { profiles }
    }

    pub(crate) fn intern_unit(&mut self, list: &CrateList<'_>, at: usize) -> PlanCfgId {
        let prof = PlanCfgProfile::from_list(list, at);
        if let Some(idx) = self.profiles.iter().position(|p| p == &prof) {
            return PlanCfgId(u16::try_from(idx).unwrap_or(u16::MAX));
        }
        let idx = self.profiles.len();
        self.profiles.push(prof);
        PlanCfgId(u16::try_from(idx).unwrap_or(u16::MAX))
    }

    pub(crate) fn len(&self) -> usize {
        self.profiles.len()
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.profiles.is_empty()
    }

    pub(crate) fn test_atom_of(&self, id: PlanCfgId) -> Tri {
        self.profiles.get(usize::from(id.0)).map_or(Tri::Unknown, |p| p.test_atom)
    }
}

/// Packed 1-byte cell inside [`FileCuts::cells`]:
/// - bits 0..2: `0 = Yes`, `1 = No`, `2 = Unknown`
/// - bit 2 (`4`): `cuts_by_test` (set only when `tri == No` and flipping `test` changes the cut to `!= No`).
const CELL_YES: u8 = 0;
const CELL_NO: u8 = 1;
const CELL_UNKNOWN: u8 = 2;
const CELL_BY_TEST: u8 = 4;

#[inline]
fn cell_tri(cell: u8) -> Tri {
    match cell & 3 {
        CELL_YES => Tri::Yes,
        CELL_NO => Tri::No,
        _ => Tri::Unknown,
    }
}

#[inline]
fn cell_from(tri: Tri, by_test: bool) -> u8 {
    match tri {
        Tri::Yes => CELL_YES,
        Tri::No => CELL_NO | if by_test { CELL_BY_TEST } else { 0 },
        Tri::Unknown => CELL_UNKNOWN,
    }
}

#[inline]
fn cell_and(a: u8, b: u8) -> u8 {
    let ta = cell_tri(a);
    let tb = cell_tri(b);
    let out = ta.and(tb);
    if out != Tri::No {
        return cell_from(out, false);
    }
    let a_flips = ta != Tri::No || (a & CELL_BY_TEST != 0);
    let b_flips = tb != Tri::No || (b & CELL_BY_TEST != 0);
    cell_from(Tri::No, a_flips && b_flips)
}

/// Compact `Copy` handle identifying one cut row inside a [`FileCuts`] table (`Cut::HOLDS` when
/// no `#[cfg]` / `#[cfg_attr]` cuts or leaves the entry undecided under any profile).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Cut(u32);

impl Cut {
    /// Held (`Tri::Yes`) under every profile in the `PlanCfgSet`.
    pub(crate) const HOLDS: Cut = Cut(u32::MAX);
}

/// Evaluates one `#[cfg(..)]` / `#![cfg(..)]` / `#[cfg_attr(..)]` attribute against every profile
/// in `cfg_set`, writing packed cells into `out` (length `cfg_set.len()`). Returns `true` if every
/// cell is `CELL_YES` (so callers can skip storing a row for inert attributes).
fn eval_attr_row(
    kind: AttrKind,
    written: &str,
    edition: Edition,
    cfg_set: &PlanCfgSet,
    out: &mut [u8],
    g: Alloc<'_>,
) -> bool {
    if out.is_empty() {
        return true;
    }
    let Ok(tokens) = lex(written, edition, g) else {
        out.fill(CELL_UNKNOWN);
        return false;
    };
    let list = tokens.tokens();
    let ident = |at: usize, word: &str| {
        matches!(list.get(at).map(|token| token.kind), Some(TokenKind::Ident { .. }))
            && tokens.text_at(at) == word
    };
    if kind == AttrKind::CfgAttr {
        let Some(open) = (0..list.len())
            .find(|&at| {
                ident(at, "cfg_attr")
                    && matches!(list.get(at + 1).map(|token| token.kind), Some(TokenKind::Open(Delim::Paren)))
            })
            .map(|at| at + 1)
        else {
            out.fill(CELL_UNKNOWN);
            return false;
        };
        let Some(close) = tokens.close_of(open) else {
            out.fill(CELL_UNKNOWN);
            return false;
        };
        // Find top-level comma separating `pred` from `attrs...`.
        let mut depth = 0usize;
        let mut comma = None;
        for at in (open + 1)..close {
            match list[at].kind {
                TokenKind::Open(_) => depth += 1,
                TokenKind::Close(_) => depth = depth.saturating_sub(1),
                TokenKind::Punct { char: ',', .. } if depth == 0 => {
                    comma = Some(at);
                    break;
                }
                _ => {}
            }
        }
        let Some(comma) = comma else {
            out.fill(CELL_UNKNOWN);
            return false;
        };
        // If no attribute after the predicate mentions `cfg`, `cfg_attr` can never cut the entry.
        if !((comma + 1)..close).any(|at| ident(at, "cfg")) {
            out.fill(CELL_YES);
            return true;
        }
        let mut all_yes = true;
        for (slot, prof) in out.iter_mut().zip(cfg_set.profiles.iter()) {
            let pred = cfg_predicate_tri(&tokens, (open + 1)..comma, g, &mut |name, value| {
                prof.eval_atom(name, value)
            })
            .unwrap_or(Tri::Unknown);
            *slot = if pred == Tri::No {
                CELL_YES
            } else {
                all_yes = false;
                CELL_UNKNOWN
            };
        }
        return all_yes;
    }
    let Some(open) = (0..list.len())
        .find(|&at| {
            ident(at, "cfg")
                && matches!(list.get(at + 1).map(|token| token.kind), Some(TokenKind::Open(Delim::Paren)))
        })
        .map(|at| at + 1)
    else {
        out.fill(CELL_UNKNOWN);
        return false;
    };
    let Some(close) = tokens.close_of(open) else {
        out.fill(CELL_UNKNOWN);
        return false;
    };
    let mut all_yes = true;
    for (slot, prof) in out.iter_mut().zip(cfg_set.profiles.iter()) {
        let outcome = cfg_predicate_tri(&tokens, (open + 1)..close, g, &mut |name, value| {
            prof.eval_atom(name, value)
        })
        .unwrap_or(Tri::Unknown);
        let by_test = if outcome == Tri::No && prof.test_atom != Tri::Unknown {
            let flipped = match prof.test_atom {
                Tri::No => Tri::Yes,
                Tri::Yes => Tri::No,
                Tri::Unknown => Tri::Unknown,
            };
            let alt = cfg_predicate_tri(&tokens, (open + 1)..close, g, &mut |name, value| {
                prof.eval_atom_with_test(name, value, flipped)
            })
            .unwrap_or(Tri::Unknown);
            alt != Tri::No
        } else {
            false
        };
        *slot = cell_from(outcome, by_test);
        if outcome != Tri::Yes {
            all_yes = false;
        }
    }
    all_yes
}

/// Evaluates all cfg attributes of `item` (or the file's `#![cfg]`s when `None`), conjoining into
/// `acc` (pre-initialized to the parent's row or `CELL_YES`). Returns `true` if every cell in
/// `acc` is still `CELL_YES`.
fn fold_own_cut_row(
    view: &FileItemsView<'_>,
    item: Option<&Item>,
    edition: Edition,
    cfg_set: &PlanCfgSet,
    acc: &mut [u8],
    tmp: &mut [u8],
    g: Alloc<'_>,
) -> bool {
    for (kind, written) in view.cfgs(item) {
        if !eval_attr_row(kind, written, edition, cfg_set, tmp, g) {
            for (dst, &src) in acc.iter_mut().zip(tmp.iter()) {
                *dst = cell_and(*dst, src);
            }
        }
    }
    acc.iter().all(|&c| c == CELL_YES)
}

/// Hashes the non-trivia Rust tokens of a `#[cfg(..)]` / `#[cfg_attr(..)]` attribute so
/// whitespace reformatting or comments inside a cfg attribute do not invalidate descendant keys.
pub(crate) fn hash_cfg_tokens(h: &mut Hasher, written: &str) {
    let mut end = 0usize;
    let mut count = 0u32;
    for token in blaze_lex::tokenize(written, blaze_lex::FrontmatterAllowed::No, blaze_lex::Cpu::BASELINE) {
        let start = end;
        end += usize::try_from(token.len).unwrap_or(0);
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

/// One outline's cuts against a [`PlanCfgSet`]: its file's own, each entry's whose chain cuts or
/// leaves undecided anything, and each entry's cumulative cfg-attribute chain digest (file +
/// enclosing ancestors + entry), by the entry's first byte, sorted.
pub(crate) struct FileCuts<'g> {
    stride: usize,
    pub(crate) own: Cut,
    cells: Scratch<'g, u8>,
    at: Scratch<'g, (u32, Cut)>,
    cfgs: Scratch<'g, (u32, ContentId)>,
}

impl FileCuts<'_> {
    #[inline]
    fn cell_of(&self, cut: Cut, profile: PlanCfgId) -> u8 {
        if cut == Cut::HOLDS || self.stride == 0 {
            return CELL_YES;
        }
        let col = usize::from(profile.0);
        if col >= self.stride {
            return CELL_UNKNOWN;
        }
        let idx = (cut.0 as usize).saturating_mul(self.stride).saturating_add(col);
        self.cells.get(idx).copied().unwrap_or(CELL_UNKNOWN)
    }

    #[inline]
    fn row_of(&self, cut: Cut) -> &[u8] {
        if cut == Cut::HOLDS || self.stride == 0 {
            return &[];
        }
        let from = (cut.0 as usize).saturating_mul(self.stride);
        let to = from.saturating_add(self.stride);
        self.cells.get(from..to).unwrap_or(&[])
    }

    /// The cut of the part at `place`: the deepest entry starting there (its chain holds every
    /// enclosing entry's); [`Cut::HOLDS`] where no entry that cuts anything starts there.
    pub(crate) fn of(&self, place: u32) -> Cut {
        let past = self.at.partition_point(|one| one.0 <= place);
        match past.checked_sub(1).and_then(|at| self.at.get(at)) {
            Some((start, cut)) if *start == place => *cut,
            _ => Cut::HOLDS,
        }
    }

    /// The outcome of `cut` under `profile`.
    pub(crate) fn under(&self, cut: Cut, profile: PlanCfgId) -> Tri {
        cell_tri(self.cell_of(cut, profile))
    }

    /// Whether `profile` holds no row of the entry (`cut == Tri::No`).
    pub(crate) fn cuts(&self, cut: Cut, profile: PlanCfgId) -> bool {
        (self.cell_of(cut, profile) & 3) == CELL_NO
    }

    /// Whether `cut` cuts under `profile` specifically because of the `test` atom.
    pub(crate) fn cuts_by_test(&self, cut: Cut, profile: PlanCfgId) -> bool {
        let cell = self.cell_of(cut, profile);
        (cell & 3) == CELL_NO && (cell & CELL_BY_TEST != 0)
    }

    /// Whether this file's own `#![cfg]` cuts under `profile`.
    pub(crate) fn own_cuts(&self, profile: PlanCfgId) -> bool {
        self.cuts(self.own, profile)
    }

    /// Whether this file's own `#![cfg]` cuts under `profile` specifically because of `test`.
    pub(crate) fn own_cuts_by_test(&self, profile: PlanCfgId) -> bool {
        self.cuts_by_test(self.own, profile)
    }

    /// Whether `cut` is `Tri::No` under EVERY profile in the `PlanCfgSet` (returns `false` when
    /// the set is empty or `cut == Cut::HOLDS`).
    pub(crate) fn cuts_all(&self, cut: Cut) -> bool {
        let row = self.row_of(cut);
        !row.is_empty() && row.iter().all(|&c| (c & 3) == CELL_NO)
    }

    /// Whether `cut` is `Tri::No` under AT LEAST ONE profile in the `PlanCfgSet`.
    pub(crate) fn any_cuts(&self, cut: Cut) -> bool {
        self.row_of(cut).iter().any(|&c| (c & 3) == CELL_NO)
    }

    /// The cumulative cfg-attribute digest of the deepest entry starting at `place`, or `None`
    /// when neither the file, any enclosing ancestor, nor the entry carries a `#[cfg]` / `#[cfg_attr]`.
    pub(crate) fn cfg_of(&self, place: u32) -> Option<ContentId> {
        let past = self.cfgs.partition_point(|one| one.0 <= place);
        match past.checked_sub(1).and_then(|at| self.cfgs.get(at)) {
            Some((start, digest)) if *start == place => Some(*digest),
            _ => None,
        }
    }
}

/// The cuts of a decoded `FileItemsView`, lexed in `edition`, evaluated against `cfg_set`, in `g`:
/// the one home shared by [`file_cuts`] (planning) and `run_ids` (verifying a missing `BodyCheck`
/// row was plan-time cfg-cut by every reaching unit; rule 30).
pub(crate) fn cuts_of_view<'g>(
    name: Name,
    view: &FileItemsView<'_>,
    edition: Edition,
    cfg_set: &PlanCfgSet,
    g: Alloc<'g>,
) -> FileCuts<'g> {
    let stride = cfg_set.len();
    let own_cfg = fold_cfgs(None, view, None);
    with alloc = g {
        let mut cells: Scratch<'g, u8> = Scratch::new();
        let mut acc: Scratch<'g, u8> = Scratch::with_capacity(stride);
        acc.extend_from_iter((0..stride).map(|_| CELL_YES));
        let mut tmp: Scratch<'g, u8> = Scratch::with_capacity(stride);
        tmp.extend_from_iter((0..stride).map(|_| CELL_YES));

        let own = if stride == 0 || fold_own_cut_row(view, None, edition, cfg_set, &mut acc, &mut tmp, g) {
            Cut::HOLDS
        } else {
            let id = Cut(0);
            cells.extend_from_slice(&acc);
            id
        };

        let mut chain: Scratch<'g, (Cut, Option<ContentId>)> = Scratch::with_capacity(view.len());
        let mut at = Scratch::new();
        let mut cfgs = Scratch::new();
        for entry in view.items() {
            let (above, above_cfg) = entry
                .parent
                .and_then(|parent| chain.get(parent.at()).copied())
                .unwrap_or((own, own_cfg));
            let has_own_cfg = view.cfgs(Some(&entry.item)).next().is_some();
            let cut = if stride == 0 || (!has_own_cfg && above == Cut::HOLDS) {
                Cut::HOLDS
            } else if !has_own_cfg {
                above
            } else {
                if above == Cut::HOLDS {
                    acc.fill(CELL_YES);
                } else {
                    let from = (above.0 as usize) * stride;
                    acc.copy_from_slice(&cells[from..from + stride]);
                }
                if fold_own_cut_row(view, Some(&entry.item), edition, cfg_set, &mut acc, &mut tmp, g) {
                    Cut::HOLDS
                } else if above != Cut::HOLDS && acc.as_slice() == &cells[(above.0 as usize) * stride..(above.0 as usize + 1) * stride] {
                    above
                } else {
                    let row_idx = u32::try_from(cells.len() / stride).unwrap_or(u32::MAX);
                    cells.extend_from_slice(&acc);
                    Cut(row_idx)
                }
            };
            let cfg = fold_cfgs(above_cfg, view, Some(&entry.item));
            chain.push((cut, cfg));
            if cut != Cut::HOLDS {
                at.push((entry.range.start, cut));
            }
            if let Some(digest) = cfg {
                cfgs.push((entry.range.start, digest));
            }
        }
        assert!(at.is_sorted_by_key(|one| one.0), "outline {name:?} lists an entry that starts before the one above it (engine_plan_cfg.rs `cuts_of_view`)");
        assert!(cfgs.is_sorted_by_key(|one| one.0), "outline {name:?} lists a cfg entry that starts before the one above it (engine_plan_cfg.rs `cuts_of_view`)");
        FileCuts { stride, own, cells, at, cfgs }
    }
}

/// Checks whether the file's `#![cfg]` digest and every non-data `Locate::File` part's cumulative
/// cfg digest are identical between `old_view`/`old_parts` and `new_view`/`new_parts`. Used by
/// `engine_ready_edit::wake` so editing a `#[cfg]` on a `mod` child (or file `#![cfg]`) triggers
/// `ReadyRefused::ModuleTree` and falls back cleanly to the phase path (rule 21).
pub(crate) fn mod_cfgs_unchanged(
    file: Name,
    old_view: &FileItemsView<'_>,
    new_view: &FileItemsView<'_>,
    old_parts: &[blaze_drive::record::Part],
    new_parts: &[blaze_drive::record::Part],
    g: Alloc<'_>,
) -> bool {
    let empty = PlanCfgSet::new();
    let old_own = fold_cfgs(None, old_view, None);
    let new_own = fold_cfgs(None, new_view, None);
    if old_own != new_own {
        return false;
    }
    let has_mod = old_parts
        .iter()
        .chain(new_parts.iter())
        .any(|p| matches!(p.locate, Locate::File { edition } if !crate::data_include::is_data(edition)));
    if !has_mod {
        return true;
    }
    let old_cuts = cuts_of_view(file, old_view, Edition::E2024, &empty, g);
    let new_cuts = cuts_of_view(file, new_view, Edition::E2024, &empty, g);
    let mut old_mods = old_parts
        .iter()
        .filter(|p| matches!(p.locate, Locate::File { edition } if !crate::data_include::is_data(edition)));
    let mut new_mods = new_parts
        .iter()
        .filter(|p| matches!(p.locate, Locate::File { edition } if !crate::data_include::is_data(edition)));
    loop {
        match (old_mods.next(), new_mods.next()) {
            (Some(a), Some(b)) => {
                if a.name != b.name || old_cuts.cfg_of(a.place) != new_cuts.cfg_of(b.place) {
                    return false;
                }
            }
            (None, None) => return true,
            _ => return false,
        }
    }
}

/// The cuts of `one`'s outline against `cfg_set`, in `g`: `None` when its record lists no body
/// and no file.
pub(crate) fn file_cuts<'g>(one: &Outlined<'_>, cfg_set: &PlanCfgSet, g: Alloc<'g>) -> Option<FileCuts<'g>> {
    let record = one.made.as_ref().ok()?;
    let planned = record.parts.iter().any(|part| matches!((part.name.kind, part.locate), (Kind::BodyCheck, Locate::Source(_)) | (_, Locate::File { .. })));
    if !planned {
        return None;
    }
    let view = record.file_items().unwrap_or_else(|why| panic!("outline {:?} lists parts and has no payload: {why} (engine_plan_cfg.rs `file_cuts`)", one.name))
        .unwrap_or_else(|why| panic!("outline {:?} lists parts and its payload is no FileItems record: {why:?} (engine_plan_cfg.rs `file_cuts`)", one.name));
    let edition = crate::work::FileEdition::from_byte(one.edition).unwrap_or_else(|| panic!("outline {:?} has an edition byte that is no edition (engine_plan_cfg.rs `file_cuts`)", one.name)).syntax;
    Some(cuts_of_view(one.name, &view, edition, cfg_set, g))
}

/// The cut of the body `part` of the outline whose cuts are `cuts` ([`file_cuts`]):
/// [`Cut::HOLDS`] for a file with none.
pub(crate) fn part_cut(cuts: Option<&FileCuts<'_>>, part: &blaze_drive::record::Part) -> Cut {
    cuts.map_or(Cut::HOLDS, |cuts| cuts.of(part.place))
}

/// The cumulative cfg-attribute digest of the body `part` of the outline whose cuts are `cuts`
/// ([`file_cuts`]): `None` when neither the file, any enclosing ancestor, nor the entry has a
/// `#[cfg]` / `#[cfg_attr]`.
pub(crate) fn part_cfg(cuts: Option<&FileCuts<'_>>, part: &blaze_drive::record::Part) -> Option<ContentId> {
    cuts.and_then(|cuts| cuts.cfg_of(part.place))
}

/// Each outline's cuts ([`file_cuts`]), computed lazily by index on first ask: made once for a
/// walk of many module trees over one slice (engine_body_plan.rs `Reach::walk`, engine_bodies.rs
/// `groups`, engine_heads.rs), so no unvisited file's outline payload is read or lexed (rule 77).
pub(crate) struct PlanCuts<'o, 'h, 'c, 'g> {
    outlined: &'o [Outlined<'h>],
    cfg_set: &'c PlanCfgSet,
    files: Scratch<'g, core::cell::OnceCell<Option<FileCuts<'g>>>>,
    alloc: Alloc<'g>,
}

impl<'o, 'h, 'c, 'g> PlanCuts<'o, 'h, 'c, 'g> {
    /// A lazy cut table over `outlined` against `cfg_set`, in `g`: allocates only empty slots
    /// until a file is asked.
    pub(crate) fn of(outlined: &'o [Outlined<'h>], cfg_set: &'c PlanCfgSet, g: Alloc<'g>) -> PlanCuts<'o, 'h, 'c, 'g> {
        let files = with alloc = g {
            let mut files = Scratch::with_capacity(outlined.len());
            files.extend_from_iter((0..outlined.len()).map(|_| core::cell::OnceCell::new()));
            files
        };
        PlanCuts { outlined, cfg_set, files, alloc: g }
    }

    /// The cuts of the outline at `at` in the slice they were made from; `None` for one with
    /// none ([`file_cuts`]).
    pub(crate) fn file(&self, at: usize) -> Option<&FileCuts<'g>> {
        let slot = self.files.get(at)?;
        slot.get_or_init(|| self.outlined.get(at).and_then(|one| file_cuts(one, self.cfg_set, self.alloc))).as_ref()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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

    fn test_profile(has_script: bool, atoms: &[(&str, Option<&str>)]) -> PlanCfgProfile {
        let mut sorted: Vec<(&str, Option<&str>), Global> = Vec::new_in(Global);
        sorted.extend_from_slice(atoms);
        sorted.sort_unstable();
        sorted.dedup();
        let has_test = sorted.iter().any(|&(n, v)| n == "test" && v.is_none());
        let test_atom = match (has_test, has_script) {
            (true, _) => Tri::Yes,
            (false, false) => Tri::No,
            (false, true) => Tri::Unknown,
        };
        let mut text = Vec::new_in(Global);
        let mut packed = Vec::new_in(Global);
        for &(name, val) in sorted.iter() {
            let n_off = text.len() as u32;
            let n_len = name.len() as u32;
            text.extend_from_slice(name.as_bytes());
            let (has_val, v_off, v_len) = match val {
                Some(v) => {
                    let off = text.len() as u32;
                    let len = v.len() as u32;
                    text.extend_from_slice(v.as_bytes());
                    (true, off, len)
                }
                None => (false, 0, 0),
            };
            packed.push((n_off, n_len, has_val, v_off, v_len));
        }
        PlanCfgProfile { has_script, test_only: false, test_atom, text, atoms: packed }
    }

    /// Rule-23 causal test for Fix #1: full plan-time cfg pruning cuts dead `target_arch` /
    /// `feature` modules (like 459/462 files in `linux-raw-sys`) when `has_script == false`,
    /// stays conservatively `Unknown` when `has_script == true`, preserves `cuts_by_test`,
    /// evaluates `#[cfg_attr(pred, cfg(...))]` soundly, and detects `mod` cfg edits via
    /// `mod_cfgs_unchanged`.
    #[test]
    fn full_plan_cfg_prunes_dead_arch_and_feature_mods_soundly() {
        let heap = blaze_own::testing::heap();
        let g = heap.alloc();
        let mut cfg_set = PlanCfgSet::new();
        // Profile 0: aarch64 linux lib (no script, feature = "general")
        cfg_set.profiles.push(test_profile(
            false,
            &[
                ("feature", Some("general")),
                ("target_arch", Some("aarch64")),
                ("target_os", Some("linux")),
                ("unix", None),
            ],
        ));
        // Profile 1: aarch64 linux test (no script, feature = "general", test)
        cfg_set.profiles.push(test_profile(
            false,
            &[
                ("feature", Some("general")),
                ("target_arch", Some("aarch64")),
                ("target_os", Some("linux")),
                ("test", None),
                ("unix", None),
            ],
        ));
        // Profile 2: build-script unit (same base cfgs, has_script = true)
        cfg_set.profiles.push(test_profile(
            true,
            &[
                ("feature", Some("general")),
                ("target_arch", Some("aarch64")),
                ("target_os", Some("linux")),
                ("unix", None),
            ],
        ));
        let lib = PlanCfgId(0);
        let test = PlanCfgId(1);
        let scripted = PlanCfgId(2);

        let src = r#"
#[cfg(all(target_arch = "aarch64", feature = "general"))]
mod live_arm64;

#[cfg(all(target_arch = "x86_64", feature = "general"))]
mod dead_x86_64;

#[cfg(all(target_arch = "aarch64", feature = "net"))]
mod dead_feature_net;

#[cfg(test)]
mod unit_tests;

#[cfg(all(target_arch = "x86_64", test))]
mod dead_arch_and_test;

#[cfg_attr(target_arch = "x86_64", cfg(any()))]
mod live_via_false_cfg_attr;

#[cfg_attr(target_arch = "aarch64", cfg(feature = "net"))]
mod undecided_via_true_cfg_attr;
"#;
        let bump = blaze_own::testing::bump();
        let outline = blaze_zir::file_items::outline(src, blaze_surface::Edition::E2021, g);
        let raw = outline.to_file_items(src, ContentId([1; 32]), g).expect("to_file_items");
        let bytes = blaze_scope::resolve::aligned(&raw, bump);
        let view = FileItemsView::read(bytes).expect("read FileItems");
        let file = Name::file(b"src/lib.rs");
        let cuts = cuts_of_view(file, &view, Edition::E2021, &cfg_set, g);

        let cut_of = |needle: &str| {
            let off = src.find(needle).expect("needle") as u32;
            let entry = view.items().find(|e| e.range.start <= off && off < e.range.end).expect("entry");
            cuts.of(entry.range.start)
        };

        // 1. Live arm64 + general: held by all 3 profiles.
        let c_live = cut_of("mod live_arm64;");
        assert_eq!(cuts.under(c_live, lib), Tri::Yes);
        assert_eq!(cuts.under(c_live, test), Tri::Yes);
        assert_eq!(cuts.under(c_live, scripted), Tri::Yes);

        // 2. Dead x86_64: cut (`No`) for lib & test, conservatively `Unknown` for build-script unit.
        let c_x86 = cut_of("mod dead_x86_64;");
        assert!(cuts.cuts(c_x86, lib));
        assert!(cuts.cuts(c_x86, test));
        assert!(!cuts.cuts_by_test(c_x86, lib));
        assert_eq!(cuts.under(c_x86, scripted), Tri::Unknown);
        assert!(!cuts.cuts_all(c_x86), "scripted profile prevents cuts_all");

        // On a script-free set (like `linux-raw-sys` lib + test), `cuts_all` MUST be true!
        let mut no_script_set = PlanCfgSet::new();
        no_script_set.profiles.push(cfg_set.profiles[0].clone());
        no_script_set.profiles.push(cfg_set.profiles[1].clone());
        let cuts_ns = cuts_of_view(file, &view, Edition::E2021, &no_script_set, g);
        let x86_start = view
            .items()
            .find(|e| e.range.start <= src.find("mod dead_x86_64;").unwrap() as u32 && (src.find("mod dead_x86_64;").unwrap() as u32) < e.range.end)
            .unwrap()
            .range
            .start;
        let net_start = view
            .items()
            .find(|e| e.range.start <= src.find("mod dead_feature_net;").unwrap() as u32 && (src.find("mod dead_feature_net;").unwrap() as u32) < e.range.end)
            .unwrap()
            .range
            .start;
        assert!(cuts_ns.cuts_all(cuts_ns.of(x86_start)), "dead arch mod cut by all script-free units");
        assert!(cuts_ns.cuts_all(cuts_ns.of(net_start)), "dead feature mod cut by all script-free units");

        // 3. `#[cfg(test)]` sets `cuts_by_test` on lib (non-test), held on test, Unknown on scripted.
        let c_tests = cut_of("mod unit_tests;");
        assert!(cuts.cuts(c_tests, lib));
        assert!(cuts.cuts_by_test(c_tests, lib));
        assert_eq!(cuts.under(c_tests, test), Tri::Yes);
        assert_eq!(cuts.under(c_tests, scripted), Tri::Unknown);

        // 4. `#[cfg(all(target_arch = "x86_64", test))]` on arm64 lib: cut, NOT by `test` alone.
        let c_both = cut_of("mod dead_arch_and_test;");
        assert!(cuts.cuts(c_both, lib));
        assert!(!cuts.cuts_by_test(c_both, lib), "flipping test still leaves arch = No");

        // 5. `#[cfg_attr(target_arch = "x86_64", cfg(any()))]`: false pred -> holds on lib/test.
        let c_ca_false = cut_of("mod live_via_false_cfg_attr;");
        assert_eq!(cuts.under(c_ca_false, lib), Tri::Yes);
        assert_eq!(cuts.under(c_ca_false, test), Tri::Yes);
        assert_eq!(cuts.under(c_ca_false, scripted), Tri::Unknown);

        // 6. `#[cfg_attr(target_arch = "aarch64", cfg(feature = "net"))]`: true pred -> conservative Unknown.
        let c_ca_true = cut_of("mod undecided_via_true_cfg_attr;");
        assert_eq!(cuts.under(c_ca_true, lib), Tri::Unknown);

        // 7. `mod_cfgs_unchanged`: editing a `mod`'s `#[cfg]` returns `false`, editing a fn body returns `true`.
        let src_old = "#[cfg(target_arch = \"x86_64\")]\nmod dead;\nfn f() -> u32 { 1 }\n";
        let src_body_edit = "#[cfg(target_arch = \"x86_64\")]\nmod dead;\nfn f() -> u32 { 2 }\n";
        let src_cfg_edit = "#[cfg(target_arch = \"aarch64\")]\nmod dead;\nfn f() -> u32 { 1 }\n";
        let mk_view_and_part = |s: &str| {
            let o = blaze_zir::file_items::outline(s, blaze_surface::Edition::E2021, g);
            let raw = o.to_file_items(s, ContentId([2; 32]), g).expect("to_file_items");
            let b = blaze_scope::resolve::aligned(&raw, bump);
            let off = s.find("mod dead;").unwrap() as u32;
            let v = FileItemsView::read(b).expect("read");
            let place = v.items().find(|e| e.range.start <= off && off < e.range.end).unwrap().range.start;
            let part = blaze_drive::record::Part {
                name: Name::file(b"src/dead.rs"),
                locate: Locate::File { edition: blaze_surface::Edition::E2021.byte() },
                place,
            };
            (b, part)
        };
        let (b_old, p_old) = mk_view_and_part(src_old);
        let (b_body, p_body) = mk_view_and_part(src_body_edit);
        let (b_cfg, p_cfg) = mk_view_and_part(src_cfg_edit);
        let v_old = FileItemsView::read(b_old).unwrap();
        let v_body = FileItemsView::read(b_body).unwrap();
        let v_cfg = FileItemsView::read(b_cfg).unwrap();
        assert!(mod_cfgs_unchanged(file, &v_old, &v_body, &[p_old], &[p_body], g));
        assert!(!mod_cfgs_unchanged(file, &v_old, &v_cfg, &[p_old], &[p_cfg], g));
    }
}
