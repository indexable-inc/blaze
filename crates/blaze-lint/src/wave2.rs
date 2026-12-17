//! Additional canonical syntax lints for the shared token walk.

use blaze_lint_defs::{LintId, Level};
use blaze_own::{Alloc, cap::Vec};

use crate::sequences::{byte_index, word_index};
use crate::wave1::{Tokens, SyntaxFinding, FLOAT_CLASS, INT_CLASS, LIT_CLASS, LIFE_CLASS,
    OTHER_CLASS, OTHER_WORD, WORD_BASE};

enum Anchor {
    Punct(u8),
    Word(&'static str),
    Int,
    Float,
    Lit,
    Life,
    AnyWord,
}

macro_rules! syntax_checks {
    ($($check:ident => $name:literal @ $anchor:expr),+ $(,)?) => {
        #[derive(Clone, Copy)]
        pub(super) enum Check { $($check),+ }

        pub(super) const IDS: &[blaze_lint_defs::LintId] = &[
            $(blaze_lint_defs::LintId::named($name)),+
        ];
        const CHECKS: &[Check] = &[$(Check::$check),+];
        pub(super) const MASKS: [u128; super::OTHER_CLASS + 1] =
            super::class_masks(&[$($anchor),+]);

        pub(super) fn finding(
            at: usize,
            v: crate::wave1::Tokens<'_>,
            i: usize,
            in_use: bool,
            function_end: Option<usize>,
        ) -> Option<crate::SyntaxFinding> {
            let range = check(CHECKS[at], v, i, in_use, function_end)?;
            Some(crate::SyntaxFinding { lint: IDS[at], range })
        }
    };
}

#[path = "wave2_correctness.rs"]
mod correctness;
pub(crate) use correctness::State;
#[path = "wave2_attr.rs"]
mod attr;
#[path = "wave2_expr.rs"]
mod expr;
#[path = "wave2_rustc.rs"]
mod rustc;

const GROUPS: [&[LintId]; 4] = [correctness::IDS, attr::IDS, expr::IDS, rustc::IDS];
const ATTR: usize = correctness::IDS.len();
const EXPR: usize = ATTR + attr::IDS.len();
const RUSTC: usize = EXPR + expr::IDS.len();
const COUNT: usize = RUSTC + rustc::IDS.len();

const fn class_masks(anchors: &[Anchor]) -> [u128; OTHER_CLASS + 1] {
    let mut masks = [0; OTHER_CLASS + 1];
    let mut i = 0;
    while i < anchors.len() {
        let bits = 1u128 << i;
        match anchors[i] {
            Anchor::Punct(p) => masks[byte_index(p)] |= bits,
            Anchor::Word(w) => masks[WORD_BASE + word_index(w)] |= bits,
            Anchor::Int => masks[INT_CLASS] |= bits,
            Anchor::Float => masks[FLOAT_CLASS] |= bits,
            Anchor::Lit => masks[LIT_CLASS] |= bits,
            Anchor::Life => masks[LIFE_CLASS] |= bits,
            Anchor::AnyWord => {
                let mut word = WORD_BASE;
                while word <= OTHER_WORD {
                    masks[word] |= bits;
                    word += 1;
                }
            }
        }
        i += 1;
    }
    masks
}

const MASKS: [u128; OTHER_CLASS + 1] = {
    let mut masks = [0; OTHER_CLASS + 1];
    let mut i = 0;
    while i < masks.len() {
        masks[i] = (correctness::MASKS[i] & !correctness::STATEFUL)
            | attr::MASKS[i] << ATTR
            | expr::MASKS[i] << EXPR
            | rustc::MASKS[i] << RUSTC;
        i += 1;
    }
    masks
};

pub(super) const IDS: [LintId; COUNT] = {
    assert!(COUNT < crate::index(u128::BITS));
    let mut ids = [LintId::named("while_true"); COUNT];
    let mut group = 0;
    let mut at = 0;
    while group < GROUPS.len() {
        let mut i = 0;
        while i < GROUPS[group].len() {
            ids[at] = GROUPS[group][i];
            at += 1;
            i += 1;
        }
        group += 1;
    }
    ids
};

pub(super) const ALL: u128 = (1 << COUNT) - 1;

pub(super) fn activate(level: &mut impl FnMut(LintId) -> Level) -> u128 {
    let mut active = 0;
    for (i, &id) in IDS.iter().enumerate() {
        if level(id) != Level::Allow {
            active |= 1 << i;
        }
    }
    active
}

pub(super) fn token(
    active: u128,
    class: usize,
    v: Tokens<'_>,
    i: usize,
    in_use: bool,
    function_end: Option<usize>,
    out: &mut Vec<SyntaxFinding>,
) using alloc: Alloc<'_> {
    let mut checks = MASKS[class] & active;
    while checks != 0 {
        let at = crate::index(checks.trailing_zeros());
        checks &= checks - 1;
        let finding = if at < ATTR {
            correctness::finding(at, v, i, in_use, function_end)
        } else if at < EXPR {
            attr::finding(at - ATTR, v, i, in_use, function_end)
        } else if at < RUSTC {
            expr::finding(at - EXPR, v, i, in_use, function_end)
        } else {
            rustc::finding(at - RUSTC, v, i, in_use, function_end)
        };
        if let Some(finding) = finding {
            out.push(finding);
        }
    }
}
