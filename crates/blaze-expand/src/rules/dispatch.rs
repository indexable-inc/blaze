//! First-token postings. Each hash slot names the first arm with that exact key.
//! Links use arm + 1 so zero ends a list and also marks a vacant hash slot.

use crate::atoms::wide;
use blaze_own::{Alloc, cap::Vec};
use crate::guarded::{Guarded, guard};

use super::{Arm, Def, First, Style, input::View};
use crate::tokens::{Delim, Ident, TokenKind, hash_bytes, index, row_slot};

/// Borrow spellings only during lookup. Identifiers have already lost their raw prefix.
/// Literal kind and punctuation spacing are left to the matcher, as in `View::admits`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Key<'a> {
    Any,
    Empty,
    Ident(Ident<'a>),
    Literal(&'a str, Ident<'a>),
    Punct(char),
    Group(Delim),
    Close(Delim),
}

impl Style {
    fn byte(self) -> u8 {
        match self {
            Self::FnLike => 0,
            Self::Attr => 1,
            Self::Derive => 2,
        }
    }
}

impl<'a> Key<'a> {
    fn token(kind: TokenKind, text: &'a str) -> Self {
        match kind {
            TokenKind::Ident { .. } => Self::Ident(Ident(text)),
            TokenKind::Literal { suffix_len, .. } => {
                let (body, suffix) = Ident::literal(text, suffix_len);
                Self::Literal(body, suffix)
            }
            TokenKind::Punct { char, .. } => Self::Punct(char),
            TokenKind::Open(delim) => Self::Group(delim),
            TokenKind::Close(delim) => Self::Close(delim),
        }
    }

    fn of(def: Def<'a>, first: First) -> Self {
        match first {
            First::Any => Self::Any,
            First::Empty => Self::Empty,
            First::Crate => Self::Ident(Ident("$crate")),
            First::Token(tok) => Self::token(def.kind(tok), def.text(tok)),
            First::Group(delim) => Self::Group(delim),
        }
    }

    fn hash(self, style: Style) -> u64 {
        let seed = 0x9e37_79b9_7f4a_7c15 ^ (u64::from(style.byte()) << 8);
        match self {
            Self::Any => seed,
            Self::Empty => seed ^ 1,
            Self::Ident(name) => name.hash(seed ^ 2),
            Self::Literal(body, suffix) => suffix.hash(hash_bytes(seed ^ 3, body.as_bytes())),
            Self::Punct(ch) => hash_bytes(seed ^ 4, &u32::from(ch).to_le_bytes()),
            Self::Group(delim) => seed ^ (5 + u64::from(delim.byte())),
            Self::Close(delim) => seed ^ (9 + u64::from(delim.byte())),
        }
    }
}

#[derive(Clone, Copy)]
struct Links {
    next: u32,
    invisible: u32,
}

pub(super) struct Index<'a> {
    heads: Guarded<'a, Vec<u32>>,
    links: Guarded<'a, Vec<Links>>,
    /// All fixed tokens admitted by an invisible input, in source order.
    invisible: [u32; 3],
    styles: u8,
}

impl<'a> Index<'a> {
    pub(super) fn new_in(alloc: Alloc<'a>) -> Self {
        Self {
            heads: guard(Vec::new(), alloc),
            links: guard(Vec::new(), alloc),
            invisible: [0; 3],
            styles: 0,
        }
    }

    fn slot(&self, def: Def<'_>, arms: &[Arm], style: Style, key: Key<'_>) -> usize {
        row_slot(&self.heads.0, key.hash(style), |idx| {
            matches!(arms.get(idx), Some(arm) if arm.style == style && Key::of(def, arm.first) == key)
        })
    }

    pub(super) fn build(&mut self, def: Def<'_>, arms: &[Arm]) -> bool {
        let mut size = if arms.is_empty() { 0usize } else { 2usize };
        while size / 2 < arms.len() {
            let Some(next) = size.checked_mul(2) else { return false };
            size = next;
        }
        let more_heads = size.saturating_sub(self.heads.0.len());
        let more_links = arms.len().saturating_sub(self.links.0.len());
        with alloc = self.heads.1 {
            if self.heads.0.try_reserve(more_heads).is_err()
                || self.links.0.try_reserve(more_links).is_err()
            {
                return false;
            }
            self.heads.0.clear();
            self.links.0.clear();
            self.heads.0.resize(size, 0);
            self.links.0.resize(arms.len(), Links { next: 0, invisible: 0 });
        }
        self.invisible = [0; 3];
        self.styles = 0;
        // Prepending in reverse makes both lists strictly increasing without a sort.
        for (idx, arm) in arms.iter().enumerate().rev() {
            let style = usize::from(arm.style.byte());
            self.styles |= 1 << style;
            let slot = self.slot(def, arms, arm.style, Key::of(def, arm.first));
            let id = index(idx + 1);
            let Some(link) = self.links.0.get_mut(idx) else { return false };
            let Some(head) = self.heads.0.get_mut(slot) else { return false };
            link.next = core::mem::replace(head, id);
            // First::Crate shares the ident bucket but never admits an invisible group.
            if matches!(arm.first, First::Token(_) | First::Group(Delim::Invisible)) {
                let Some(head) = self.invisible.get_mut(style) else { return false };
                link.invisible = core::mem::replace(head, id);
            }
        }
        true
    }

    pub(super) fn has(&self, style: Style) -> bool {
        self.styles & (1 << usize::from(style.byte())) != 0
    }

    pub(super) fn candidates(
        &self,
        def: Def<'_>,
        arms: &[Arm],
        style: Style,
        view: &View<'_, '_>,
    ) -> Candidates<'_> {
        let key = if view.top().is_empty() {
            Key::Empty
        } else {
            Key::token(view.kind(0), view.text(0))
        };
        let invisible = key == Key::Group(Delim::Invisible);
        let fixed = if invisible {
            self.invisible.get(usize::from(style.byte())).copied().unwrap_or(0)
        } else {
            self.heads.0.get(self.slot(def, arms, style, key)).copied().unwrap_or(0)
        };
        Candidates {
            links: &self.links.0,
            any: self.heads.0.get(self.slot(def, arms, style, Key::Any)).copied().unwrap_or(0),
            fixed,
            invisible,
        }
    }
}

/// Merge two disjoint ordered lists without borrowing the mutable input window.
pub(super) struct Candidates<'a> {
    links: &'a [Links],
    any: u32,
    fixed: u32,
    invisible: bool,
}

impl Candidates<'_> {
    pub(super) fn next(&mut self) -> Option<usize> {
        if self.fixed == 0 || (self.any != 0 && self.any < self.fixed) {
            let idx = wide(self.any.checked_sub(1)?);
            self.any = self.links.get(idx)?.next;
            Some(idx)
        } else {
            let idx = wide(self.fixed - 1);
            let link = self.links.get(idx)?;
            self.fixed = if self.invisible { link.invisible } else { link.next };
            Some(idx)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rules::DefTok;
    use crate::{Call, CallSite, Edition, lex};

    #[test]
    fn colliding_spellings_keep_distinct_ordered_postings() {
        let alloc = blaze_own::testing::heap().alloc();
        let edition = Edition::E2021;
        let body = lex("a b c d e f g h i", edition, alloc).expect("nine identifiers");
        let def = Def { body: &body, params: None };
        let style = Style::FnLike;
        // Four arms use eight slots. Nine distinct spellings force a probe collision.
        let mut seen = [None; 8];
        let (a, b) = (0..body.len()).find_map(|idx| {
            let key = Key::Ident(Ident(body.text_at(idx)));
            let slot = usize::try_from(key.hash(style) & 7).expect("three-bit slot");
            seen[slot].replace(idx).map(|prev| (prev, idx))
        }).expect("more keys than slots");
        let arm = |first| Arm {
            style, locs: 0, ops: 0, ops_end: 0, binders: 0, names: 0, first,
        };
        let fixed = |at| arm(First::Token(DefTok(index(at))));
        let arms = [fixed(a), arm(First::Any), fixed(b), fixed(a)];
        let mut table = Index::new_in(alloc);
        assert!(table.build(def, &arms));
        assert_eq!(table.heads.0.len(), seen.len());
        assert!(!table.has(Style::Derive));
        crate::frame::task(crate::frame::Tag::Expand, |frame| {
            for (at, expected) in [(a, &[0, 1, 3][..]), (b, &[1, 2][..])] {
                let input = lex(body.text_at(at), edition, alloc).expect("identifier");
                let call = Call::fn_like(&input, CallSite::root(edition));
                let view = View::new_in(&call, frame).expect("balanced input");
                let mut candidates = table.candidates(def, &arms, style, &view);
                for &idx in expected {
                    assert_eq!(candidates.next(), Some(idx));
                }
                assert_eq!(candidates.next(), None);
            }
        });
    }
}
