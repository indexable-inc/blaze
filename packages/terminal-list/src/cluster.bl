//! UAX #29 extended clusters. Only the prefix since the last boundary matters.
use crate::breaks::{derived_property::InCB_Extend, grapheme::*, is_incb_linker};

pub(crate) fn clusters(text: &str) -> impl Iterator<Item = &str> {
    let mut rest = text;
    core::iter::from_fn(move || {
        let mut chars = rest.char_indices();
        let (_, first) = chars.next()?;
        let mut before = grapheme_category(first).2;
        let mut emoji = before == GC_Extended_Pictographic;
        let mut after_emoji_join = false;
        let mut consonant = before == GC_InCB_Consonant;
        let mut linked = false;
        let mut regional = before == GC_Regional_Indicator;
        let mut end = rest.len();
        for (i, c) in chars {
            let next = grapheme_category(c).2;
            let joins = match (before, next) {
                (GC_CR, GC_LF) => true,
                (GC_CR | GC_LF | GC_Control, _) | (_, GC_CR | GC_LF | GC_Control) => false,
                (GC_L, GC_L | GC_V | GC_LV | GC_LVT) => true,
                (GC_LV | GC_V, GC_V | GC_T) | (GC_LVT | GC_T, GC_T) => true,
                (_, GC_Extend | GC_ZWJ | GC_SpacingMark) | (GC_Prepend, _) => true,
                (_, GC_InCB_Consonant) => linked,
                (GC_ZWJ, GC_Extended_Pictographic) => after_emoji_join,
                (GC_Regional_Indicator, GC_Regional_Indicator) => regional,
                _ => false,
            };
            if !joins {
                end = i;
                break;
            }
            after_emoji_join = emoji && next == GC_ZWJ;
            emoji = next == GC_Extended_Pictographic || (emoji && next == GC_Extend);
            regional = next == GC_Regional_Indicator && !regional;
            if is_incb_linker(c) {
                linked = consonant;
            } else if !InCB_Extend(c) {
                consonant = next == GC_InCB_Consonant;
                linked = false;
            }
            before = next;
        }
        let (cluster, tail) = rest.split_at_checked(end)?;
        rest = tail;
        Some(cluster)
    })
}
