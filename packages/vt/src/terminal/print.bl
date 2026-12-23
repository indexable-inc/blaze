//! Printing (Terminal.zig `print`, 882; `printWrap`, 1410; `printRepeat`, 361).

use blaze_own::planted::Planted;

use super::{Mode, StatusDisplay, Terminal};
use crate::page::Wide;
use crate::plant::VtPlant;

/// What a codepoint joined to a grapheme does to its width (ghostty's `graphemeWidthEffect`).
enum WidthEffect {
    Ignore,
    Wide,
    Narrow,
    NoChange,
}

fn width_effect(prev: u32, cp: u32) -> WidthEffect {
    if cp == 0xFE0F || cp == 0xFE0E {
        let base = char::from_u32(prev).is_some_and(blaze_unicode::is_emoji);
        if !base {
            return WidthEffect::Ignore;
        }
        return if cp == 0xFE0F { WidthEffect::Wide } else { WidthEffect::Narrow };
    }
    match char::from_u32(cp).and_then(blaze_unicode::char_width) {
        Some(0) => WidthEffect::NoChange,
        Some(_) | None => WidthEffect::Wide,
    }
}

/// The width a codepoint takes alone: 1 up to 0xFF, else the table's, at most 2.
pub(crate) fn cp_width(c: u32) -> usize {
    if c <= 0xFF {
        return 1;
    }
    match char::from_u32(c).and_then(blaze_unicode::char_width) {
        Some(w) => w.min(2),
        None => 1,
    }
}

/// Whether `c` continues the grapheme `cps` (no break between them). Clusters are UAX #29's
/// legacy clusters (blaze-unicode); a grapheme past 32 codepoints takes no more.
fn continues(cps: &[u32], c: u32) -> bool {
    let mut buf = [0u8; 4 * 33];
    let mut n = 0;
    if cps.len() >= 32 {
        return false;
    }
    for &cp in cps.iter().chain(core::iter::once(&c)) {
        let Some(ch) = char::from_u32(cp) else { return false };
        let Some(out) = buf.get_mut(n..).filter(|out| out.len() >= ch.len_utf8()) else {
            return false;
        };
        n += ch.encode_utf8(out).len();
    }
    let Some(bytes) = buf.get(..n) else { return false };
    let Ok(s) = core::str::from_utf8(bytes) else { return false };
    blaze_unicode::graphemes(s).next().is_some_and(|first| first.len() == s.len())
}

impl<P: Planted<VtPlant>> Terminal<'_, P> {
    /// Prints `c` at the cursor.
    pub(super) fn print(&mut self, c: u32) {
        if self.status_display != StatusDisplay::Main {
            return;
        }
        let cols = self.cols;
        let region = self.region;
        let wrap = self.modes.get(Mode::Wraparound);
        let s = self.scr();
        let mut right_limit = if s.cursor.x > region.right { cols } else { region.right + 1 };
        // A resize can move the pending cell away from the right edge.
        // Resolve the deferred advance before locating a grapheme's base.
        if s.cursor.pending_wrap && s.cursor.x < right_limit - 1 {
            s.cursor.x += 1;
            s.cursor.pending_wrap = false;
        }
        let has_base = s.cursor.x > 0 || s.cursor.pending_wrap;

        if c > 255
            && self.modes.get(Mode::GraphemeCluster)
            && has_base
            && self.print_grapheme(c, right_limit)
        {
            return;
        }

        let width = cp_width(c);
        if width == 0 {
            if self.modes.get(Mode::GraphemeCluster) {
                return;
            }
            let s = self.scr();
            let left = if s.cursor.pending_wrap { 0 } else { 1 };
            if s.cursor.x == 0 && left == 1 {
                return;
            }
            let r = s.cursor_r();
            let mut px = s.cursor.x - left;
            if s.pages.cell(r, px).wide() == Wide::SpacerTail {
                if px == 0 {
                    return;
                }
                px -= 1;
            }
            let prev = s.pages.cell(r, px);
            if !prev.has_text() {
                return;
            }
            if (c == 0xFE0F || c == 0xFE0E)
                && !char::from_u32(prev.codepoint()).is_some_and(blaze_unicode::is_emoji)
            {
                return;
            }
            // Match mode 2027's 32-codepoint per-cell cap so combining-mark floods
            // cannot grow a single cell to 65,535 codepoints.
            if s.graphemes(prev).len() >= 32 {
                return;
            }
            s.append_grapheme(r, px, c);
            return;
        }

        self.previous_char = Some(c);
        if self.scr().cursor.pending_wrap && wrap {
            self.print_wrap();
            right_limit = region.right + 1;
        }
        let wide = width == 2 && right_limit - region.left > 1;
        if wide && self.scr().cursor.x == right_limit - 1 {
            if !wrap {
                return;
            }
            let spacer = if right_limit == cols { Wide::SpacerHead } else { Wide::Narrow };
            self.scr().mark_cursor_dirty();
            self.scr().print_cell(0, spacer);
            self.print_wrap();
            right_limit = region.right + 1;
        }
        // Insert on the destination row, after any wide-character wrap.
        if self.modes.get(Mode::Insert) && self.scr().cursor.x + width < right_limit {
            self.insert_blanks(width);
        }
        let s = self.scr();
        s.mark_cursor_dirty();
        if wide {
            s.print_cell(c, Wide::Wide);
            s.cursor.x += 1;
            s.print_cell(0, Wide::SpacerTail);
        } else {
            s.print_cell(if width == 1 { c } else { 0 }, Wide::Narrow);
        }
        s.cursor.pending_wrap = s.cursor.x == right_limit - 1;
        if !s.cursor.pending_wrap {
            s.cursor.x += 1;
        }
    }

    /// Mode 2027: joins `c` to the grapheme left of the cursor if no break comes between them.
    /// Whether it was joined (or dropped as an ignored variation selector).
    fn print_grapheme(&mut self, c: u32, right_limit: usize) -> bool {
        let wrap = self.modes.get(Mode::Wraparound);
        let cols = self.cols;
        let margin = self.region.right;
        let s = self.scr();
        let x = s.cursor.x;
        let left = if wrap {
            usize::from(!s.cursor.pending_wrap)
        } else if x != right_limit - 1 {
            1
        } else {
            usize::from(s.cursor_cell().codepoint() == 0)
        };
        let r = s.cursor_r();
        let Some(mut px) = x.checked_sub(left) else { return false };
        if s.pages.cell(r, px).wide() == Wide::SpacerTail {
            if px == 0 {
                return false;
            }
            px -= 1;
        }
        let mut pr = r;
        let prev = s.pages.cell(r, px);
        if prev.codepoint() == 0 {
            return false;
        }
        let mut cps = [0u32; 33];
        let g = s.graphemes(prev);
        if g.len() >= 32 {
            return false;
        }
        let Some(cluster) = cps.get_mut(..g.len() + 1) else { return false };
        let Some((base, tail)) = cluster.split_first_mut() else { return false };
        *base = prev.codepoint();
        tail.copy_from_slice(g);
        if !continues(cluster, c) {
            return false;
        }
        let Some(&last) = cluster.last() else { return false };
        match width_effect(last, c) {
            WidthEffect::Ignore => return true,
            WidthEffect::Wide if prev.wide() != Wide::Wide => {
                if cols == 1 || (px == right_limit - 1 && !wrap) {
                    return true;
                }
                // The pen and charset may have changed since the base was
                // printed. Hold its attributes across a possible scroll.
                let pen = s.cursor;
                let charset = core::mem::take(&mut s.charset);
                let style = prev.style_id();
                let link = s.cell_link(prev);
                s.styles.add(style, 1);
                s.links.add(link);
                s.cursor.style = *s.style(style);
                s.cursor.style_id = style;
                s.cursor.hyperlink = link;
                s.cursor.protected = prev.protected();
                s.cursor.semantic = prev.semantic();
                s.cursor.x = px;
                if s.cursor.x == right_limit - 1 {
                    let row_wrap = right_limit == cols;
                    if row_wrap {
                        s.cursor_row_mut().wrap = true;
                    }
                    // The source may be pruned by the wrap, or the cursor may
                    // stay on the same row. Replay the cluster we already copied.
                    s.mark_cursor_dirty();
                    s.print_cell(0, if row_wrap { Wide::SpacerHead } else { Wide::Narrow });
                    self.print_wrap();
                    let s = self.scr();
                    s.print_cell(prev.codepoint(), Wide::Wide);
                    pr = s.cursor_r();
                    px = s.cursor.x;
                    for &cp in cluster.iter().skip(1) {
                        s.append_grapheme(pr, px, cp);
                    }
                } else {
                    let mut w = prev;
                    w.set_wide(Wide::Wide);
                    s.pages.set_cell(r, px, w);
                }
                let s = self.scr();
                s.cursor.x += 1;
                s.print_cell(0, Wide::SpacerTail);
                s.styles.release(style, 1);
                s.links.release(link);
                s.charset = charset;
                s.cursor = crate::screen::Cursor { x: s.cursor.x, y: s.cursor.y, ..pen };
                s.cursor.pending_wrap = s.cursor.x == margin || s.cursor.x == cols - 1;
                if !s.cursor.pending_wrap {
                    s.cursor.x += 1;
                }
            }
            WidthEffect::Narrow if prev.wide() == Wide::Wide => {
                let mut nw = prev;
                nw.set_wide(Wide::Narrow);
                s.pages.set_cell(r, px, nw);
                let tx = px + 1;
                if tx < cols {
                    let mut tail = s.pages.cell(r, tx);
                    if tail.wide() == Wide::SpacerTail {
                        tail.set_wide(Wide::Narrow);
                        s.pages.set_cell(r, tx, tail);
                    }
                }
                s.cursor.x = tx.min(right_limit - 1);
                s.cursor.pending_wrap = px == right_limit - 1;
            }
            WidthEffect::Wide | WidthEffect::Narrow | WidthEffect::NoChange => {}
        }
        let s = self.scr();
        s.mark_cursor_dirty();
        s.append_grapheme(pr, px, c);
        true
    }

    /// Soft-wraps to the next row (Terminal.zig:1410).
    pub(super) fn print_wrap(&mut self) {
        let cols = self.cols;
        let left = self.region.left;
        let s = self.scr();
        let mark_wrap = s.cursor.x == cols - 1;
        if mark_wrap {
            s.cursor_row_mut().wrap = true;
        }
        let old_semantic = s.cursor.semantic;
        let old_clear = s.cursor.semantic_clear_eol;
        self.index();
        let s = self.scr();
        s.cursor.x = left;
        s.cursor.pending_wrap = false;
        s.cursor.semantic = old_semantic;
        s.cursor.semantic_clear_eol = old_clear;
        if old_semantic == crate::page::SemanticContent::Prompt {
            s.cursor_row_mut().prompt = crate::page::RowPrompt::Continuation;
        }
        if mark_wrap {
            s.cursor_row_mut().wrap_continuation = true;
        }
    }

    /// REP: the last printed character `n` more times (at least once), if one was printed.
    /// Bounded against huge CSI repeat counts (`CSI 999999999 b`) while preserving final
    /// cursor column alignment within the active region.
    pub(super) fn print_repeat(&mut self, n: usize) {
        let Some(c) = self.previous_char else { return };
        let count = n.max(1);
        let effective = if !self.modes.get(Mode::Wraparound) {
            let x = self.scr().cursor.x;
            let right_limit = if x > self.region.right { self.cols } else { self.region.right + 1 };
            count.min(right_limit.saturating_sub(x).max(1))
        } else {
            let cap = self.cols.saturating_mul(self.rows).max(256);
            if count > cap {
                let width = self.region.right.saturating_sub(self.region.left).saturating_add(1).max(1);
                let per_row = if cp_width(c) == 2 && width > 1 { (width / 2).max(1) } else { width };
                cap + (count - cap) % per_row
            } else {
                count
            }
        };
        for _ in 0..effective {
            self.print(c);
        }
    }
}
