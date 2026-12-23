//! The frames: findings grouped by place, the lines each frame shows (the enclosing item's
//! header and the span's lines), the window over long lines, the span marked on the code (or a
//! row of `^` under it), its label hung from it, fixes, the location row and the closing corner.

use blaze_own::cap::{BTreeSet, String, Vec};
use blaze_own::Alloc;
use blaze_text::Writes;

use super::lex::{Class, Classes, highlighter};
use super::text::{PATH_PUNCTUATION, encoded};
use super::text::{Cell, Diff, Ink, Pen, Plant, Show, Style, Under, push_cells, safe_width};
use super::{Background, Buffer, Caps, Colour, Finding, FixBox, Fixes, Input, Output, digits, frame_size, index_of, ink, line_col, tint};

/// The glyphs of the frame, Unicode or ASCII.
struct Glyphs {
    top: &'static str,
    bottom: &'static str,
    bar: &'static str,
    gap: &'static str,
    ellipsis: &'static str,
    ellipsis_width: u32,
    dot: &'static str,
    /// A label to the right of its span's first column: the hook under that column.
    hook_right: &'static str,
    /// A label to the left: the hook's corner under that column.
    hook_left: &'static str,
}

const UNICODE: Glyphs = Glyphs {
    top: "╭─",
    bottom: "╰─",
    bar: "│",
    gap: "⋮",
    ellipsis: "…",
    ellipsis_width: 1,
    dot: " · ",
    hook_right: "╰─",
    hook_left: "─╯",
};
const ASCII: Glyphs = Glyphs {
    top: ",-",
    bottom: "`-",
    bar: "|",
    gap: ":",
    ellipsis: "...",
    ellipsis_width: 3,
    dot: " - ",
    hook_right: "`-",
    hook_left: "-'",
};
const ASCII_WITHOUT_BACKTICKS: Glyphs = Glyphs { bottom: "'-", hook_right: "'-", ..ASCII };

/// The narrowest a label wraps in to the right of its hook; narrower, it goes flush left.
const LABEL_ROOM: u32 = 24;

/// Where each line of a file starts.
struct Lines {
    starts: Vec<u32>,
    len: u32,
}

impl Lines {
    fn reset(&mut self, text: &[u8]) using alloc: Alloc<'_> {
        self.starts.clear();
        self.starts.push(0);
        self.len = frame_size(text.len());
        for (at, &byte) in text.iter().take(index_of(self.len)).enumerate() {
            if byte == b'\n' {
                self.starts.push(frame_size(at + 1));
            }
        }
    }

    fn of_byte(&self, byte: u32) -> u32 {
        frame_size(self.starts.partition_point(|&start| start <= byte).saturating_sub(1))
    }

    fn start(&self, line: u32) -> u32 {
        self.starts.get(index_of(line)).copied().unwrap_or(self.len)
    }

    /// Past the line's last byte: before its `\n`, and before a `\r` ahead of that.
    fn end(&self, line: u32, text: &[u8]) -> u32 {
        match index_of(line).checked_add(1).and_then(|at| self.starts.get(at)) {
            Some(&next) => {
                let end = next - 1;
                if end > self.start(line) && text.get(index_of(end) - 1) == Some(&b'\r') { end - 1 } else { end }
            }
            None => self.len,
        }
    }

    /// Whether the line holds nothing but spaces and tabs.
    fn blank(&self, line: u32, text: &[u8]) -> bool {
        text.get(index_of(self.start(line))..index_of(self.end(line, text)))
            .is_some_and(|bytes| bytes.iter().all(|&b| b == b' ' || b == b'\t'))
    }
}

/// A span to draw: its bytes, its lines, its ink and label.
#[derive(Clone, Copy)]
struct Drawn<'t> {
    start: u32,
    end: u32,
    first: u32,
    last: u32,
    ink: Ink,
    label: &'t str,
}

/// A label to hang: the screen column its span starts at (from the code's first column), its
/// ink and words.
#[derive(Clone, Copy)]
struct Label<'t> {
    at: u32,
    ink: Ink,
    text: &'t str,
}

/// The horizontal window a line is drawn through: `offset` columns of the line skipped,
/// `budget` columns to draw in.
#[derive(Clone, Copy)]
struct Window {
    offset: u32,
    budget: u32,
    ellipsis: u32,
}

impl Window {
    /// Around the mark starting at byte `focus`, when the line does not fit; else from the
    /// line's start, cut on the right.
    fn around(cells: &[Cell<'_>], focus: Option<u32>, budget: u32, ellipsis: u32) -> Window {
        let mut window = Window { offset: 0, budget, ellipsis };
        let width = cells.last().map_or(0, |cell| cell.col.saturating_add(cell.width));
        let Some(focus) = focus else { return window };
        if width <= budget {
            return window;
        }
        let at = cells.iter().find(|cell| cell.byte >= focus).map_or(width, |cell| cell.col);
        let span = cells.iter().filter(|cell| cell.ink != Ink::None && cell.col >= at).fold(0u32, |sum, cell| sum.saturating_add(cell.width));
        if at.saturating_add(span.min(budget / 2) + ellipsis + 1) > budget {
            let want = at.saturating_sub(budget / 3);
            window.offset = cells.iter().map(|cell| cell.col).find(|&col| col >= want).unwrap_or(want);
        }
        window
    }

    /// The left ellipsis's width, the line columns drawn up to, and whether the line is cut on
    /// the right.
    fn span(&self, line_width: u32) -> (u32, u32, bool) {
        // An empty line stays empty: nothing of it is hidden.
        let left = if self.offset > 0 && line_width > 0 { self.ellipsis } else { 0 };
        let right = line_width.saturating_sub(self.offset) > self.budget.saturating_sub(left);
        let limit = self.offset.saturating_add(self.budget.saturating_sub(left + if right { self.ellipsis } else { 0 }));
        (left, limit, right)
    }

    /// Where `cell` is on the screen (from the code's first column), if it is drawn.
    fn screen(&self, cell: &Cell<'_>, line_width: u32) -> Option<u32> {
        let (left, limit, _) = self.span(line_width);
        (cell.col >= self.offset && cell.col <= limit && cell.width <= limit - cell.col).then(|| cell.col - self.offset + left)
    }
}

/// The frame's fixed facts while it is drawn.
struct Frame<'i> {
    caps: Caps,
    glyphs: &'static Glyphs,
    text: &'i [u8],
    lines: &'i Lines,
    classes: &'i Classes,
    gutter: u32,
    /// The code's columns: the width less the gutter and its bar.
    budget: u32,
    plant: Plant,
}

pub(super) fn frames(
    out: &mut dyn Output<'_>,
    input: &Input<'_>,
    order: &[(usize, &Finding<'_>)],
    caps: Caps,
    plant: Plant,
) using alloc: Alloc<'_> {
    let mut pen = Pen::new(out, caps);
    let single_fix = input.findings.iter().filter(|it| !it.fix.is_empty()).take(2).count() == 1;
    let mut at = 0;
    let mut lines = Lines { starts: Vec::new(), len: 0 };
    let mut shown_fixes = BTreeSet::new();
    while let Some(&(_, lead)) = order.get(at) {
        let file = lead.file;
        let Some(source) = input.sources.get(index_of(file)) else { break };
        lines.reset(source.text);
        let classes = Classes::of(highlighter(source.shown), source.text.get(..index_of(lines.len)).unwrap_or(source.text));
        while let Some(&(_, first)) = order.get(at) {
            if first.file != file {
                break;
            }
            // A group: the findings whose primary lines (and one each side) touch the first's.
            let reach = |finding: &Finding<'_>| {
                let first = lines.of_byte(finding.primary.start);
                let last = lines.of_byte(finding.primary.end.saturating_sub(1)).max(first);
                (first.saturating_sub(1), last.saturating_add(1))
            };
            let (_, mut high) = reach(first);
            let mut end = at + 1;
            while let Some(&(_, next)) = order.get(end) {
                let (low, next_high) = reach(next);
                if next.file != first.file || low > high {
                    break;
                }
                high = high.max(next_high);
                end += 1;
            }
            if at > 0 {
                pen.end();
            }
            let slice = order.get(at..end).unwrap_or_default();
            group(&mut pen, input, slice, &lines, &classes, single_fix, plant);
            // Emit each rule's fix box once beneath the frame group it applies to.
            shown_fixes.clear();
            for &(_, finding) in slice {
                let rule = finding.rule;
                if let Some(callout) = super::lint_fix_box(rule) {
                    if shown_fixes.insert(rule) {
                        fix_callout(pen.out, &callout, caps);
                    }
                }
            }
            at = end;
        }
        classes.free();
    }
    shown_fixes.free();
    lines.starts.free();
}

fn group(
    pen: &mut Pen<'_, '_>,
    input: &Input<'_>,
    group: &[(usize, &Finding<'_>)],
    lines: &Lines,
    classes: &Classes,
    single_fix: bool,
    plant: Plant,
) using alloc: Alloc<'_> {
    let caps = pen.caps;
    let colour = caps.colour != Colour::None;
    let edition_gate = colour && group.iter().any(|&(_, finding)| super::edition_fix_box(finding.rule).is_some());
    let hide_ticks = edition_gate;
    let glyphs = if caps.unicode {
        &UNICODE
    } else if edition_gate {
        &ASCII_WITHOUT_BACKTICKS
    } else {
        &ASCII
    };
    let Some(&(_, lead)) = group.first() else { return };
    let Some(source) = input.sources.get(index_of(lead.file)) else { return };
    let text = source.text;
    let first_line = source.first_line;

    // The spans, primary then secondary, each with its lines.
    let mut marks: Vec<Drawn<'_>> = Vec::new();
    for &(_, finding) in group {
        let label = if finding.primary.label.is_empty() && group.len() > 1 {
            finding.message
        } else {
            finding.primary.label
        };
        let spans = core::iter::once((finding.primary, ink(finding.severity), label))
            .chain(finding.secondary.iter().map(|mark| (*mark, Ink::Secondary, mark.label)));
        for (mark, ink, label) in spans {
            let first = lines.of_byte(mark.start);
            let last = if mark.end > mark.start { lines.of_byte(mark.end - 1).max(first) } else { first };
            marks.push(Drawn { start: mark.start, end: mark.end, first, last, ink, label });
        }
    }

    // The lines shown: each span's first and last, a fix's, and the enclosing item's header.
    let mut shown: Vec<u32> = Vec::new();
    for mark in marks.iter() {
        shown.push(mark.first);
        shown.push(mark.last);
    }
    let mut fixes: Vec<(usize, u32, u32)> = Vec::new();
    for &(at, finding) in group {
        if let (Some(first), Some(last)) = (finding.fix.first(), finding.fix.last()) {
            let from = lines.of_byte(first.start);
            let to = lines.of_byte(last.end.saturating_sub(1).max(last.start));
            fixes.push((at, from, to));
        }
    }
    // Expand overlapping edit ranges only once.
    fixes.sort_unstable_by_key(|&(_, from, _)| from);
    let mut through = None;
    for &(_, from, to) in fixes.iter() {
        let first = through.map_or(from, |last: u32| from.max(last.saturating_add(1)));
        if first <= to {
            shown.extend_from_iter(first..=to);
            through = Some(to);
        }
    }
    for &(_, finding) in group {
        let line = lines.of_byte(finding.primary.start);
        if let Some(head) = classes.enclosing(finding.item, finding.primary.start) {
            let head = lines.of_byte(head);
            if head < line {
                shown.push(head);
            }
        }
    }
    shown.sort_unstable();
    // A gap of one line is that line, dim, unless it is blank; a longer gap is a `⋮`.
    let mut filled: Vec<u32> = Vec::new();
    for &line in shown.iter() {
        if filled.last() == Some(&line) {
            continue;
        }
        if filled.last().is_some_and(|&previous| line - previous == 2) && !lines.blank(line - 1, text) {
            filled.push(line - 1);
        }
        filled.push(line);
    }
    shown.free();
    let shown = filled;
    let Some(&bottom) = shown.last() else {
        marks.free();
        fixes.free();
        shown.free();
        return;
    };

    let gutter = digits(first_line.saturating_add(bottom).saturating_add(1));
    let budget = caps.width().saturating_sub(gutter + 3).max(1);
    let frame = Frame { caps, glyphs, text, lines, classes, gutter, budget, plant };

    // One headline for findings that say the same thing (the owner's two `?` on one line).
    {
        let mut said = BTreeSet::new();
        for &(_, finding) in group {
            if said.insert((finding.severity.label(), finding.message)) {
                headline(pen, finding, hide_ticks);
            }
        }
        said.free();
    }
    location(pen, &frame, input, lead);

    let mut cells: Vec<Cell<'_>> = Vec::new();
    // Endpoints are shown individually. Spans strictly crossing a line have identical
    // coverage, so only the earliest (focus) and strongest (ink) matter.
    let mut events = Vec::with_capacity(marks.len().min(256));
    for (index, mark) in marks.iter().enumerate() {
        events.push((mark.first, true, index));
        if mark.last > mark.first {
            events.push((mark.last, false, index));
        }
    }
    events.sort_unstable();
    let mut pending = 0;
    let mut active = BTreeSet::new();
    let mut strength = BTreeSet::new();
    let mut visible = Vec::new();
    let mut edges = Vec::new();
    let mut covering = BTreeSet::new();
    fixes.sort_unstable_by_key(|&(at, _, last)| (last, at));
    let mut next_fix = 0;
    let mut hung: Vec<Label<'_>> = Vec::new();
    let mut previous = None;
    for &line in shown.iter() {
        if previous.is_some_and(|previous: u32| line - previous > 2) {
            pen.spaces(gutter + 1);
            pen.put(Style::DIM, glyphs.gap, 1);
            pen.end();
        }
        previous = Some(line);
        let line_width = build(&mut cells, text, lines, classes, line, caps.unicode, plant);
        let line_end = lines.end(line, text);
        // Ink the cells of each span on this line; note the labels of those ending here.
        visible.clear();
        while let Some(&(event_line, entering, index)) = events.get(pending) {
            if event_line != line || entering {
                break;
            }
            active.remove(&index);
            if let Some(mark) = marks.get(index) {
                strength.remove(&(mark.ink, index));
            }
            visible.push(index);
            pending += 1;
        }
        if let (Some(&first), Some(&(_, strongest))) = (active.first(), strength.last()) {
            visible.push(first);
            if strongest != first {
                visible.push(strongest);
            }
        }
        while let Some(&(event_line, _, index)) = events.get(pending) {
            if event_line != line {
                break;
            }
            visible.push(index);
            if let Some(mark) = marks.get(index).filter(|mark| mark.last > line) {
                active.insert(index);
                strength.insert((mark.ink, index));
            }
            pending += 1;
        }
        visible.sort_unstable();
        let first_text = cells.iter().find(|cell| !cell.is_space()).map_or(line_end, |cell| cell.byte);
        let mut focus = None;
        hung.clear();
        edges.clear();
        for (index, mark) in visible.iter().filter_map(|&index| marks.get(index).map(|mark| (index, mark))) {
            let from = if line == mark.first { mark.start.min(line_end) } else { first_text };
            let to = if line == mark.last { mark.end.min(line_end) } else { line_end };
            // All points at the end of a line share one synthetic cell.
            if from == line_end && cells.last().map_or(true, |cell| cell.byte != line_end) {
                cells.push(Cell {
                    byte: line_end, col: line_width, width: 1, show: Show::Spaces(1),
                    class: Class::Plain, diff: Diff::Same, ink: Ink::None,
                });
            }
            let begin = cells.partition_point(|cell| cell.byte <= from).saturating_sub(1);
            let end = cells.partition_point(|cell| cell.byte < to).max(begin + 1).min(cells.len());
            focus = focus.or_else(|| cells.get(begin).map(|cell| cell.byte));
            let priority = (mark.ink, index);
            edges.push((begin, true, priority));
            edges.push((end, false, priority));
        }
        // Sweep the endpoints once, even for many coincident or overlapping spans.
        edges.sort_unstable();
        let mut cursor = 0;
        for &(edge, entering, priority) in edges.iter() {
            if let Some(&(ink, _)) = covering.last() {
                for cell in cells.get_mut(cursor..edge).unwrap_or_default() {
                    cell.ink = ink;
                }
            }
            cursor = edge;
            if entering {
                covering.insert(priority);
            } else {
                covering.remove(&priority);
            }
        }
        let window = Window::around(&cells, focus, budget, glyphs.ellipsis_width);
        let width = cells.last().map_or(0, |cell| cell.col.saturating_add(cell.width));
        // A stronger span may supply the ink without moving a weaker span's hook.
        let left = cells.partition_point(|cell| cell.col < window.offset);
        for &(begin, entering, (_, index)) in edges.iter() {
            if let Some(mark) = marks.get(index).filter(|mark| entering && line == mark.last && !mark.label.is_empty()) {
                let at = cells.get(begin.max(left))
                    .filter(|cell| begin >= left || cell.byte < mark.end)
                    .and_then(|cell| window.screen(cell, width))
                    .unwrap_or(0);
                hung.push(Label { at, ink: mark.ink, text: mark.label });
            }
        }
        code_line(pen, &frame, &cells, Some(first_line.saturating_add(line).saturating_add(1)), window, focus.is_some());
        if !(caps.curly && caps.colour != Colour::None) {
            carets(pen, &frame, &cells, window);
        }
        // A label said once on a line: the leftmost of its marks carries it. Hung rightmost first.
        hung.sort_unstable_by_key(|label| label.at);
        let mut seen = BTreeSet::new();
        hung.retain_mut(|label| seen.insert((label.text, label.ink)));
        seen.free();
        hung.reverse();
        label_rows(pen, &frame, &hung, hide_ticks);
        while let Some(&(at, _, last)) = fixes.get(next_fix) {
            if last != line {
                break;
            }
            if let Some(finding) = input.findings.get(at) {
                fix(pen, &frame, finding, &mut cells);
            }
            next_fix += 1;
        }
    }
    footer(pen, &frame, input, group, single_fix);
    hung.free();
    covering.free();
    edges.free();
    visible.free();
    strength.free();
    active.free();
    events.free();
    cells.free();
    shown.free();
    fixes.free();
    marks.free();
}

/// The cells of `line`, its width returned.
fn build<'t>(
    cells: &mut Vec<Cell<'t>>,
    text: &'t [u8],
    lines: &Lines,
    classes: &Classes,
    line: u32,
    unicode: bool,
    plant: Plant,
) -> u32 using alloc: Alloc<'_> {
    cells.clear();
    let start = lines.start(line);
    let end = lines.end(line, text);
    let bytes = text.get(index_of(start)..index_of(end)).unwrap_or_default();
    push_cells(cells, bytes, start, 0, &|byte| classes.at(byte), Diff::Same, unicode, plant)
}

/// A class's look on the span's line: structure by brightness, one tint for literals.
fn class_style(class: Class, caps: Caps, plant: Plant) -> Style {
    match class {
        Class::Punct | Class::Comment | Class::Attribute | Class::Tick => Style::DIM,
        Class::Str | Class::Number => match tint(caps) {
            Some(rgb) => Style { rgb: Some(rgb), ..Style::PLAIN },
            None => Style::DIM,
        },
        Class::Plain | Class::Keyword | Class::Type | Class::Function | Class::Macro
        | Class::Lifetime | Class::Escape | Class::Code => {
            if plant == Plant::LoudNames { Style { bold: true, ..Style::fg(1) } } else { Style::PLAIN }
        }
    }
}

/// The look of a code cell: the span bold over every role; on the span's line (`line`) its
/// class's; a context line dim; a fix's removed text dim and struck, its inserted text green.
/// Where the terminal draws curly underlines, the span's is curly in its severity's colour and a
/// secondary span's single and uncoloured.
fn cell_style(cell: &Cell<'_>, line: bool, frame: &Frame<'_>) -> Style {
    let caps = frame.caps;
    let span = cell.ink > Ink::Secondary && cell.diff == Diff::Same;
    let mut style = match cell.diff {
        Diff::Removed => Style { strike: true, ..Style::DIM },
        Diff::Inserted => Style::fg(2),
        Diff::Same if span => Style::BOLD,
        Diff::Same if !line => Style::DIM,
        Diff::Same => class_style(cell.class, caps, frame.plant),
    };
    style.inverse = cell.class == Class::Escape;
    if caps.curly && caps.colour != Colour::None && cell.ink != Ink::None && cell.diff == Diff::Same {
        (style.under, style.under_colour) = match cell.ink {
            Ink::Secondary => (Under::Single, None),
            Ink::None | Ink::Error | Ink::Warning | Ink::Note => (Under::Curly, cell.ink.colour()),
        };
    }
    style
}

/// The gutter (a line number, `+` for a fix's line, or nothing) and the bar, all quiet.
fn gutter(pen: &mut Pen<'_, '_>, frame: &Frame<'_>, number: Option<u32>, plus: bool) {
    match (number, plus) {
        (Some(number), _) => {
            pen.spaces(frame.gutter - digits(number));
            pen.style(Style::DIM);
            pen.out.int(number);
            pen.cols += digits(number);
        }
        (None, true) => {
            pen.spaces(frame.gutter - 1);
            pen.put(Style::fg(2), "+", 1);
        }
        (None, false) => pen.spaces(frame.gutter),
    }
    pen.spaces(1);
    pen.put(Style::DIM, frame.glyphs.bar, 1);
    pen.spaces(1);
}

/// A line of code through `window`; `line` when the span is on it (else it is context, dim).
fn code_line(pen: &mut Pen<'_, '_>, frame: &Frame<'_>, cells: &[Cell<'_>], number: Option<u32>, window: Window, line: bool) {
    gutter(pen, frame, number, number.is_none());
    let width = cells.last().map_or(0, |cell| cell.col.saturating_add(cell.width));
    let (left, limit, right) = window.span(width);
    let mut at = 0;
    if left > 0 {
        pen.put(Style::DIM, frame.glyphs.ellipsis, left);
        at = left;
    }
    for cell in cells {
        if cell.col < window.offset {
            continue;
        }
        if cell.col > limit || cell.width > limit - cell.col {
            break;
        }
        let want = cell.col - window.offset + left;
        if want > at {
            pen.spaces(want - at);
            at = want;
        }
        if cell.is_space() && cell.ink == Ink::None && cell.diff == Diff::Same {
            // A blank is a blank in any weight: no escape to say so.
            pen.spaces(cell.width);
        } else {
            pen.put(cell_style(cell, line, frame), cell.text(), cell.width);
        }
        at = at.saturating_add(cell.width);
    }
    if right {
        pen.put(Style::DIM, frame.glyphs.ellipsis, window.ellipsis);
        at = at.saturating_add(window.ellipsis);
    }
    if at == 0 && pen.out.trim_space() {
        // An empty line ends at its bar: no trailing space.
        pen.cols -= 1;
    }
    pen.end();
}

/// The cells of words with code in backticks; their width returned. When `hide_ticks` is true,
/// paired backtick delimiters are omitted so colored TTY labels rely on styling instead of raw
/// backticks.
fn words<'t>(cells: &mut Vec<Cell<'t>>, text: &'t str, unicode: bool, hide_ticks: bool) -> u32 using alloc: Alloc<'_> {
    cells.clear();
    let mut col = 0;
    let paired_spans = text.bytes().filter(|&b| b == b'`').count() / 2;
    let mut seen_ticks = 0usize;
    for (at, part) in text.split('`').enumerate() {
        if at > 0 {
            let tick_idx = seen_ticks;
            seen_ticks += 1;
            let is_paired_tick = tick_idx < paired_spans * 2;
            if !(hide_ticks && is_paired_tick) {
                col = push_cells(cells, b"`", u32::MAX, col, &|_| Class::Tick, Diff::Same, unicode, Plant::Clean);
            }
        }
        let in_paired_code = at % 2 == 1 && (at / 2) < paired_spans;
        let class = if in_paired_code { Class::Code } else { Class::Plain };
        col = push_cells(cells, part.as_bytes(), u32::MAX, col, &|_| class, Diff::Same, unicode, Plant::Clean);
    }
    col
}

/// A word of wrapped text: its cells `from..to`, its width, and whether it continues the word
/// before it (a word wider than a row, cut in pieces) with no space between.
#[derive(Clone, Copy)]
struct Word {
    from: usize,
    to: usize,
    width: u32,
    glued: bool,
}

/// `cells` (words between space cells) in rows of at most `first` columns, then `rest`: the
/// words, and each row's range of them. The last row never holds one word alone when the row
/// before it can give it a second: that word comes down with it.
fn wrap(cells: &[Cell<'_>], first: u32, rest: u32) -> (Vec<Word>, Vec<(usize, usize)>) using alloc: Alloc<'_> {
    let piece = first.min(rest).max(1);
    let mut words: Vec<Word> = Vec::new();
    let mut at = 0;
    while let Some(cell) = cells.get(at) {
        if cell.is_space() {
            at += 1;
            continue;
        }
        let (mut from, mut width, mut glued) = (at, 0u32, false);
        while let Some(cell) = cells.get(at) {
            if cell.is_space() {
                break;
            }
            if width > 0 && width.saturating_add(cell.width) > piece {
                words.push(Word { from, to: at, width, glued });
                (from, width, glued) = (at, 0, true);
            }
            width = width.saturating_add(cell.width);
            at += 1;
        }
        words.push(Word { from, to: at, width, glued });
    }
    let mut rows: Vec<(usize, usize)> = Vec::new();
    let (mut col, mut row_from) = (0u32, 0);
    for (index, word) in words.iter().enumerate() {
        let room = if rows.is_empty() { first } else { rest };
        let need = if col == 0 || word.glued { word.width } else { word.width.saturating_add(1) };
        if col > 0 && col.saturating_add(need) > room {
            rows.push((row_from, index));
            (row_from, col) = (index, word.width);
        } else {
            col = col.saturating_add(need);
        }
    }
    if !words.is_empty() {
        rows.push((row_from, words.len()));
    }
    if let [.., before, last] = rows.as_mut_slice() {
        if last.1 - last.0 == 1 && before.1 - before.0 >= 2 {
            if let (Some(moved), Some(alone)) = (words.get(before.1 - 1), words.get(last.0)) {
                if !alone.glued && !moved.glued && moved.width.saturating_add(1).saturating_add(alone.width) <= rest {
                    before.1 -= 1;
                    last.0 -= 1;
                }
            }
        }
    }
    (words, rows)
}

/// One row of wrapped words.
fn wrapped_row(pen: &mut Pen<'_, '_>, cells: &[Cell<'_>], words: &[Word], (from, to): (usize, usize), style: &dyn Fn(Class) -> Style) {
    let Some(row) = words.get(from..to) else { return };
    for (index, word) in row.iter().enumerate() {
        if index > 0 && !word.glued {
            pen.spaces(1);
        }
        let Some(piece) = cells.get(word.from..word.to) else { return };
        for cell in piece {
            // A single grapheme can be wider than an entire row.
            if cell.width > pen.caps.width().saturating_sub(pen.cols) {
                pen.put(style(cell.class), "?", 1);
            } else {
                pen.put(style(cell.class), cell.text(), cell.width);
            }
        }
    }
}

/// The row of `^` (the span) and `-` (a secondary span) under the marked cells, where the
/// terminal draws no curly underline: `^` in the severity's colour, `-` dim.
fn carets(pen: &mut Pen<'_, '_>, frame: &Frame<'_>, cells: &[Cell<'_>], window: Window) {
    let width = cells.last().map_or(0, |cell| cell.col.saturating_add(cell.width));
    if !cells.iter().any(|cell| cell.ink != Ink::None && window.screen(cell, width).is_some()) {
        return;
    }
    gutter(pen, frame, None, false);
    let mut at = 0;
    for cell in cells {
        let Some(screen) = window.screen(cell, width) else { continue };
        if cell.ink == Ink::None {
            continue;
        }
        if screen > at {
            pen.spaces(screen - at);
            at = screen;
        }
        let (glyph, style) = match cell.ink {
            Ink::Secondary => ("-", Style::DIM),
            Ink::None | Ink::Error | Ink::Warning | Ink::Note => ("^", Style { fg: cell.ink.colour(), ..Style::PLAIN }),
        };
        for _ in 0..cell.width {
            pen.put(style, glyph, 1);
        }
        at = at.saturating_add(cell.width);
    }
    pen.end();
}

/// A label's look: its severity's colour (a secondary span's: the ink), with `Class::Code`
/// bold when backtick delimiters are hidden in colored TTY snippets.
fn label_style(class: Class, ink: Ink, bold_code: bool) -> Style {
    Style {
        fg: if ink == Ink::Secondary { None } else { ink.colour() },
        bold: bold_code && class == Class::Code,
        inverse: class == Class::Escape,
        ..Style::PLAIN
    }
}

/// How a label hangs from its span.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Hang {
    /// `╰─ label`, the hook under the span's first column.
    Right,
    /// `label ─╯`, the corner under the span's first column, the label starting at `start`.
    Left { start: u32 },
    /// `╰─ label` wrapped in the room to the hook's right.
    Wrapped,
    /// No hook: the label flush at the code's left edge, wrapped with a hanging indent.
    Flush,
}

/// The shape a label of `width` columns hangs in under column `at` of `budget`: to the right
/// when it fits, else mirrored to the left, else wrapped right of the hook when that leaves
/// [`LABEL_ROOM`], else flush left.
fn hang(at: u32, width: u32, budget: u32) -> Hang {
    if width.saturating_add(at + 3) <= budget {
        Hang::Right
    } else if width.saturating_add(2) <= at {
        Hang::Left { start: at - 2 - width }
    } else if budget >= at + 3 + LABEL_ROOM {
        Hang::Wrapped
    } else {
        Hang::Flush
    }
}

/// The labels of one line, rightmost first, each hung from its span; on each row, a dim `│`
/// above each label still to come whose column the row leaves free.
fn label_rows(pen: &mut Pen<'_, '_>, frame: &Frame<'_>, labels: &[Label<'_>], hide_ticks: bool) using alloc: Alloc<'_> {
    let unicode = frame.caps.unicode;
    let glyphs = frame.glyphs;
    let budget = frame.budget;
    let mut cells: Vec<Cell<'_>> = Vec::new();
    for (index, label) in labels.iter().enumerate() {
        let width = words(&mut cells, label.text, unicode, hide_ticks);
        let shape = hang(label.at, width, budget);
        // Where the row's drawing starts, the room of its first row and the rest, and where
        // the rest start.
        let (start, first, rest, indent) = match shape {
            Hang::Right => (label.at, width.max(1), width.max(1), label.at + 3),
            Hang::Left { start } => (start, width.max(1), width.max(1), start),
            Hang::Wrapped => (label.at, budget - label.at - 3, budget - label.at - 3, label.at + 3),
            Hang::Flush => (0, budget, budget.saturating_sub(2).max(1), 2.min(budget - 1)),
        };
        let (words_of, rows) = wrap(&cells, first, rest);
        let ink = label.ink;
        for (row, &range) in rows.iter().enumerate() {
            gutter(pen, frame, None, false);
            let mut col = 0;
            // The hooks of the labels still to come, left of this row's drawing.
            let edge = if row == 0 { start } else { indent };
            let mut later = labels.get(index + 1..).unwrap_or_default();
            while let Some(label) = later.last() {
                if label.at >= edge {
                    break;
                }
                pen.spaces(label.at - col);
                pen.put(Style::DIM, glyphs.bar, 1);
                col = label.at + 1;
                later = later.get(..later.partition_point(|other| other.at > label.at)).unwrap_or_default();
            }
            pen.spaces(edge - col);
            if row == 0 && matches!(shape, Hang::Right | Hang::Wrapped) {
                pen.put(Style::DIM, glyphs.hook_right, 2);
                pen.spaces(1);
            }
            wrapped_row(pen, &cells, &words_of, range, &|class| label_style(class, ink, hide_ticks));
            if let Hang::Left { .. } = shape {
                pen.spaces(1);
                pen.put(Style::DIM, glyphs.hook_left, 2);
            }
            pen.end();
        }
        rows.free();
        words_of.free();
    }
    cells.free();
}

/// `error  the message`, wrapped at words under the message's first column, never leaving one
/// word alone on its last row.
fn headline(pen: &mut Pen<'_, '_>, finding: &Finding<'_>, hide_ticks: bool) using alloc: Alloc<'_> {
    let caps = pen.caps;
    let word = finding.severity.label();
    let ink = ink(finding.severity);
    pen.put(Style { bold: true, ..Style { fg: ink.colour(), ..Style::PLAIN } }, word, frame_size(word.len()));
    pen.spaces(2);
    let indent = frame_size(word.len()) + 2;
    let room = caps.width().saturating_sub(indent).max(1);
    let mut cells: Vec<Cell<'_>> = Vec::new();
    words(&mut cells, finding.message, caps.unicode, hide_ticks);
    let style = |class: Class| match class {
        Class::Code => Style::BOLD,
        Class::Tick => Style::DIM,
        Class::Escape => Style { inverse: true, ..Style::PLAIN },
        Class::Plain | Class::Keyword | Class::Type | Class::Function | Class::Macro | Class::Str
        | Class::Number | Class::Comment | Class::Lifetime | Class::Attribute | Class::Punct => Style::PLAIN,
    };
    let (words_of, rows) = wrap(&cells, room, room);
    for (row, &range) in rows.iter().enumerate() {
        if row > 0 {
            pen.end();
            pen.spaces(indent);
        }
        wrapped_row(pen, &cells, &words_of, range, &style);
    }
    pen.end();
    rows.free();
    words_of.free();
    cells.free();
}

/// `╭─ src/main.rs:2:18`: the path in the normal ink (a link where the terminal has them),
/// the rest dim.
fn location(pen: &mut Pen<'_, '_>, frame: &Frame<'_>, input: &Input<'_>, lead: &Finding<'_>) {
    let caps = frame.caps;
    let Some(source) = input.sources.get(index_of(lead.file)) else { return };
    let index = frame.lines.of_byte(lead.primary.start);
    let start = frame.lines.start(index);
    let (_, col) = line_col(frame.text.get(index_of(start)..).unwrap_or_default(), lead.primary.start - start);
    let line = index.saturating_add(1).saturating_add(source.first_line);
    let path = safe_width(source.shown, caps.unicode);
    let place = 2 + digits(line) + digits(col);
    let required = place + path.min(frame.glyphs.ellipsis_width);
    let prefix = (frame.gutter + 4).min(caps.width().saturating_sub(required));
    if prefix >= 3 {
        pen.spaces(prefix - 3);
        pen.put(Style::DIM, frame.glyphs.top, 2);
        pen.spaces(1);
    }
    let room = caps.width().saturating_sub(pen.cols);
    let link = caps.hyperlinks && caps.colour != Colour::None && !source.absolute.is_empty();
    if link {
        pen.out.str("\x1b]8;;");
        url(pen.out, input.link, source.absolute, line, col);
        pen.out.str("\x1b\\");
    }
    if path.saturating_add(place) <= room {
        pen.safe(Style::PLAIN, source.shown);
    } else if room >= place + frame.glyphs.ellipsis_width {
        // Cut only on a grapheme boundary, keeping the file name where possible.
        let keep = room - place - frame.glyphs.ellipsis_width;
        let mut from = 0;
        let mut remaining = path;
        for cluster in blaze_unicode::graphemes(source.shown) {
            if remaining <= keep {
                break;
            }
            remaining = remaining.saturating_sub(safe_width(cluster, caps.unicode));
            from += cluster.len();
        }
        pen.put(Style::DIM, frame.glyphs.ellipsis, frame.glyphs.ellipsis_width);
        if let Some(suffix) = source.shown.get(from..) {
            pen.safe(Style::PLAIN, suffix);
        }
    }
    pen.style(Style::DIM);
    pen.out.str(":").int(line);
    pen.cols += digits(line) + 1;
    if place > room {
        pen.end();
        pen.style(Style::DIM);
    }
    pen.out.str(":").int(col);
    pen.cols += digits(col) + 1;
    if link {
        pen.out.str("\x1b]8;;\x1b\\");
    }
    pen.end();
}

/// `template` with `{path}` (percent-encoded), `{line}` and `{col}` filled in; every byte that
/// could end the escape (a control, a space, anything not ASCII) percent-encoded.
fn url(out: &mut dyn Output<'_>, template: &str, path: &str, line: u32, col: u32) {
    let mut rest = template.as_bytes();
    while let Some((&byte, tail)) = rest.split_first() {
        if let Some(after) = rest.strip_prefix(b"{path}") {
            for &byte in path.as_bytes() {
                encoded(byte, PATH_PUNCTUATION, |c| { out.char(c); });
            }
            rest = after;
        } else if let Some(after) = rest.strip_prefix(b"{line}") {
            out.int(line);
            rest = after;
        } else if let Some(after) = rest.strip_prefix(b"{col}") {
            out.int(col);
            rest = after;
        } else {
            encoded(byte, b"/-._~:?#[]@!$&'()*+,;=%{}", |c| { out.char(c); });
            rest = tail;
        }
    }
}

// Keep the source byte count separate from the cells painted for a CRLF.
// An isolated CR at an edit boundary is data, even at the end of a piece.
fn preview_lines(bytes: &[u8]) -> impl Iterator<Item = (&[u8], u32, bool)> {
    bytes.split_inclusive(|&b| b == b'\n').map(|piece| {
        let visible = piece.strip_suffix(b"\r\n").or_else(|| piece.strip_suffix(b"\n"));
        (visible.unwrap_or(piece), frame_size(piece.len()), visible.is_some())
    })
}

/// A fix's lines after the code they change: removed text dim and struck through, inserted
/// text green; without colour, `[-removed-]{+inserted+}`.
fn fix<'t>(pen: &mut Pen<'_, '_>, frame: &Frame<'t>, finding: &Finding<'t>, cells: &mut Vec<Cell<'t>>) using alloc: Alloc<'_> {
    const MOST: u32 = 12;
    let text = frame.text;
    let (Some(first), Some(last)) = (finding.fix.first(), finding.fix.last()) else { return };
    let from_line = frame.lines.of_byte(first.start);
    let to_line = frame.lines.of_byte(last.end.saturating_sub(1).max(last.start));
    let from = frame.lines.start(from_line);
    let to = frame.lines.end(to_line, text);
    let plain = frame.caps.colour == Colour::None;
    let unicode = frame.caps.unicode;
    let classes = frame.classes;
    let class_of = |byte: u32| classes.at(byte);
    let window = Window { offset: 0, budget: frame.budget, ellipsis: frame.glyphs.ellipsis_width };
    let mut drawn = 0;
    let mut col = 0;
    cells.clear();
    let mut flush = |pen: &mut Pen<'_, '_>, cells: &mut Vec<Cell<'t>>, col: &mut u32| {
        code_line(pen, frame, cells, None, window, false);
        drawn += 1;
        cells.clear();
        *col = 0;
        if drawn == MOST {
            pen.spaces(frame.gutter + 1);
            pen.put(Style::DIM, frame.glyphs.gap, 1);
            pen.end();
        }
        drawn == MOST
    };
    let marker = |cells: &mut Vec<Cell<'t>>, col: &mut u32, text: &'static str, diff: Diff| {
        cells.push(Cell {
            byte: u32::MAX,
            col: *col,
            width: 2,
            show: Show::Str(text),
            class: Class::Plain,
            diff,
            ink: Ink::None,
        });
        *col = col.saturating_add(2);
    };
    let mut at = from;
    // A final empty edit copies the remainder of the last line.
    let tail = last.end.max(to);
    let end = super::Edit { start: tail, end: tail, insert: "" };
    for edit in finding.fix.iter().chain(core::iter::once(&end)) {
        // The text kept before the edit, line by line.
        let Some(kept) = text.get(index_of(at)..index_of(edit.start)) else { return };
        let mut base = at;
        for (visible, consumed, newline) in preview_lines(kept) {
            col = push_cells(cells, visible, base, col, &class_of, Diff::Same, unicode, frame.plant);
            if newline && flush(pen, cells, &mut col) {
                return;
            }
            base = base.saturating_add(consumed);
        }
        if edit.end > edit.start {
            if plain {
                marker(cells, &mut col, "[-", Diff::Removed);
            }
            let Some(removed) = text.get(index_of(edit.start)..index_of(edit.end)) else { return };
            col = push_cells(cells, removed, edit.start, col, &class_of, Diff::Removed, unicode, frame.plant);
            if plain {
                marker(cells, &mut col, "-]", Diff::Removed);
            }
        }
        if !edit.insert.is_empty() {
            if plain {
                marker(cells, &mut col, "{+", Diff::Inserted);
            }
            for (visible, _, newline) in preview_lines(edit.insert.as_bytes()) {
                col = push_cells(cells, visible, u32::MAX, col, &|_| Class::Plain, Diff::Inserted, unicode, frame.plant);
                if newline && flush(pen, cells, &mut col) {
                    return;
                }
            }
            if plain {
                marker(cells, &mut col, "+}", Diff::Inserted);
            }
        }
        at = edit.end;
    }
    code_line(pen, frame, cells, None, window, false);
}

/// `╰─ fix: blaze check --fix · blaze explain <rule>`, all of it dim, as far as it fits; where
/// the command cannot apply fixes ([`Fixes::ByHand`]), `apply by hand` in place of the command.
fn footer(pen: &mut Pen<'_, '_>, frame: &Frame<'_>, input: &Input<'_>, group: &[(usize, &Finding<'_>)], single_fix: bool) using alloc: Alloc<'_> {
    let caps = frame.caps;
    pen.spaces(frame.gutter + 1);
    pen.put(Style::DIM, frame.glyphs.bottom, 2);
    let room = caps.width();
    let mut first = true;
    let first_fix = group.iter().find(|(_, finding)| !finding.fix.is_empty());
    let offered = first_fix.is_some();
    // The fix's id where the caller gave ids (D70): the command that applies this one fix.
    let id = first_fix.and_then(|&(at, _)| input.ids.get(at)).filter(|id| !id.is_empty());
    let words = match (input.fixes, id, offered) {
        (Fixes::Command, Some(_), true) => Some("fix: blaze check --fix "),
        // One command fixes it only when it is the input's one fix.
        (Fixes::Command, None, true) if single_fix => Some("fix: blaze check --fix"),
        (Fixes::ByHand, _, true) => Some("apply by hand"),
        (Fixes::Command, None, true) | (Fixes::Command | Fixes::ByHand, _, false) => None,
    };
    let id = id.filter(|_| input.fixes == Fixes::Command).copied().unwrap_or("");
    if let Some(words) = words.filter(|words| {
        safe_width(id, caps.unicode)
            .saturating_add(pen.cols)
            .saturating_add(1)
            .saturating_add(frame_size(words.len())) <= room
    }) {
        pen.spaces(1);
        pen.put(Style::DIM, words, frame_size(words.len()));
        pen.safe(Style::DIM, id);
        first = false;
    }
    let mut explained = BTreeSet::new();
    for &(_, finding) in group {
        let rule = finding.rule;
        if rule.is_empty() || !explained.insert(rule) {
            continue;
        }
        let width = safe_width(rule, caps.unicode).saturating_add(14 + if first { 1 } else { 3 });
        if width > room.saturating_sub(pen.cols) {
            break;
        }
        if first {
            pen.spaces(1);
        } else {
            pen.put(Style::DIM, frame.glyphs.dot, 3);
        }
        first = false;
        pen.put(Style::DIM, "blaze explain ", 14);
        pen.safe(Style::DIM, rule);
    }
    explained.free();
    pen.end();
}

/// Box-drawing characters for [`fix_callout`], Unicode or ASCII.
struct CalloutBox {
    tl: &'static str,
    tr: &'static str,
    bl: &'static str,
    br: &'static str,
    h: &'static str,
    v: &'static str,
    dot: &'static str,
}

const CALLOUT_UNICODE: CalloutBox = CalloutBox {
    tl: "╭",
    tr: "╮",
    bl: "╰",
    br: "╯",
    h: "─",
    v: "│",
    dot: " · ",
};

const CALLOUT_ASCII: CalloutBox = CalloutBox {
    tl: "+",
    tr: "+",
    bl: "+",
    br: "+",
    h: "-",
    v: "|",
    dot: " - ",
};

/// Styles for [`fix_callout`]: emerald border + bold title, clean teal accent for file/section
/// hints, high-contrast bold for copy-pasteable commands/code, and muted labels.
fn fix_callout_styles(caps: Caps) -> (Style, Style, Style, Style, Style) {
    let dark = caps.background != Background::Light;
    let border = match caps.colour {
        Colour::True => Style {
            rgb: Some(if dark { [63, 185, 80] } else { [17, 99, 41] }),
            dim: true,
            ..Style::PLAIN
        },
        Colour::Ansi256 | Colour::Ansi16 => Style { fg: Some(2), dim: true, ..Style::PLAIN },
        Colour::None => Style::PLAIN,
    };
    let title = match caps.colour {
        Colour::True => Style {
            rgb: Some(if dark { [63, 185, 80] } else { [17, 99, 41] }),
            bold: true,
            ..Style::PLAIN
        },
        Colour::Ansi256 | Colour::Ansi16 => Style { fg: Some(2), bold: true, ..Style::PLAIN },
        Colour::None => Style::PLAIN,
    };
    let accent = match caps.colour {
        Colour::True => Style {
            rgb: Some(if dark { [126, 224, 210] } else { [15, 107, 98] }),
            ..Style::PLAIN
        },
        Colour::Ansi256 | Colour::Ansi16 => Style::fg(6),
        Colour::None => Style::PLAIN,
    };
    (border, title, accent, Style::BOLD, Style::DIM)
}

/// Draws a prominent rounded green/teal-accented `fix` callout box (`╭─ fix ───...─╮`) in
/// `Form::Frames`, with crisp ASCII fallback when `!caps.unicode`.
pub(crate) fn fix_callout(out: &mut dyn Output<'_>, fix: &FixBox<'_>, caps: Caps) {
    if fix.options.is_empty() {
        return;
    }
    with alloc = out.scratch() {
        draw_callout(out, fix, caps);
    }
}

fn draw_callout(out: &mut dyn Output<'_>, fix: &FixBox<'_>, caps: Caps) using alloc: Alloc<'_> {
    let unicode = caps.unicode;
    let box_ch = if unicode { &CALLOUT_UNICODE } else { &CALLOUT_ASCII };
    let (border, title_style, accent, cmd_style, label_style) = fix_callout_styles(caps);
    let title = if fix.title.is_empty() { "fix" } else { fix.title };
    let width = usize::from(caps.width.max(1));
    // Two rails and the widest single scalar need five columns.
    let boxed = width >= 5;
    let indent = if width >= 16 { 2 } else { 0 };
    let max_inner = if boxed { width - indent - 2 } else { width };
    let pad = if width >= 20 { 2 } else if width >= 10 { 1 } else { 0 };
    let mut heading = Buffer::new(alloc);
    let mut head = Pen::new(&mut heading, caps);
    head.field(title, title_style, Some(title_style));
    head.style(Style::PLAIN);
    let heading_width = super::text::columns(heading.as_str());
    let on_border = boxed && heading_width + 4 <= max_inner;
    let mut inner = if on_border { heading_width + 4 } else { 0 };

    // Retain the actual wrapped rows and their column counts. The longest row determines
    // both rules and every right rail, including rows with styled spans or file hints.
    let mut body = String::new();
    let mut rows = Vec::new();
    let mut add = |lead: usize, text: &str| {
        let room = super::text::word_room(text, max_inner.saturating_sub(lead + pad), max_inner);
        super::text::styled_rows(text, room, room, |line, cols| {
            let start = body.len();
            body.push_str(line);
            let lead = lead.min(max_inner.saturating_sub(cols));
            rows.push((start..body.len(), lead, cols));
            inner = inner.max((lead + cols + pad).min(max_inner));
        });
    };
    if !on_border {
        add(pad, heading.as_str());
    }
    let mut scratch = Buffer::new(alloc);
    for (idx, opt) in fix.options.iter().enumerate() {
        if idx > 0 {
            add(0, "");
        }
        let has_header = !opt.label.is_empty() || !opt.file_hint.is_empty();
        if has_header {
            scratch.clear();
            let mut header = Pen::new(&mut scratch, caps);
            header.field(opt.label, label_style, Some(cmd_style));
            if !opt.label.is_empty() && !opt.file_hint.is_empty() {
                header.put(label_style, box_ch.dot, 3);
            }
            header.field(opt.file_hint, accent, None);
            add(pad, scratch.as_str());
        }
        let lead = if has_header && width >= 20 { pad + 2 } else { pad };
        let command = (!opt.command.is_empty()).then_some(opt.command);
        for line in command.into_iter().chain(opt.code_lines.iter().copied()) {
            scratch.clear();
            let trimmed = line.trim();
            let section = trimmed.starts_with('[') && trimmed.ends_with(']');
            Pen::new(&mut scratch, caps).field(line, if section { accent } else { cmd_style }, None);
            add(lead, scratch.as_str());
        }
    }

    let mut pen = Pen::new(out, caps);
    let rule = |pen: &mut Pen<'_, '_>, left, right, title: bool| {
        pen.spaces(frame_size(indent));
        pen.put(border, left, 1);
        let mut fill = inner;
        if title {
            pen.put(border, box_ch.h, 1);
            pen.spaces(1);
            pen.put(Style::PLAIN, heading.as_str(), frame_size(heading_width));
            pen.spaces(1);
            fill -= heading_width + 3;
        }
        for _ in 0..fill {
            pen.put(border, box_ch.h, 1);
        }
        pen.put(border, right, 1);
        pen.end();
    };
    if boxed {
        rule(&mut pen, box_ch.tl, box_ch.tr, on_border);
    }
    for (range, lead, cols) in rows.iter().cloned() {
        if boxed {
            pen.spaces(frame_size(indent));
            pen.put(border, box_ch.v, 1);
        }
        pen.spaces(frame_size(lead));
        if let Some(line) = body.get(range) {
            pen.put(Style::PLAIN, line, frame_size(cols));
        }
        if boxed {
            pen.spaces(frame_size(inner.saturating_sub(lead + cols)));
            pen.put(border, box_ch.v, 1);
        }
        pen.end();
    }
    if boxed {
        rule(&mut pen, box_ch.bl, box_ch.br, false);
    }
    rows.free();
    body.free();
}
