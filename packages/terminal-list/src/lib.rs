//! A viewport over multiline items. Render into caller-owned text, then send only changed rows.
#![no_std]
#![forbid(unsafe_code)]

mod breaks;
mod cluster;
mod lookup;
mod props;
#[path = "gen/tables.rs"]
mod tables;
mod width_info;

use core::fmt::{self, Write};
use core::ops::Range;

pub enum Motion {
    First,
    Previous,
    Next,
    Last,
}

#[derive(Default)]
pub struct View {
    selected: Option<usize>,
    first: usize,
}

impl View {
    pub fn selected(&self) -> Option<usize> {
        self.selected
    }

    /// The next frame resolves Last against its fresh item count.
    pub fn navigate(&mut self, motion: Motion) {
        self.selected = Some(match motion {
            Motion::First => 0,
            Motion::Previous => self.selected.map_or(usize::MAX, |i| i.saturating_sub(1)),
            Motion::Next => self.selected.map_or(0, |i| i.saturating_add(1)),
            Motion::Last => usize::MAX,
        });
    }

    /// Scroll just far enough to show the selected item. Never show a partial item.
    fn visible(&mut self, count: usize, height: usize, lines: impl Fn(usize) -> usize) -> Range<usize> {
        let Some(last) = count.checked_sub(1) else {
            *self = Self::default();
            return 0..0;
        };
        self.selected = self.selected.map(|i| i.min(last));
        self.first = self.first.min(last);
        let focus = self.selected.unwrap_or(self.first);
        let mut end = self.first;
        let mut used = 0usize;
        while end < count {
            let n = lines(end);
            if n > height.saturating_sub(used) {
                break;
            }
            used += n;
            end += 1;
        }
        while focus >= end {
            used = used.saturating_add(lines(end));
            end += 1;
            while used > height && self.first < end {
                used = used.saturating_sub(lines(self.first));
                self.first += 1;
            }
        }
        while focus < self.first {
            self.first -= 1;
            used = used.saturating_add(lines(self.first));
            while used > height && end > self.first {
                end -= 1;
                used = used.saturating_sub(lines(end));
            }
        }
        self.first..end
    }
}

#[derive(Clone, Copy)]
pub enum Style {
    Plain,
    Bold,
    Dim,
    Yellow,
}

pub struct Item<'a> {
    pub label: &'a str,
    pub style: Style,
}

fn clipped(out: &mut impl Write, left: &mut usize, text: &str, paragraph: bool) -> fmt::Result {
    for part in cluster::clusters(text) {
        if part.contains(char::is_control) {
            continue;
        }
        let width = lookup::str_width(part.chars());
        if paragraph && width == 0 {
            continue;
        }
        let Some(remaining) = left.checked_sub(width) else {
            break;
        };
        out.write_str(part)?;
        *left = remaining;
    }
    Ok(())
}

fn style(out: &mut impl Write, style: Style) -> fmt::Result {
    out.write_str(match style {
        Style::Plain => "\x1b[0m",
        Style::Bold => "\x1b[0;1m",
        Style::Dim => "\x1b[0;2m",
        Style::Yellow => "\x1b[0;33m",
    })
}

/// One entry per header/footer row. A row may have several styled fragments.
pub struct Screen<'a> {
    pub cols: u16,
    pub rows: u16,
    pub header: &'a [&'a [Item<'a>]],
    pub footer: &'a [&'a [Item<'a>]],
    pub empty: Item<'a>,
}

impl Screen<'_> {
    fn row(&self, out: &mut impl Write, spans: &[Item<'_>]) -> fmt::Result {
        let mut left = usize::from(self.cols);
        for span in spans {
            style(out, span.style)?;
            clipped(out, &mut left, span.label, true)?;
        }
        out.write_str("\x1b[0m\n")
    }

    pub fn render<'a, T>(
        &self, out: &mut impl Write, view: &mut View, items: &'a [T],
        item: impl Fn(&'a T) -> Item<'a>,
    ) -> fmt::Result {
        let rows = usize::from(self.rows);
        let head = self.header.len().min(rows.saturating_sub(1));
        let foot = self.footer.len().min(rows.saturating_sub(1 + head));
        let height = rows - head - foot;
        for row in self.header.iter().take(head) {
            self.row(out, row)?;
        }
        let visible = view.visible(items.len(), height, |i| {
            items.get(i).map_or(0, |row| item(row).label.lines().count().max(1))
        });
        let mut remaining = height;
        if items.is_empty() && remaining > 0 {
            self.row(out, core::slice::from_ref(&self.empty))?;
            remaining -= 1;
        }
        for index in visible {
            let current = item(items.get(index).ok_or(fmt::Error)?);
            let selected = view.selected == Some(index);
            let mut lines = current.label.lines();
            for line in 0..current.label.lines().count().max(1) {
                let mut left = usize::from(self.cols);
                style(out, current.style)?;
                if selected {
                    out.write_str("\x1b[7m")?;
                }
                if view.selected.is_some() {
                    let mark = if selected && line == 0 { "› " } else { "  " };
                    clipped(out, &mut left, mark, false)?;
                }
                clipped(out, &mut left, lines.next().unwrap_or(""), false)?;
                if selected {
                    write!(out, "{:left$}", "")?;
                }
                out.write_str("\x1b[0m\n")?;
                remaining = remaining.saturating_sub(1);
            }
        }
        for _ in 0..remaining {
            out.write_char('\n')?;
        }
        for row in self.footer.iter().take(foot) {
            self.row(out, row)?;
        }
        Ok(())
    }
}

/// A size change invalidates every row, including rows removed by shrinking.
pub fn update(out: &mut impl Write, previous: Option<&str>, current: &str) -> fmt::Result {
    if previous.is_none() {
        out.write_str("\x1b[?25l\x1b[0m\x1b[2J")?;
    }
    let mut old = previous.unwrap_or("").lines();
    for (i, row) in current.lines().enumerate() {
        if old.next() != Some(row) {
            write!(out, "\x1b[{};1H\x1b[2K{row}", i + 1)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests;
