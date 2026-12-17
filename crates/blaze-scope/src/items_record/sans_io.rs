//! Source facts for the item and module scope flags.

#![blaze::sans_io]

use blaze_id::ItemKey;
use blaze_own::Alloc;
use blaze_own::cap::Vec;

use super::{CrateNames, Guarded, guard, has_leading_inner_sans_io, module_parent, module_sans_io_here};
use crate::task::skip_attr_token_or_comment;

const OUTSIDE: u8 = 64;
pub(super) const DEPTH_LIMIT: usize = blaze_own::blaze_int::Cast::<u8, usize>::widen(OUTSIDE);

pub(super) fn first_marker_end(text: &str) -> Option<usize> {
    let end = text.find("sans_io").map(|start| start + "sans_io".len());
    record_scan(end.unwrap_or(text.len()));
    end
}

#[cfg(test)]
std::thread_local! {
    pub(super) static SCAN_BYTES: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
}

#[inline]
pub(super) fn record_scan(_bytes: usize) {
    #[cfg(test)]
    SCAN_BYTES.with(|n| n.set(n.get() + _bytes));
}

pub(super) struct SansIoFileIndex {
    marker_end: usize,
    text_len: usize,
    pub(super) leading: bool,
    intervals: core::ops::Range<usize>,
}

impl SansIoFileIndex {
    pub(super) fn contains(&self, intervals: &[(usize, usize)], offset: usize) -> bool {
        let offset = offset.min(self.text_len);
        if offset < self.marker_end {
            return false;
        }
        let intervals = &intervals[self.intervals.clone()];
        let next = intervals.partition_point(|&(open, _)| open < offset);
        next != 0 && offset <= intervals[next - 1].1
    }

    pub(super) fn mentions_sans_io(&self) -> bool {
        self.marker_end != 0
    }
}

fn set_coverage(
    intervals: &mut Vec<(usize, usize)>,
    open: &mut Option<usize>,
    target: usize,
    covered: bool,
) using alloc: Alloc<'_> {
    match (*open, covered) {
        (None, true) => *open = Some(target - 1),
        (Some(start), false) => {
            intervals.push((start, target - 1));
            *open = None;
        }
        (None, false) | (Some(_), true) => {}
    }
}

/// Memoized attribute bracket matching. A malformed attribute may reach EOF, so retain
/// the result for inner brackets too. A later leading-attribute check skips their bodies.
struct AttrBrackets<'a> {
    ends: Guarded<'a, super::Map<usize, Option<usize>>>,
    opens: Guarded<'a, Vec<usize>>,
}

impl AttrBrackets<'_> {
    fn end(&mut self, bytes: &[u8], open: usize) -> Option<usize> using alloc: Alloc<'_> {
        if let Some(&known) = self.ends.0.get(&open) {
            return known;
        }
        self.opens.0.push(open);
        let mut i = open + 1;
        while i < bytes.len() {
            if let Some(next) = skip_attr_token_or_comment(bytes, i) {
                record_scan(next - i);
                i = next;
                continue;
            }
            record_scan(1);
            match bytes[i] {
                b'[' => {
                    if let Some(&known) = self.ends.0.get(&i) {
                        let Some(end) = known else { break };
                        i = end + 1;
                        continue;
                    }
                    self.opens.0.push(i);
                }
                b']' => {
                    let start = self.opens.0.pop()?;
                    self.ends.0.insert(start, Some(i));
                    if self.opens.0.is_empty() {
                        return Some(i);
                    }
                }
                _ => {}
            }
            i += 1;
        }
        while let Some(start) = self.opens.0.pop() {
            self.ends.0.insert(start, None);
        }
        None
    }
}

/// One full brace walk. Only the outermost qualifying intervals are needed for a point query,
/// so the stored intervals are disjoint, with their endpoints in source order. The close offset
/// is included because a query examines the bytes strictly before its target.
fn scan_file(
    text: &str,
    marker_end: usize,
    intervals: &mut Vec<(usize, usize)>,
) -> bool using alloc: Alloc<'_> {
    let mut brackets = AttrBrackets {
        ends: guard(super::Map::new(), alloc),
        opens: guard(Vec::new(), alloc),
    };
    let bytes = text.as_bytes();
    let mut leading_at = |start: usize| {
        has_leading_inner_sans_io(&text[start..], |after_open| {
            let body = text.len() - after_open.len();
            let end = brackets.end(bytes, body - 1)?;
            Some((&text[body..end], &text[end + 1..]))
        })
    };
    let leading = leading_at(0);
    let mut depth = 0usize;
    let mut covering = None;
    let mut open = None;
    let mut i = 0usize;
    record_scan(bytes.len());
    while i < bytes.len() {
        if let Some(next) = skip_attr_token_or_comment(bytes, i) {
            // A prefix ending inside a char token may expose a brace the full lexer
            // skips. Only these bounded prefixes can change the full-token brace walk.
            if bytes[i] == b'\'' && bytes[i + 1..next].iter().any(|b| matches!(b, b'{' | b'}')) {
                for target in marker_end.max(i + 1)..next {
                    let mut partial_depth = depth;
                    let mut active = covering;
                    let mut j = i;
                    while j < target {
                        if let Some(end) = skip_attr_token_or_comment(&bytes[..target], j) {
                            record_scan(end - j);
                            j = end;
                            continue;
                        }
                        record_scan(1);
                        match bytes[j] {
                            b'{' => {
                                if active.is_none() && partial_depth < DEPTH_LIMIT && leading_at(j + 1) {
                                    active = Some(partial_depth);
                                }
                                partial_depth += 1;
                            }
                            b'}' if partial_depth > 0 => {
                                partial_depth -= 1;
                                if active == Some(partial_depth) {
                                    active = None;
                                }
                            }
                            _ => {}
                        }
                        j += 1;
                    }
                    set_coverage(intervals, &mut open, target, active.is_some());
                }
                set_coverage(intervals, &mut open, next, covering.is_some());
            }
            i = next;
            continue;
        }
        match bytes[i] {
            b'{' => {
                if covering.is_none() && depth < DEPTH_LIMIT && leading_at(i + 1) {
                    covering = Some(depth);
                    set_coverage(intervals, &mut open, i + 1, true);
                }
                depth += 1;
            }
            b'}' if depth > 0 => {
                depth -= 1;
                if covering == Some(depth) {
                    covering = None;
                    set_coverage(intervals, &mut open, i + 1, false);
                }
            }
            _ => {}
        }
        i += 1;
    }
    if let Some(start) = open {
        intervals.push((start, bytes.len()));
    }
    leading
}

pub(super) fn file_indexes<'a>(
    names: &CrateNames<'_>,
    intervals: &mut Vec<(usize, usize)>,
) -> Guarded<'a, Vec<SansIoFileIndex>> using alloc: Alloc<'a> {
    let mut files = guard(Vec::with_capacity(names.files.len()), alloc);
    for file in names.files.iter() {
        files.0.push(SansIoFileIndex::new(file.text, intervals));
    }
    files
}

impl SansIoFileIndex {
    pub(super) fn new(text: &str, intervals: &mut Vec<(usize, usize)>) -> Self using alloc: Alloc<'_> {
        let start = intervals.len();
        let marker = first_marker_end(text);
        let leading = marker.map_or(false, |end| scan_file(text, end, intervals));
        Self {
            marker_end: marker.unwrap_or(0),
            text_len: text.len(),
            leading,
            intervals: start..intervals.len(),
        }
    }
}

pub(super) struct ModuleSansIoCache<'a> {
    root: bool,
    distances: Guarded<'a, Vec<u8>>,
}

impl<'a> ModuleSansIoCache<'a> {
    pub(super) fn new(
        names: &CrateNames<'_>,
        modules: &[ItemKey],
        files: &[SansIoFileIndex],
        intervals: &[(usize, usize)],
    ) -> Self using alloc: Alloc<'a> {
        const UNKNOWN: u8 = u8::MAX;
        const VISITING: u8 = UNKNOWN - 1;
        let root = files.first().map_or(false, |file| file.leading);
        let mut distances = guard(Vec::new(), alloc);
        if root || !files.iter().any(SansIoFileIndex::mentions_sans_io) {
            return Self { root, distances };
        }
        distances.0.reserve(modules.len());
        for &module in modules {
            let local = module_sans_io_here(
                names,
                module,
                |file| files[file].mentions_sans_io(),
                |file, _| files[file].leading,
                |file, _, offset| files[file].contains(intervals, offset),
            );
            distances.0.push(if local { 0 } else { UNKNOWN });
        }

        // Memoize the distance to the first qualifying ancestor. A boolean alone would
        // incorrectly pass a scope through more than 64 ancestor links. A cycle reached
        // without finding a local scope is outside.
        let mut path = guard(Vec::new(), alloc);
        for start in 0..modules.len() {
            let mut node = start;
            let mut distance = loop {
                match distances.0[node] {
                    VISITING => break OUTSIDE,
                    UNKNOWN => {
                        distances.0[node] = VISITING;
                        path.0.push(node);
                        let Some(parent) = module_parent(names, modules[node])
                            .and_then(|key| modules.binary_search(&key).ok()) else { break OUTSIDE };
                        node = parent;
                    }
                    known => break known,
                }
            };
            while let Some(node) = path.0.pop() {
                distance = (distance + 1).min(OUTSIDE);
                distances.0[node] = distance;
            }
        }
        Self { root, distances }
    }

    pub(super) fn contains(&self, module: usize) -> bool {
        self.root || self.distances.0.get(module).map_or(false, |&n| usize::from(n) < DEPTH_LIMIT)
    }
}
