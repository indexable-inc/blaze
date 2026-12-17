//! An ELF symbol's initial underscore is part of its identity.

use blaze_hash::cap::Map;
use blaze_own::{Alloc, DropWith, cap::Vec};
use super::{K, Kind, Module, Sink, View, find_fn_parts, find_loop_body_open, scope_track};
use crate::allowed::{ALLOW_SYMBOL_STRIP, SYMBOL_CONTEXT};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::UncheckedSymbolUnderscoreStrip,
    template: Template::UncheckedSymbolUnderscoreStrip,
    name: "unchecked-symbol-underscore-strip",
    lint: "unchecked_symbol_underscore_strip",
    version: 13,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "unchecked-symbol-underscore-strip",
        message: "stripping a symbol's leading underscore can resolve a different function. \
                  Check the Mach-O object format before removing its prefix",
    }],
};

fn symbol(name: &str) -> bool {
    name.split('_').any(|part| matches!(part, "symbol" | "symbols" | "sym" | "syms" | "dlsym" | "mangled" | "extern"))
        || ["extern_name", "fn_name", "func_name", "function_name", "link_name",
            "export_name", "import_name", "c_name", "abi_name"].iter()
            .any(|suffix| name.strip_suffix(*suffix).is_some_and(|prefix| prefix.is_empty() || prefix.ends_with('_')))
}

fn macho(name: &str) -> bool {
    name.split('_').any(|part| ["macho", "darwin", "macos", "apple"].iter()
        .any(|target| part.eq_ignore_ascii_case(target)))
        || name.split('_').zip(name.split('_').skip(1))
            .any(|(a, b)| a.eq_ignore_ascii_case("mach") && b.eq_ignore_ascii_case("o"))
}

struct Binding<'u> {
    name: &'u str,
    start: usize,
    end: usize,
}

/// Schedule proofs at the first token they cover. Delimiter links let us skip
/// entire nested bodies without revisiting them for each enclosing condition.
pub(crate) struct Context<'u> {
    symbol_end: usize,
    gated_end: usize,
    blocks: Vec<usize>,
    pending: Vec<(usize, usize)>,
    bindings: Vec<Binding<'u>>,
    verbatim: Map<&'u str, usize>,
}

impl<'u> Context<'u> {
    pub(crate) const fn new() -> Self {
        Self {
            symbol_end: 0, gated_end: 0, blocks: Vec::new(), pending: Vec::new(),
            bindings: Vec::new(), verbatim: Map::new(),
        }
    }

    pub(crate) fn finish(self, alloc: Alloc<'_>) {
        self.blocks.drop_with(alloc);
        self.pending.drop_with(alloc);
        self.bindings.drop_with(alloc);
        self.verbatim.drop_with(alloc);
    }

    pub(crate) fn bits(&self, i: usize) -> u16 {
        if i < self.gated_end { ALLOW_SYMBOL_STRIP }
        else if i < self.symbol_end { SYMBOL_CONTEXT }
        else { 0 }
    }

    pub(crate) fn observe(&mut self, v: &View<'u, '_>, i: usize) using alloc: Alloc<'_> {
        while self.pending.last().is_some_and(|&(start, _)| start <= i) {
            if let Some((_, end)) = self.pending.pop() {
                self.gated_end = self.gated_end.max(end);
            }
        }
        while self.blocks.last().is_some_and(|&end| end <= i) {
            self.blocks.pop();
        }
        while self.bindings.last().is_some_and(|b| b.end <= i) {
            if let Some(binding) = self.bindings.pop() {
                let _removed = self.verbatim.remove(binding.name);
            }
        }
        if i < self.gated_end {
            return;
        }
        let block_end = self.blocks.last().copied().unwrap_or(v.len());
        if v.punct(i, b'{') {
            if let Some(end) = v.closing(i) {
                self.blocks.push(end);
            }
        } else if v.punct(i, b'(') && i > 0 && v.is_ident(i - 1, "dlsym") {
            if let Some(close) = v.closing(i) {
                self.symbol_end = self.symbol_end.max(close);
            }
        } else if v.is_ident(i, "fn") {
            let Some(name) = v.path_ident(i + 1) else { return };
            let gated = macho(name);
            if gated || (symbol(name) && !name.starts_with("parse_")) {
                if let Some((_, _, _, end)) = find_fn_parts(v, i) {
                    if gated {
                        self.gated_end = end;
                    } else {
                        self.symbol_end = self.symbol_end.max(end);
                    }
                }
            }
        } else if v.punct(i, b'#') {
            let inner = v.punct(i + 1, b'!');
            let open = if inner { i + 2 } else { i + 1 };
            if !v.punct(open, b'[') || !v.is_ident(open + 1, "cfg") || !v.punct(open + 2, b'(') {
                return;
            }
            let Some(close) = v.closing(open) else { return };
            if cfg_guard(v, open + 3, close - 1) == Some(true) {
                self.gated_end = if inner { block_end } else { scope_track::annotated_end(v, close + 1) + 1 };
            }
        } else if v.is_ident(i, "if") {
            let Some(body) = find_loop_body_open(v, i + 1) else { return };
            let Some(end) = v.closing(body) else { return };
            match guard(v, i + 1, body) {
                Some(true) => self.pending.push((body, end)),
                Some(false) => {
                    if v.is_ident(end + 1, "else") {
                        if v.punct(end + 2, b'{') {
                            if let Some(stop) = v.closing(end + 2) {
                                self.pending.push((end + 2, stop));
                            }
                        }
                    } else if i > 0 && matches!(v.kind(i - 1), Some(K::P(b'{' | b';' | b'}') | K::Hole))
                        && exits_block(v, body, end)
                    {
                        self.pending.push((end + 1, block_end));
                    }
                }
                None => {}
            }
        } else if v.pair(i, b'=', b'>') && platform_arm(v, i) {
            self.gated_end = arm_end(v, i + 2, block_end);
        } else if v.is_ident(i, "let") {
            if let Some(binding) = verbatim_binding(v, i, block_end) {
                // The first live binding already covers nested occurrences.
                if !self.verbatim.contains_key(binding.name) {
                    let _previous = self.verbatim.insert(binding.name, binding.start);
                    self.bindings.push(binding);
                }
            }
        }
    }
}

fn exits_block(v: &View<'_, '_>, body: usize, end: usize) -> bool {
    let mut at = body + 1;
    while at < end {
        if matches!(v.ident(at), Some("return" | "break" | "continue"))
            && (at == body + 1 || v.punct(at - 1, b';'))
        {
            return true;
        }
        at = v.closing(at).unwrap_or(at) + 1;
    }
    false
}

fn verbatim_binding<'u>(v: &View<'u, '_>, i: usize, block_end: usize) -> Option<Binding<'u>> {
    let some = v.is_ident(i + 1, "Some") && v.punct(i + 2, b'(');
    let at = if some { i + 3 } else { i + 1 };
    let at = at + usize::from(v.is_ident(at, "mut"));
    let name = v.path_ident(at)?;
    let after = if some { v.closing(i + 2)? + 1 } else { at + 1 };
    let eq = super::func_scan::skip_let_type_to_eq(v, after)?;
    let mut j = eq + 1;
    while j < block_end && !matches!(v.kind(j), Some(K::P(b';' | b'{' | b'}' | b','))) {
        if v.punct(j, b'.') && v.is_ident(j + 1, "strip_prefix") && v.punct(j + 2, b'(')
            && matches!(v.str_at(j + 3), "'\\x01'" | "\"\\x01\"" | "'\\u{1}'" | "'\x01'")
        {
            let start = v.closing(j + 2)? + 1;
            let end = if i > 0 && matches!(v.ident(i - 1), Some("if" | "while")) {
                v.closing(find_loop_body_open(v, start)?)?
            } else { block_end };
            return Some(Binding { name, start, end });
        }
        if v.punct(j, b'!') || v.is_ident(j, "let") || v.pair(j, b'&', b'&') {
            return None;
        }
        j = v.closing(j).unwrap_or(j) + 1;
    }
    None
}

fn platform_arm(v: &View<'_, '_>, arrow: usize) -> bool {
    let mut start = arrow;
    let mut end = arrow;
    while start > 0 {
        let prev = start - 1;
        if matches!(v.kind(prev), Some(K::P(b'{' | b'}' | b',' | b';')))
            || (prev > 0 && v.pair(prev - 1, b'=', b'>'))
        {
            break;
        }
        if v.is_ident(prev, "if") {
            end = prev;
        }
        start = v.opening(prev).unwrap_or(prev);
    }
    platform_pattern(v, start, end)
}

fn arm_end(v: &View<'_, '_>, mut at: usize, limit: usize) -> usize {
    while at < limit && !matches!(v.kind(at), Some(K::P(b',' | b';' | b'}'))) {
        let next = v.closing(at).unwrap_or(at) + 1;
        if v.punct(at, b'{') && !v.is_ident(next, "else") {
            return next;
        }
        at = next;
    }
    at
}

/// The returned truth value is the branch that implies Mach-O. Neither
/// branch of an unrelated predicate proves anything.
fn guard(v: &View<'_, '_>, start: usize, end: usize) -> Option<bool> {
    predicate(v, start, end, false, 64)
}

fn cfg_guard(v: &View<'_, '_>, start: usize, end: usize) -> Option<bool> {
    predicate(v, start, end, true, 64)
}

/// Each level visits only its own operators, jumping over delimited groups.
/// Limit recursive descent on malformed or deeply nested input.
fn predicate(v: &View<'_, '_>, start: usize, mut end: usize, cfg: bool, fuel: u8) -> Option<bool> {
    let left = fuel.checked_sub(1)?;
    if cfg && end > start && v.punct(end - 1, b',') {
        end -= 1;
    }
    if start >= end {
        return None;
    }
    if cfg {
        if end == start + 3 && v.punct(start + 1, b'=') {
            let value = v.plain_string(start + 2)?;
            return ((v.is_ident(start, "target_vendor") && value == "apple")
                || (v.is_ident(start, "target_os")
                    && matches!(value, "macos" | "darwin" | "ios" | "tvos" | "watchos" | "visionos")))
                .then_some(true);
        }
        if !v.punct(start + 1, b'(') || v.closing(start + 1)? != end - 1 {
            return None;
        }
        if v.is_ident(start, "not") {
            return Some(!predicate(v, start + 2, end - 1, true, left)?);
        }
        let any = v.is_ident(start, "any");
        if !any && !v.is_ident(start, "all") {
            return None;
        }
        let mut stop = end - 1;
        if stop > start + 2 && v.punct(stop - 1, b',') {
            stop -= 1;
        }
        let mut term = start + 2;
        let mut i = term;
        let mut positive = false;
        while i <= stop {
            if i == stop || v.punct(i, b',') {
                let proof = predicate(v, term, i, true, left);
                if i == stop && term == start + 2 {
                    return proof;
                }
                if any && proof != Some(true) {
                    return None;
                }
                positive |= proof == Some(true);
                term = i + 1;
            }
            i = v.closing(i).unwrap_or(i) + 1;
        }
        return positive.then_some(true);
    }

    let mut term = start;
    let mut i = start;
    let mut positive = false;
    let mut comparison = None;
    while i < end {
        if v.pair(i, b'|', b'|')
            || v.punct(i, b'^')
            || (v.punct(i, b'|') && !v.is_ident(term, "let"))
        {
            return None;
        }
        if v.pair(i, b'&', b'&') {
            positive |= predicate(v, term, i, false, left) == Some(true);
            term = i + 2;
            i = term;
        } else {
            if v.pair(i, b'=', b'=') || v.pair(i, b'!', b'=') {
                comparison = Some(i);
            }
            i = v.closing(i).unwrap_or(i) + 1;
        }
    }
    if term != start {
        // A false conjunction does not tell us which operand failed.
        return (positive || predicate(v, term, end, false, left) == Some(true)).then_some(true);
    }
    if let Some(op) = comparison {
        let equal = v.punct(op, b'=');
        for (a, b, other, stop) in [(start, op, op + 2, end), (op + 2, end, start, op)] {
            if b == a + 1 && matches!(v.ident(a), Some("true" | "false")) {
                let same = equal == v.is_ident(a, "true");
                return Some(predicate(v, other, stop, false, left)? == same);
            }
        }
        return (platform_pattern(v, start, op) || platform_pattern(v, op + 2, end)).then_some(equal);
    }
    if v.punct(start, b'!') {
        return Some(!predicate(v, start + 1, end, false, left)?);
    }
    if v.punct(start, b'(') && v.closing(start)? == end - 1 {
        return predicate(v, start + 1, end - 1, false, left);
    }
    if v.punct(start + 1, b'!') && v.punct(start + 2, b'(') && v.closing(start + 2)? == end - 1 {
        if v.is_ident(start, "cfg") {
            return predicate(v, start + 3, end - 1, true, left);
        }
        if v.is_ident(start, "matches") {
            let mut comma = start + 3;
            while comma < end - 1 && !v.punct(comma, b',') {
                comma = v.closing(comma).unwrap_or(comma) + 1;
            }
            let stop = if v.punct(end - 2, b',') { end - 2 } else { end - 1 };
            return platform_pattern(v, comma + 1, stop).then_some(true);
        }
        return None;
    }
    if v.is_ident(start, "let") {
        let eq = (start + 1..end).find(|&at| v.punct(at, b'='))?;
        return platform_pattern(v, start + 1, eq).then_some(true);
    }
    // Only the final field or method identifies the predicate. Never inspect
    // another call's arguments or a macro's token tree for platform words.
    let name = if v.punct(end - 1, b')') {
        v.opening(end - 1)?.checked_sub(1)?
    } else {
        end - 1
    };
    if name < start || !(name == start || v.punct(name - 1, b'.') || name >= 2 && v.colons(name - 2)) {
        return None;
    }
    let mut scan = start;
    while scan < name {
        if v.punct(scan, b'(') || v.punct(scan, b'[') || v.punct(scan, b'{') {
            let close = v.closing(scan)?;
            if close >= name {
                return None;
            }
            scan = close + 1;
            continue;
        }
        if v.punct(scan, b'<') {
            if scan < start + 2 || !v.colons(scan - 2) {
                return None;
            }
            let close = scope_track::matching_angle_close(v, scan)?;
            if close >= name {
                return None;
            }
            scan = close + 1;
            continue;
        }
        if matches!(
            v.kind(scan),
            Some(K::P(b'^' | b'+' | b'-' | b'/' | b'%' | b'=' | b'?' | b',' | b';' | b'>'))
        ) {
            return None;
        }
        scan += 1;
    }
    macho(v.path_ident(name)?).then_some(true)
}

fn platform_pattern(v: &View<'_, '_>, mut start: usize, end: usize) -> bool {
    if v.punct(start, b'|') {
        start += 1;
    }
    while start < end {
        while start + 2 < end && v.path_ident(start).is_some() && v.colons(start + 1) {
            start += 3;
        }
        if start >= end || !matches!(v.path_ident(start), Some("MachO" | "Darwin" | "MacOS" | "MacOs" | "Apple")) {
            return false;
        }
        start += 1;
        if start == end {
            return true;
        }
        if !v.punct(start, b'|') {
            return false;
        }
        start += 1;
    }
    false
}

/// Follow fields, calls and projections back to their receiver. Skip call arguments
/// so that e.g. parser.text(symbol) does not itself become a symbol.
fn symbol_receiver(v: &View<'_, '_>, mut end: usize, verbatim: &Map<&str, usize>, resolution: bool) -> bool {
    // A repeated strip_prefix chain can trigger at every projection.
    for _ in 0..256 {
        if end == 0 {
            break;
        }
        let mut at = end - 1;
        if v.punct(at, b'?') {
            end = at;
            continue;
        }
        if let Some(open) = v.opening(at) {
            if v.punct(open, b'[') {
                end = open;
                continue;
            }
            if !v.punct(open, b'(') {
                return false;
            }
            if open > 0 && v.punct(open - 1, b'>') {
                let Some(method) = generic_method(v, open - 1) else { return false };
                end = method + 1;
                continue;
            }
            if open == 0 || v.path_ident(open - 1).is_none() || v.is_ident(open - 1, "return") {
                end = at;
                continue;
            }
            at = open - 1;
        }
        if at > 0 && v.kind(at) == Some(K::Int) && v.punct(at - 1, b'.') {
            end = at - 1;
            continue;
        }
        let Some(name) = v.path_ident(at) else { return false };
        if symbol(name) || verbatim.get(name).is_some_and(|&start| start <= at)
            || (resolution && matches!(name, "s" | "name" | "raw" | "verbatim" | "spelling"))
        {
            return true;
        }
        if at == 0 || !v.punct(at - 1, b'.') {
            return false;
        }
        end = at - 1;
    }
    false
}

fn generic_method(v: &View<'_, '_>, mut at: usize) -> Option<usize> {
    // At most one increment per token before the closing angle.
    let mut depth = 1usize;
    for _ in 0..super::MAX_HEADER_STEPS {
        if at == 0 {
            break;
        }
        at -= 1;
        if v.punct(at, b'<') {
            depth -= 1;
            if depth == 0 {
                return (at >= 3 && v.colons(at - 2)).then(|| at - 3);
            }
        } else if v.punct(at, b'>') && !v.after_pipe(at + 1) && !(at > 0 && v.punct(at - 1, b'-')) {
            depth += 1;
        } else if matches!(v.kind(at), Some(K::P(b';' | b'{'))) {
            break;
        } else {
            at = v.opening(at).unwrap_or(at);
        }
    }
    None
}

fn underscore(lit: &str) -> bool {
    if let Some(raw) = lit.strip_prefix('r') {
        let Some((before, after)) = raw.split_once("\"_\"") else { return false };
        return before == after && before.bytes().all(|b| b == b'#');
    }
    let body = lit.strip_prefix('\'').and_then(|s| s.strip_suffix('\''))
        .or_else(|| lit.strip_prefix('"').and_then(|s| s.strip_suffix('"')));
    let Some(body) = body else { return false };
    if matches!(body, "_" | "\\x5f" | "\\x5F") {
        return true;
    }
    let Some(hex) = body.strip_prefix("\\u{").and_then(|s| s.strip_suffix('}')) else { return false };
    // Rust permits separators only after a digit. Six hex digits fit in u32.
    if hex.is_empty() || hex.starts_with('_') {
        return false;
    }
    let mut value = 0u32;
    for (i, ch) in hex.chars().filter(|&c| c != '_').enumerate() {
        if i == 6 {
            return false;
        }
        let Some(digit) = ch.to_digit(16) else { return false };
        value = (value << 4) | digit;
    }
    char::from_u32(value) == Some('_')
}

impl Context<'_> {
    pub(crate) fn check_at(&self, v: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
        let bits = v.scope.statics | self.bits(i);
        if bits & ALLOW_SYMBOL_STRIP != 0 || i < 2 {
            return;
        }
        let mut open = i + 1;
        if v.colons(open) {
            let Some(close) = scope_track::matching_angle_close(v, open + 2) else { return };
            open = close + 1;
        }
        if !v.punct(open, b'(') {
            return;
        }
        let Some(close) = v.closing(open) else { return };
        let end = close - usize::from(v.punct(close - 1, b','));
        if end <= open + 1 || !underscore(v.str_at(end - 1)) {
            return;
        }
        let path = scope_track::path_start(v, i);
        let target = if path >= 2 && v.colons(path - 2) { path - 2 } else { path };
        let receiver_end = if v.punct(i - 1, b'.') && end == open + 2 {
            i - 1
        } else if target >= 3 && v.after_pipe(target)
            && (path == i || (i >= 3 && v.path_ident(i - 3) == Some("str")))
            && (end == open + 2 || (end == open + 4 && v.is_ident(open + 1, "_") && v.punct(open + 2, b',')))
        {
            let last = target - 3;
            if !v.direct_pipe_input(last) {
                return;
            }
            last + 1
        } else if i >= 3 && v.colons(i - 2) && v.path_ident(i - 3) == Some("str")
            && end >= open + 4 && v.punct(end - 2, b',')
        {
            // str::strip_prefix(receiver, pattern) has the same receiver as a method call.
            end - 2
        } else {
            return;
        };
        if symbol_receiver(v, receiver_end, &self.verbatim, bits & SYMBOL_CONTEXT != 0)
            && !scope_track::is_locally_allowed(v, i, RULE.lint)
        {
            sink.report(v.span(i, i), 0);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::RULE;
    use crate::rules::tests::{FILE, found, none};

    #[test]
    fn pipe_receivers_and_platform_arms() {
        for src in [
            "fn f() { sym |> strip_prefix('_'); }",
            "fn f() { sym.as_str() |> str::strip_prefix(_, '_'); }",
            "fn f() { fmt.match { Elf => sym |> str::strip_prefix('_'), _ => None } }",
        ] {
            assert_eq!(found(RULE.rule, src, FILE), [("unchecked-symbol-underscore-strip", "strip_prefix")], "{src}");
        }
        none(RULE.rule, &[
            "fn f() { other |> str::strip_prefix('_'); }",
            "fn f() { sym |> other::strip_prefix('_'); }",
            "fn f() { fmt.match { MachO => sym |> str::strip_prefix('_'), _ => None } }",
        ]);
    }

    #[test]
    fn unicode_underscore_escapes() {
        for text in [
            "fn f() { sym.strip_prefix('\\u{05f}'); }",
            "fn f() { sym.strip_prefix('\\u{005F}'); }",
            "fn f() { sym.strip_prefix(\"\\u{00005f}\"); }",
            "fn f() { sym.strip_prefix('\\u{0_0__5_F_}'); }",
        ] {
            assert_eq!(found(RULE.rule, text, FILE), [("unchecked-symbol-underscore-strip", "strip_prefix")], "{text}");
        }
        none(RULE.rule, &[
            "fn f() { sym.strip_prefix('\\u{005e}'); }",
            "fn f() { sym.strip_prefix(r\"\\u{005F}\"); }",
        ]);
        for lit in ["'\\u{_5f}'", "'\\u{000005f}'", "'\\u{110000}'", "'\\u{5g}'"] {
            assert!(!super::underscore(lit), "{lit}");
        }
    }

    #[test]
    fn symbol_names_and_resolution_helpers() {
        for (text, method) in [
            ("fn lookup_name(name: &str) -> &str { if let Some(verbatim) = name.strip_prefix('\\x01') { return verbatim.strip_prefix('_').unwrap_or(verbatim); } name }", "strip_prefix"),
            ("fn f() { let x = name.strip_prefix('\\x01')?; x.trim_start_matches('_'); }", "trim_start_matches"),
            ("fn strip_leading_underscore() { sym.strip_prefix('_'); }", "strip_prefix"),
            ("fn f() { sym.as_ref::<str>().strip_prefix('\\x5f'); }", "strip_prefix"),
            ("fn f() { str::strip_prefix(&sym, '_',); }", "strip_prefix"),
            ("fn f() { core::primitive::str::trim_start_matches::<char>(symbol.as_str(), '_'); }", "trim_start_matches"),
            ("fn f() { (*sym).strip_prefix::<char>(\n'_',); }", "strip_prefix"),
            ("fn f() { sym.trim_start_matches::<&str>(\"\\u{5F}\"); }", "trim_start_matches"),
            ("fn f() { symbols[i].0.strip_prefix(\"\\x5f\"); }", "strip_prefix"),
            ("fn f() { sym.strip_prefix(r\"_\"); }", "strip_prefix"),
            ("fn f() { sym.strip_prefix(r#\"_\"#); }", "strip_prefix"),
            ("fn f() { if label == \"macos\" { sym.strip_prefix('_'); } }", "strip_prefix"),
            ("fn f() { if is_macho || is_elf { sym.strip_prefix('_'); } }", "strip_prefix"),
            ("fn f() { if enabled ^ target.is_macho() { sym.strip_prefix('_'); } }", "strip_prefix"),
            ("fn f() { if !is_macho && enabled {} else { sym.strip_prefix('_'); } }", "strip_prefix"),
            ("fn f() { if is_macho == false { sym.strip_prefix('_'); } }", "strip_prefix"),
            ("fn f() { if sym.strip_prefix('_').is_some() && is_macho { sym.trim_start_matches('_'); } }", "strip_prefix"),
            ("fn f() { match fmt { Elf | MachO => sym.strip_prefix('_'), Other => None } }", "strip_prefix"),
            ("fn f() { stringify!(MachO => value); sym.strip_prefix('_'); }", "strip_prefix"),
            ("#[cfg(any(target_os = \"macos\", target_os = \"linux\"))] fn f() { sym.strip_prefix('_'); }", "strip_prefix"),
            ("fn f() { symbol.strip_prefix('_'); }", "strip_prefix"),
            ("fn f() { obj.raw_sym.as_str().strip_prefix(\"_\"); }", "strip_prefix"),
            ("fn f() { lib.extern_name(id)?.trim_start_matches('_'); }", "trim_start_matches"),
            ("fn f() { (get_link_name()).trim_start_matches(\"_\",); }", "trim_start_matches"),
            ("fn resolve_symbol() { s.strip_prefix('_'); }", "strip_prefix"),
            ("fn lookup_dlsym() { name.strip_prefix('_'); }", "strip_prefix"),
            ("fn f() { dlsym(handle, name.strip_prefix('_')); }", "strip_prefix"),
            ("fn f() { if is_macho { sym.trim_start_matches('_'); } else { sym.strip_prefix('_'); } }", "strip_prefix"),
            ("fn f() { if !is_macho { sym.strip_prefix('_'); } }", "strip_prefix"),
            ("#[cfg(not(target_os = \"macos\"))] fn f() { sym.strip_prefix('_'); }", "strip_prefix"),
            ("fn f() { if format != ObjectFormat::MachO { sym.strip_prefix('_'); } }", "strip_prefix"),
            ("fn f() { #[allow(blaze::unchecked_symbol_underscore_strip)] let x = sym.trim_start_matches('_'); sym.strip_prefix('_'); }", "strip_prefix"),
        ] {
            assert_eq!(found(RULE.rule, text, FILE), [("unchecked-symbol-underscore-strip", method)], "{text}");
        }
        for name in ["fn_name", "func_name", "export_name", "import_name", "c_name", "abi_name", "mangled"] {
            assert!(super::symbol(name), "{name}");
        }
    }

    #[test]
    fn unrelated_text_and_gated_operations() {
        none(RULE.rule, &[
            "fn parse() { s.strip_prefix('_'); identifier.trim_start_matches(\"_\"); }",
            "fn parse_symbol() { s.strip_prefix('_'); }",
            "fn f() { parser.text(symbol).strip_prefix('_'); symbolic.strip_prefix('_'); }",
            "fn f() { sym.strip_prefix(\"__\"); sym.strip_prefix(prefix); sym.trim_end_matches('_'); }",
            "fn f() { str::strip_prefix(line, '_'); other::strip_prefix(sym, '_'); }",
            "fn f() { if is_macho { str::strip_prefix(sym, '_'); } }",
            "fn f() { sym.strip_prefix::<char>('a'); other.trim_start_matches::<char>('_'); }",
            "fn strip_macho_symbol() { symbol.strip_prefix('_'); }",
            "fn darwin_lookup() { fn_name.strip_prefix('_'); }",
            "fn resolve_symbol() { line.strip_prefix('_'); path.strip_prefix('_'); tag.strip_prefix('_'); prefix.strip_prefix('_'); flag.strip_prefix('_'); }",
            "fn f() { if !is_macho { return None; } sym.strip_prefix('_'); }",
            "fn f() { loop { if false == is_macho { break; } sym.strip_prefix('_'); } }",
            "fn f() { loop { if fmt != Format::MachO { continue; } sym.strip_prefix('_'); } }",
            "fn f() { if !!target.is_mach_o() { sym.strip_prefix('_'); } }",
            "fn f() { if target.is_apple { sym.strip_prefix('_'); } }",
            "fn f() { if is_macho == false {} else { sym.strip_prefix('_'); } }",
            "fn f() { match fmt { MachO if enabled => if ready { sym.strip_prefix('_') } else { sym.strip_prefix('_') }, Elf => None } }",
            "#[cfg(any(target_os = \"macos\", target_os = \"ios\"))] fn f() { sym.strip_prefix('_'); }",
            "#[cfg(not(not(target_vendor = \"apple\")))] fn f() { sym.strip_prefix('_'); }",
            "fn f() { if let Some(x) = name.strip_prefix('\\x01') {} x.strip_prefix('_'); }",
            "#[cfg(target_os = \"macos\")] fn f() { sym.strip_prefix('_'); }",
            "#[cfg(all(not(mblaze), target_os = \"macos\"))] fn f() { sym.strip_prefix('_'); }",
            "fn f() { if is_macho && !disabled { sym.strip_prefix('_'); } }",
            "fn f() { if !is_macho { return; } else { sym.strip_prefix('_'); } }",
            "fn f() { if cfg!(target_os = \"macos\") { sym.strip_prefix('_'); } }",
            "fn f() { if format == ObjectFormat::MachO { sym.strip_prefix('_'); } }",
            "fn f() { match fmt { ObjectFormat::MachO => sym.strip_prefix('_'), Elf => None } }",
            "fn f() { stringify!(sym.strip_prefix('_')); /* sym.strip_prefix('_') */ }",
            "#[test] fn f() { sym.strip_prefix('_'); }",
            "#[cfg(test)] mod tests { fn f() { sym.strip_prefix('_'); } }",
            "#[allow(blaze::unchecked_symbol_underscore_strip)] fn f() { sym.strip_prefix('_'); }",
            "fn f() { #[expect(blaze::unchecked_symbol_underscore_strip)] let x = sym.strip_prefix('_'); }",
            "#![allow(blaze::unchecked_symbol_underscore_strip)] fn f() { sym.strip_prefix('_'); }",
            "mod m { #![expect(blaze::unchecked_symbol_underscore_strip)] fn f() { sym.strip_prefix('_'); } }",
        ]);
    }
}
