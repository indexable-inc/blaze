//! Error construction and inline payload costs. The untyped walk can see
//! method spelling and written types, but cannot prove a receiver is Option
//! or that moving evaluation into a closure preserves effects. Advice only.

use core::cell::Cell;

use blaze_own::Alloc;
use blaze_own::cap::{BTreeMap, Vec};

use crate::engine::{Cand, K, Plan};
use crate::loop_tokens::parse_uint_lit;
use crate::rules::{self, View};
use crate::rules::scope_track::{is_locally_allowed, matching_angle_close};
use crate::sequences::{W_ENUM, W_STRUCT};
use crate::{Cost, LintError, Rule, RuleSet, Scope, Template};

const MAX_TYPE_DEPTH: usize = 64;
const PAYLOAD_LIMIT: u64 = 64;
// Text keys carry no target layout. Charge only the common lower bound
// across 32- and 64-bit targets, independently of the host running lint.
const WORD_BYTES: u64 = 4;

pub(crate) fn record_cost(set: &RuleSet, scope: Scope, cost: &mut Cost) {
    rules::record_cost(set, scope, cost);
    for rule in [Rule::EagerOkOrConstruct, Rule::LargeResultErr] {
        if set.runs(rule) {
            cost.add(rule);
        }
    }
}

pub(crate) struct Stream<'u> {
    modules: Option<rules::Stream<'u>>,
    scopes: Vec<usize>,
    definitions: Definitions<'u>,
    errors: Vec<(usize, usize)>,
    macro_end: usize,
}

impl<'u> Stream<'u> {
    pub(crate) const fn enabled(set: &RuleSet) -> bool {
        rules::Stream::enabled(set) || set.runs(Rule::EagerOkOrConstruct) || set.runs(Rule::LargeResultErr)
    }

    pub(crate) fn new(saw: u64, active: Option<&RuleSet>) -> Self using alloc: Alloc<'_> {
        Self {
            // A result-only walk needs no module finding buckets.
            modules: if active.is_some_and(rules::Stream::enabled) { Some(rules::Stream::new(saw)) } else { None },
            scopes: Vec::new(),
            definitions: BTreeMap::new(),
            errors: Vec::new(),
            macro_end: 0,
        }
    }

    pub(crate) fn symbol_bits(&self, i: usize) -> u16 {
        self.modules.as_ref().map_or(0, |modules| modules.symbols.bits(i))
    }

    /// Share the token stream's distinction between quoted and evaluated macro arguments.
    pub(crate) fn quoted_until(&self) -> usize {
        self.modules.as_ref().map_or(0, |modules| modules.quoted_until)
    }

    pub(crate) fn token(
        &mut self, set: &RuleSet, v: &View<'u, '_>, cands: &mut Vec<Cand>, i: usize, in_use: bool,
    ) -> Result<(), LintError> using alloc: Alloc<'_> {
        if let Some(modules) = &mut self.modules {
            modules.token(set, v, cands, i, in_use)?;
        }
        if !set.runs(Rule::LargeResultErr) && !set.runs(Rule::EagerOkOrConstruct) {
            return Ok(());
        }
        let Some(t) = v.tok(i) else { return Ok(()) };
        // Macro input is a token tree, not necessarily Rust expressions or declarations.
        if i >= self.macro_end && t.k == K::P(b'!') && i > 0 && v.path_ident(i - 1).is_some()
            && !matches!(v.ident(i - 1), Some("if" | "while" | "return" | "match" | "break" | "in"))
        {
            let open = i + 1 + usize::from(v.is_ident(i - 1, "macro_rules"));
            if matches!(v.kind(open), Some(K::P(b'(' | b'[' | b'{'))) {
                self.macro_end = v.closing(open).map_or(v.len(), |close| close + 1);
            }
        }
        if i >= self.macro_end && !t.in_attr() {
            if set.runs(Rule::EagerOkOrConstruct) && !t.in_comptime() && v.path_ident(i) == Some("ok_or") {
                let piped = v.after_pipe(i) || (i >= 3 && v.colons(i - 2)
                    && v.is_ident(i - 3, "Option") && crate::rules::scope_track::piped_path(v, i - 3));
                if (t.after_dot() || piped) && eager_argument(v, i + 1, piped) {
                    report(v, cands, i, Template::EagerOkOrConstruct)?;
                }
            }
            if set.runs(Rule::LargeResultErr) {
                if t.k == K::P(b'{') {
                    self.scopes.try_push(i + 1)?;
                } else if t.k == K::P(b'}') {
                    let _ = self.scopes.pop();
                } else if t.k == K::Ident && matches!(t.word(), W_ENUM | W_STRUCT) {
                    let scope = self.scopes.last().copied().unwrap_or(0);
                    if let Some(name) = v.path_ident(i + 1) {
                        let key = (scope, name);
                        if let Some(def) = self.definitions.get(&key) {
                            // Duplicate names (e.g. cfg alternatives) cannot be resolved reliably.
                            def.set(Definition::Unknown);
                        } else {
                            let _previous = self.definitions.try_insert(key, Cell::new(Definition::At(i)))?;
                        }
                        if t.word() == W_ENUM && error_name(name) {
                            self.errors.try_push((scope, i))?;
                        }
                    }
                }
            }
        }
        // All forward declarations are visible at the last token. Never look
        // through child holes, which would make the item's cache key unsound.
        if i + 1 == v.len() {
            for &(scope, at) in self.errors.iter() {
                let layout = Layout { v, scope, definitions: &self.definitions };
                if layout.definition(at, MAX_TYPE_DEPTH).is_ok_and(|payload| {
                    payload.bytes > PAYLOAD_LIMIT || payload.errors >= 2 || payload.opaque_cause
                }) {
                    report(v, cands, at + 1, Template::LargeResultErr)?;
                }
            }
        }
        Ok(())
    }

    pub(crate) fn finish(self, cands: &mut Vec<Cand>) -> Result<(), LintError> using alloc: Alloc<'_> {
        self.scopes.free();
        self.definitions.free();
        self.errors.free();
        if let Some(modules) = self.modules {
            modules.finish(cands)?;
        }
        Ok(())
    }
}

fn report(
    v: &View<'_, '_>, cands: &mut Vec<Cand>, at: usize, template: Template,
) -> Result<(), LintError> using alloc: Alloc<'_> {
    if !template.rule().lint().is_some_and(|name| is_locally_allowed(v, at, name)) {
        cands.try_push(Cand { template, range: v.span(at, at), arg: None, plan: Plan::None })?;
    }
    Ok(())
}

// Accept only a complete path/receiver followed by construction. In particular
// a trailing pair of parentheses alone could belong to a closure or tuple.
fn eager_argument(v: &View<'_, '_>, mut open: usize, piped: bool) -> bool {
    if v.colons(open) {
        let Some(close) = matching_angle_close(v, open + 2) else { return false };
        open = close + 1;
    }
    if !v.punct(open, b'(') {
        return false;
    }
    let Some(mut end) = v.closing(open) else { return false };
    let mut at = open + 1;
    if piped && v.is_ident(at, "_") && v.punct(at + 1, b',') {
        at += 2;
    }
    if at < end && v.punct(end - 1, b',') {
        end -= 1;
    }
    while at < end {
        if !v.punct(at, b'[') && v.closing(at) == Some(end - 1) {
            at += 1;
            end -= 1;
        } else if end - at >= 3 && v.is_ident(end - 2, "as") && v.is_ident(end - 1, "_") {
            end -= 2;
        } else {
            break;
        }
    }
    if at >= end {
        return false;
    }
    if v.colons(at) {
        at += 2;
    }
    if matches!(v.ident(at), Some("if" | "match" | "loop" | "async" | "unsafe" | "const" | "comptime" | "return" | "move")) {
        return false;
    }
    if v.path_ident(at).is_some() || matches!(v.kind(at), Some(K::Lit | K::Int | K::Float)) {
        at += 1;
    } else if let Some(close) = v.closing(at) {
        at = close + 1;
    } else {
        return false;
    }
    while at < end {
        if v.colons(at) && v.punct(at + 2, b'<') {
            let Some(close) = matching_angle_close(v, at + 2) else { return false };
            at = close + 1;
        } else if v.pair(at, b'|', b'>') {
            at += 2;
            if v.is_ident(at, "match") {
                return false;
            }
            let Some((_, after)) = crate::rules::path_end(v, at) else { return false };
            if after == end {
                return true;
            }
            at = after;
        } else if v.colons(at) || v.punct(at, b'.') {
            if v.punct(at, b'.') && v.is_ident(at + 1, "match") {
                return false;
            }
            at += if v.colons(at) { 2 } else { 1 };
            if v.path_ident(at).is_none() && v.kind(at) != Some(K::Int) {
                return false;
            }
            at += 1;
        } else if v.punct(at, b'!') {
            return v.closing(at + 1) == Some(end - 1);
        } else if let Some(close) = v.closing(at) {
            if close == end - 1 {
                return v.punct(at, b'(') || (v.punct(at, b'{') && close > at + 1);
            }
            at = close + 1;
        } else {
            return false;
        }
    }
    false
}

fn error_name(name: &str) -> bool {
    name.starts_with(char::is_uppercase) && (name.contains("Error") || name.ends_with("Err"))
}

// Count payload bytes only. Padding and enum tags are deliberately omitted
// so a 64-byte payload stays at the warning threshold. Alternatives share
// storage (max), but the structural nesting check counts fields across arms.
#[derive(Clone, Copy, Default)]
struct Payload {
    bytes: u64,
    errors: u64,
    opaque_cause: bool,
    // Longest path of type visits, including visits served by the cache.
    used_depth: usize,
}

impl Payload {
    fn plain(bytes: u64) -> Self {
        Self { bytes, ..Self::default() }
    }
}

#[derive(Clone, Copy)]
enum Definition {
    At(usize),
    Measured { bytes: u64, depth: usize },
    Measuring,
    Unknown,
}

// Neither a depth limit nor a recursive cycle proves a zero-byte layout.
struct Incomplete;
type Measurement = Result<Payload, Incomplete>;

// Only the cached measurement changes during recursion. Keep the index
// immutable so a recursive lookup cannot invalidate the current entry.
type Definitions<'u> = BTreeMap<(usize, &'u str), Cell<Definition>>;

struct Layout<'a, 'u, 't> {
    v: &'a View<'u, 't>,
    scope: usize,
    definitions: &'a Definitions<'u>,
}

// Skip one group. A malformed angle list must not restart the same
// failed search at every '<' that follows.
fn next(v: &View<'_, '_>, at: usize) -> usize {
    if v.punct(at, b'<') {
        return matching_angle_close(v, at).map_or(v.len(), |close| close + 1);
    }
    v.closing(at).unwrap_or(at) + 1
}

fn separator(v: &View<'_, '_>, at: usize, end: usize, ch: u8) -> usize {
    crate::rules::thread_bound_cache::field_separator(v, at, end, ch).unwrap_or(end)
}

impl<'u> Layout<'_, 'u, '_> {
    fn definition(&self, at: usize, depth: usize) -> Measurement {
        let v = self.v;
        let mut open = at + 2;
        if let Some(close) = matching_angle_close(v, open) {
            open = close + 1;
        }
        if v.is_ident(open, "where") {
            while open < v.len() && !v.punct(open, b'{') && !v.punct(open, b';') {
                open = next(v, open);
            }
        }
        let Some(end) = v.closing(open) else { return Ok(Payload::default()) };
        if v.is_ident(at, "struct") {
            return self.fields(open, end, depth);
        }
        let mut result = Payload::default();
        let mut i = open + 1;
        while i < end {
            if v.punct(i, b'#') {
                i = next(v, i + 1);
                continue;
            }
            if let Some(close) = v.closing(i + 1) {
                let variant = self.fields(i + 1, close, depth)?;
                result.bytes = result.bytes.max(variant.bytes);
                result.used_depth = result.used_depth.max(variant.used_depth);
                result.errors = result.errors.saturating_add(variant.errors);
                result.opaque_cause |= variant.opaque_cause;
            }
            i = separator(v, i, end, b',') + 1;
        }
        Ok(result)
    }

    fn fields(&self, open: usize, end: usize, depth: usize) -> Measurement {
        let v = self.v;
        let mut total = Payload::default();
        let mut i = open + 1;
        while i < end {
            let stop = separator(v, i, end, b',');
            while i < stop && v.punct(i, b'#') {
                i = next(v, i + 1);
            }
            if v.is_ident(i, "pub") {
                i += 1;
                if v.punct(i, b'(') && matches!(v.ident(i + 1), Some("crate" | "super" | "self" | "in")) {
                    i = next(v, i);
                }
            }
            let cause = v.punct(open, b'{') && v.is_ident(i, "error");
            if v.punct(open, b'{') {
                i = separator(v, i, stop, b':') + 1;
            }
            match self.ty(i, stop, depth, cause) {
                Ok(field) => {
                    total.bytes = total.bytes.saturating_add(field.bytes);
                    total.used_depth = total.used_depth.max(field.used_depth);
                    total.errors = total.errors.saturating_add(field.errors);
                    total.opaque_cause |= field.opaque_cause;
                }
                // Only the uncached diagnostic root can use a partial lower
                // bound. Its other fields may independently prove a warning.
                Err(Incomplete) if depth == MAX_TYPE_DEPTH => {}
                Err(limit) => return Err(limit),
            }
            i = stop + 1;
        }
        Ok(total)
    }

    fn ty(&self, i: usize, end: usize, depth: usize, cause: bool) -> Measurement {
        if i >= end {
            return Ok(Payload::default());
        }
        let remaining = depth.checked_sub(1).ok_or(Incomplete)?;
        let mut payload = self.ty_inner(i, end, remaining, cause)?;
        payload.used_depth += 1;
        Ok(payload)
    }

    fn ty_inner(&self, mut i: usize, end: usize, depth: usize, cause: bool) -> Measurement {
        let v = self.v;
        if v.punct(i, b'&') || v.punct(i, b'*') {
            i += 1;
            i += usize::from(v.kind(i) == Some(K::Life));
            i += usize::from(matches!(v.ident(i), Some("mut" | "const" | "uniq")));
            return Ok(pointer(v, i, end));
        }
        if v.punct(i, b'(') && v.closing(i) == Some(end - 1) {
            return self.fields(i, end - 1, depth);
        }
        if v.punct(i, b'[') && v.closing(i) == Some(end - 1) {
            let semi = separator(v, i + 1, end - 1, b';');
            if end - semi != 3 {
                return Ok(Payload::default());
            }
            let count = parse_uint_lit(v.str_at(semi + 1)).unwrap_or(0);
            let element = self.ty(i + 1, semi, depth, cause)?;
            return Ok(Payload {
                bytes: element.bytes.saturating_mul(count),
                errors: element.errors.saturating_mul(count),
                opaque_cause: count != 0 && element.opaque_cause,
                used_depth: element.used_depth,
            });
        }
        let start = i;
        if v.colons(i) {
            i += 2;
        }
        while i + 2 < end && v.colons(i + 1) {
            i += 3;
        }
        if i >= end {
            return Ok(Payload::default());
        }
        let Some(name) = v.path_ident(i) else { return Ok(Payload::default()) };
        let generic = v.punct(i + 1, b'<') && v.punct(end - 1, b'>');
        if generic && matches!(name, "Box" | "Arc" | "Rc" | "NonNull") {
            return Ok(pointer(v, i + 2, end - 1));
        }
        if generic && name == "Option" {
            // Assume a niche rather than charging a speculative extra tag.
            return self.ty(i + 2, end - 1, depth, cause);
        }
        let errors = u64::from(error_name(name));
        if start == i {
            let key = (self.scope, name);
            if let Some(def) = self.definitions.get(&key) {
                let (bytes, used_depth) = match def.get() {
                    Definition::Unknown => (0, 0),
                    Definition::Measuring => return Err(Incomplete),
                    Definition::Measured { bytes, depth: required } => {
                        if depth < required {
                            return Err(Incomplete);
                        }
                        (bytes, required)
                    }
                    Definition::At(at) => {
                        // Restore the declaration on failure at every level,
                        // so a shallower use gets its full budget.
                        def.set(Definition::Measuring);
                        match self.definition(at, depth) {
                            Ok(payload) => {
                                def.set(Definition::Measured { bytes: payload.bytes, depth: payload.used_depth });
                                (payload.bytes, payload.used_depth)
                            }
                            Err(limit) => {
                                def.set(Definition::At(at));
                                return Err(limit);
                            }
                        }
                    }
                };
                return Ok(Payload { bytes, errors, opaque_cause: false, used_depth });
            }
        }
        let bytes = match name {
            "bool" | "u8" | "i8" | "NonZeroU8" | "NonZeroI8" => 1,
            "u16" | "i16" | "NonZeroU16" | "NonZeroI16" => 2,
            "u32" | "i32" | "f32" | "char" | "NonZeroU32" | "NonZeroI32" => 4,
            "u64" | "i64" | "f64" | "NonZeroU64" | "NonZeroI64" => 8,
            "usize" | "isize" | "NonZeroUsize" | "NonZeroIsize" => WORD_BYTES,
            "u128" | "i128" | "NonZeroU128" | "NonZeroI128" => 16,
            "String" | "Vec" | "PathBuf" => 3 * WORD_BYTES,
            // Reserve six words for an unresolved error, none for unrelated unknowns.
            other => if error_name(other) { 6 * WORD_BYTES } else { 0 },
        };
        // A named inline cause may dominate the enum even when the item's
        // tokens do not include the definition needed to measure it.
        Ok(Payload { bytes, errors, opaque_cause: cause && errors != 0, used_depth: 0 })
    }
}

fn pointer(v: &View<'_, '_>, i: usize, end: usize) -> Payload {
    let slice = v.punct(i, b'[') && separator(v, i + 1, end - 1, b';') == end - 1;
    Payload::plain(if slice || matches!(v.ident(i), Some("str" | "dyn")) { 2 * WORD_BYTES } else { WORD_BYTES })
}

#[cfg(test)]
#[test]
fn eager_errors_distinguish_pipe_calls_from_match_arms() {
    use crate::rules::tests::{FILE, found};
    let rule = Rule::EagerOkOrConstruct;
    let scope = FILE.in_blaze_edition();
    for text in [
        "fn f() { x |> ok_or(make_error()) }",
        "fn f() { x |> Option::ok_or(_, Error::Bad(1)) }",
        "fn f() { x.ok_or(code |> Error::Bad) }",
    ] {
        let hits = found(rule, text, scope);
        assert_eq!(hits.len(), 1, "{text}");
        assert_eq!(hits.first().map(|hit| hit.1), Some("ok_or"));
    }
    for text in [
        "fn f() { x |> ok_or(Error::Empty) }",
        "fn f() { x.ok_or(code.match { _ => E::A }) }",
        "fn f() { x.ok_or(code |> match { _ => E::A }) }",
        "fn f() { x.ok_or(comptime { E::A }) }",
        "fn f() { comptime { x |> ok_or(make_error()) } }",
        "comptime fn make() -> type { x.ok_or(make_error()); T }",
    ] {
        assert!(found(rule, text, scope).is_empty());
    }
}

#[cfg(test)]
#[test]
fn malformed_angles_stop_at_the_field_boundary() {
    use crate::rules::tests::{FILE, found};
    let rule = Rule::LargeResultErr;
    assert!(found(rule, "enum SmallError { A(Foo<<<<<<) }", FILE).is_empty());
    let src = "#[blaze::reflect] enum BigError { A(Pair<fn() -> T, U>, [u8; 65]) }";
    assert_eq!(found(rule, src, FILE).len(), 1);
}

#[cfg(test)]
#[test]
fn cached_layouts_respect_depth_in_either_declaration_order() {
    use core::fmt::Write;
    use crate::rules::tests::{FILE, found};
    let shallow = "enum ShallowErr { A(Outer) } ";
    for (before, after) in [(shallow, ""), ("", shallow)] {
        // Outer -> Big -> array -> u8 takes four visits. Try one short and an exact fit.
        for remaining in [3, 4] {
            let mut text = blaze_own::FixedString::<1024>::new();
            assert!(text.write_str("struct Big([u8; 65]); struct Outer(Big); ").is_ok());
            assert!(text.write_str(before).is_ok());
            assert!(text.write_str("enum DeepErr { A(").is_ok());
            for _ in remaining..MAX_TYPE_DEPTH {
                assert!(text.write_str("Option<").is_ok());
            }
            assert!(text.write_str("Outer").is_ok());
            for _ in remaining..MAX_TYPE_DEPTH {
                assert!(text.write_str(">").is_ok());
            }
            assert!(text.write_str(") } ").is_ok());
            assert!(text.write_str(after).is_ok());
            let hits = found(Rule::LargeResultErr, &text, FILE);
            assert_eq!(hits.len(), 1 + usize::from(remaining == 4));
            assert!(hits.iter().any(|hit| hit.1 == "ShallowErr"));
            assert_eq!(hits.iter().any(|hit| hit.1 == "DeepErr"), remaining == 4);
        }
    }
}

#[cfg(test)]
#[test]
fn word_costs_use_the_smallest_supported_layout() {
    use crate::rules::tests::{FILE, found};
    let rule = Rule::LargeResultErr;
    assert!(found(rule, "enum ReadErr { A([usize; 9]), B([&str; 8]), C([Box<u8>; 16]) }", FILE).is_empty());
    assert_eq!(found(rule, "enum ReadErr { A([usize; 17]) }", FILE).len(), 1);
}
