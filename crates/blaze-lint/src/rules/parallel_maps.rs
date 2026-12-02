//! `parallel-same-key-maps` (`blaze::parallel_same_key_maps`): detects structs or functions
//! holding/taking `>= 3` map/set fields or parameters (`ByHash`, `HashMap`, `BTreeMap`,
//! `UnmanagedMap`, `FrameMap`, `HashSet`, `UnmanagedSet`, `FrameSet`) that share the exact same
//! normalized key type (e.g. `[u8; 32]`, `ItemKey`, `SymbolId`).
//!
//! Parallel hash tables keyed by the same key multiply hash probes, cache misses, allocator
//! bookkeeping, and invariant drift. Consolidate into 1 `UnmanagedMap<'id, K, u32>` index +
//! 1 `UnmanagedSoa<'id, Cols>` (and `bstd::packed_flags!` for boolean sets).
//!
//! Also exports the shared zero-alloc struct-field scanning and type-normalization helpers used by
//! `rules/parallel_buckets.rs` (one concept, one home).
//!
//! Exempt in test code (`TestBits::ANY`).

use blaze_hash::fnv::{FNV64_OFFSET, Fnv1a64};

use crate::engine::K;
use crate::rules::{Kind, Module, Sink, View};
use crate::{Rule, Span, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::ParallelSameKeyMaps,
    template: Template::ParallelSameKeyMaps,
    name: "parallel-same-key-maps",
    lint: "parallel_same_key_maps",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[
        Kind {
            name: "struct-fields",
            message: "3 or more map/set fields share the same key type: consolidate into 1 `UnmanagedMap<'id, K, u32>` index + 1 `UnmanagedSoa<'id, Cols>` (and `bstd::packed_flags!` for boolean sets)",
        },
        Kind {
            name: "fn-params",
            message: "3 or more map/set parameters share the same key type: consolidate into 1 `UnmanagedMap<'id, K, u32>` index + 1 `UnmanagedSoa<'id, Cols>` (and `bstd::packed_flags!` for boolean sets)",
        },
    ],
    check,
};

const STRUCT_FIELDS: u8 = 0;
const FN_PARAMS: u8 = 1;

/// Minimum number of same-key maps/sets (or same-element buckets) before flagging.
pub(crate) const MIN_PARALLEL: usize = 3;

/// Maximum entries tracked per struct or function parameter list (stack-allocated, zero heap).
pub(crate) const MAX_ENTRIES: usize = 64;

/// Maximum wrapper unwrapping depth (e.g. `Option<RefCell<Box<ByHash<...>>>>`).
const MAX_WRAPPER_DEPTH: usize = 4;

const MAP_SET_TYPES: &[&str] = &[
    "ByHash",
    "HashMap",
    "BTreeMap",
    "UnmanagedMap",
    "FrameMap",
    "HashSet",
    "UnmanagedSet",
    "FrameSet",
];

const TRANSPARENT_WRAPPERS: &[&str] = &[
    "Option",
    "RefCell",
    "Cell",
    "OnceCell",
    "OnceLock",
    "Box",
    "Arc",
    "Rc",
    "Mutex",
    "RwLock",
    "RankedLock",
    "MaybeUninit",
    "ManuallyDrop",
    "Pin",
    "CachePadded",
];

/// Fused single-pass entry point called on `struct` when `SAW_MAP_SET` is set.
#[inline]
pub(crate) fn check_struct_at(view: &View<'_>, sink: &mut Sink<'_, '_>, i: usize) -> Option<usize> {
    let (span, open, close, braced) = scan_struct_header(view, i)?;
    let mut collector = TypeGroupCollector::new();
    for_each_struct_field_type(view, open, close, braced, |ty_from, ty_to| {
        if let Some(key) = extract_container_first_type_arg(view, ty_from, ty_to, MAP_SET_TYPES) {
            collector.push(view, key.0, key.1);
        }
    });
    if collector.has_parallel_group(view, MIN_PARALLEL) {
        sink.report(span, STRUCT_FIELDS);
    }
    Some(close + 1)
}

/// Fused single-pass entry point called on `fn` when `SAW_MAP_SET` is set.
#[inline]
pub(crate) fn check_fn_at(view: &View<'_>, sink: &mut Sink<'_, '_>, i: usize) -> Option<usize> {
    let (span, open, close) = scan_fn_params_header(view, i)?;
    let mut collector = TypeGroupCollector::new();
    for_each_fn_param_type(view, open, close, |ty_from, ty_to| {
        if let Some(key) = extract_container_first_type_arg(view, ty_from, ty_to, MAP_SET_TYPES) {
            collector.push(view, key.0, key.1);
        }
    });
    if collector.has_parallel_group(view, MIN_PARALLEL) {
        sink.report(span, FN_PARAMS);
    }
    Some(close + 1)
}

fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    let n = view.len();
    let mut i = 0;
    // Bounded: each turn advances `i` strictly forward.
    while i < n {
        if let Some(word) = view.ident(i) {
            match word {
                "struct" => {
                    if let Some((span, open, close, braced)) = scan_struct_header(view, i) {
                        let mut collector = TypeGroupCollector::new();
                        for_each_struct_field_type(view, open, close, braced, |ty_from, ty_to| {
                            if let Some(key) = extract_container_first_type_arg(view, ty_from, ty_to, MAP_SET_TYPES) {
                                collector.push(view, key.0, key.1);
                            }
                        });
                        if collector.has_parallel_group(view, MIN_PARALLEL) {
                            sink.report(span, STRUCT_FIELDS);
                        }
                        i = close + 1;
                        continue;
                    }
                }
                "fn" => {
                    if let Some((span, open, close)) = scan_fn_params_header(view, i) {
                        let mut collector = TypeGroupCollector::new();
                        for_each_fn_param_type(view, open, close, |ty_from, ty_to| {
                            if let Some(key) = extract_container_first_type_arg(view, ty_from, ty_to, MAP_SET_TYPES) {
                                collector.push(view, key.0, key.1);
                            }
                        });
                        if collector.has_parallel_group(view, MIN_PARALLEL) {
                            sink.report(span, FN_PARAMS);
                        }
                        i = close + 1;
                        continue;
                    }
                }
                _ => {}
            }
        }
        i += 1;
    }
}

/// Scans a `struct Name<...> ... { ... }` or tuple `struct Name<...>(...)` starting at `struct_kw`.
/// Returns `(span_of_struct_and_name, open_delim, close_delim, is_braced)`.
pub(crate) fn scan_struct_header(view: &View<'_>, struct_kw: usize) -> Option<(Span, usize, usize, bool)> {
    let name_at = struct_kw + 1;
    view.ident(name_at)?;
    let n = view.len();
    let mut k = name_at + 1;
    // Skip optional `<...>` generics.
    if k < n && view.punct(k, b'<') {
        k = skip_angle_group(view, k, n)?;
    }
    // Bounded: moves `k` forward until `{`, `(`, or `;`.
    while k < n {
        if view.punct(k, b'{') {
            let close = view.closing(k)?;
            return Some((view.span(struct_kw, name_at), k, close, true));
        }
        if view.punct(k, b'(') {
            let close = view.closing(k)?;
            return Some((view.span(struct_kw, name_at), k, close, false));
        }
        if view.punct(k, b';') {
            return None;
        }
        if view.punct(k, b'<') {
            k = skip_angle_group(view, k, n)?;
            continue;
        }
        if view.punct(k, b'[') {
            k = view.closing(k)? + 1;
            continue;
        }
        k += 1;
    }
    None
}

/// Scans a `fn name<...>(...)` declaration starting at `fn_kw`.
/// Ignores `fn(...)` function-pointer types (which have no identifier after `fn`).
fn scan_fn_params_header(view: &View<'_>, fn_kw: usize) -> Option<(Span, usize, usize)> {
    let name_at = fn_kw + 1;
    view.ident(name_at)?;
    let n = view.len();
    let mut k = name_at + 1;
    if k < n && view.punct(k, b'<') {
        k = skip_angle_group(view, k, n)?;
    }
    if k < n && view.punct(k, b'(') {
        let close = view.closing(k)?;
        return Some((view.span(fn_kw, name_at), k, close));
    }
    None
}

/// Invokes `f(ty_from, ty_to)` for each field type in a braced `{ ... }` or tuple `( ... )` struct.
pub(crate) fn for_each_struct_field_type(
    view: &View<'_>,
    open: usize,
    close: usize,
    braced: bool,
    mut f: impl FnMut(usize, usize),
) {
    let mut k = open + 1;
    // Bounded: each turn advances `k` strictly past one field (to `,` + 1 or `close`).
    while k < close {
        let field_end = find_top_level_comma(view, k, close).unwrap_or(close);
        let mut p = skip_outer_attrs(view, k, field_end);
        p = skip_visibility(view, p, field_end);
        if p < field_end {
            if braced {
                // Expect `<field_name> : <type>` where `:` is not `::`.
                if let Some(t) = view.tok(p)
                    && matches!(t.k, K::Ident | K::Raw)
                    && p + 1 < field_end
                    && view.punct(p + 1, b':')
                    && !view.colons(p + 1)
                {
                    let ty_start = p + 2;
                    if ty_start < field_end {
                        f(ty_start, field_end);
                    }
                }
            } else {
                f(p, field_end);
            }
        }
        k = if field_end < close { field_end + 1 } else { close };
    }
}

/// Invokes `f(ty_from, ty_to)` for each typed parameter in a `fn` parameter list `( ... )`.
fn for_each_fn_param_type(view: &View<'_>, open: usize, close: usize, mut f: impl FnMut(usize, usize)) {
    let mut k = open + 1;
    // Bounded: each turn advances `k` strictly past one parameter.
    while k < close {
        let param_end = find_top_level_comma(view, k, close).unwrap_or(close);
        let p = skip_outer_attrs(view, k, param_end);
        if let Some(colon) = find_top_level_single_colon(view, p, param_end) {
            let ty_start = colon + 1;
            if ty_start < param_end {
                f(ty_start, param_end);
            }
        }
        k = if param_end < close { param_end + 1 } else { close };
    }
}

/// Extracts the first non-lifetime generic argument `(arg_from, arg_to)` if the type at `from..to`
/// (unwrapping references, raw pointers, and `TRANSPARENT_WRAPPERS`) is one of `containers`.
pub(crate) fn extract_container_first_type_arg(
    view: &View<'_>,
    mut from: usize,
    mut to: usize,
    containers: &[&str],
) -> Option<(usize, usize)> {
    // Bounded: at most `MAX_WRAPPER_DEPTH + 1` unwraps.
    for _ in 0..=MAX_WRAPPER_DEPTH {
        from = strip_ref_and_ptr_prefixes(view, from, to);
        if from >= to {
            return None;
        }
        let (last_ident, after_path) = parse_type_path(view, from, to)?;
        if after_path >= to || !view.punct(after_path, b'<') {
            return None;
        }
        let close_angle = find_matching_angle(view, after_path, to)?;
        let inner_arg = first_non_lifetime_generic_arg(view, after_path + 1, close_angle)?;
        if containers.contains(&last_ident) {
            // Skip inferred `_` placeholder key/element types.
            if inner_arg.1 == inner_arg.0 + 1 && view.is_ident(inner_arg.0, "_") {
                return None;
            }
            return Some(inner_arg);
        }
        if TRANSPARENT_WRAPPERS.contains(&last_ident) {
            from = inner_arg.0;
            to = inner_arg.1;
            continue;
        }
        return None;
    }
    None
}

/// Strips leading `&`, `&'a`, `&mut`, `&uniq`, `*const`, `*mut` tokens from a type range.
fn strip_ref_and_ptr_prefixes(view: &View<'_>, mut k: usize, to: usize) -> usize {
    // Bounded: each turn strictly advances `k`.
    while k < to {
        if view.punct(k, b'&') {
            k += 1;
            if k < to && view.kind(k) == Some(K::Life) {
                k += 1;
            }
            if k < to && (view.is_ident(k, "mut") || view.is_ident(k, "uniq")) {
                k += 1;
            }
            continue;
        }
        if view.punct(k, b'*') {
            k += 1;
            if k < to && (view.is_ident(k, "const") || view.is_ident(k, "mut")) {
                k += 1;
            }
            continue;
        }
        break;
    }
    k
}

/// Parses a path `::a::b::Ident` at `from..to`, returning `(last_ident, next_token_index)`.
fn parse_type_path<'u>(view: &View<'u>, mut k: usize, to: usize) -> Option<(&'u str, usize)> {
    if k + 1 < to && view.colons(k) {
        k += 2;
    }
    let mut last: Option<&'u str> = None;
    // Bounded: each turn advances `k` by 1 or 3.
    while k < to {
        let Some(seg) = view.ident(k) else { break };
        last = Some(seg);
        k += 1;
        if k + 1 < to && view.colons(k) {
            k += 2;
        } else {
            break;
        }
    }
    Some((last?, k))
}

/// Returns the first generic argument in `from..to` (inside `<...>`) that is not a bare lifetime
/// (`'a`, `'id`, `'_`, `'static`).
fn first_non_lifetime_generic_arg(view: &View<'_>, from: usize, to: usize) -> Option<(usize, usize)> {
    let mut k = from;
    // Bounded: each turn advances `k` strictly past one generic argument.
    while k < to {
        let arg_end = find_top_level_comma(view, k, to).unwrap_or(to);
        if k < arg_end {
            let is_bare_lifetime = arg_end == k + 1 && view.kind(k) == Some(K::Life);
            if !is_bare_lifetime {
                return Some((k, arg_end));
            }
        }
        k = if arg_end < to { arg_end + 1 } else { to };
    }
    None
}

/// Skips consecutive `#[...]` outer attributes in `from..to`.
fn skip_outer_attrs(view: &View<'_>, mut k: usize, to: usize) -> usize {
    // Bounded: each turn advances `k` past one attribute.
    while k + 1 < to && view.punct(k, b'#') && view.punct(k + 1, b'[') {
        let Some(close) = view.closing(k + 1) else { break };
        if close >= to {
            return to;
        }
        k = close + 1;
    }
    k
}

/// Skips `pub` or `pub(...)` visibility prefix in `from..to`.
fn skip_visibility(view: &View<'_>, mut k: usize, to: usize) -> usize {
    if k < to && view.is_ident(k, "pub") {
        k += 1;
        if k < to && view.punct(k, b'(') {
            if let Some(close) = view.closing(k) {
                return (close + 1).min(to);
            }
        }
    }
    k
}

/// Skips a balanced `<...>` group starting at `open` within `open..limit`, returning `close + 1`.
fn skip_angle_group(view: &View<'_>, open: usize, limit: usize) -> Option<usize> {
    find_matching_angle(view, open, limit).map(|close| close + 1)
}

/// Finds the matching `>` for `<` at `open` within `open..limit`, ignoring `->` and `=>` arrows
/// and jumping over balanced `()`, `[]`, `{}`.
fn find_matching_angle(view: &View<'_>, open: usize, limit: usize) -> Option<usize> {
    let mut depth = 0usize;
    let mut k = open;
    // Bounded: each turn moves `k` strictly forward.
    while k < limit {
        if view.punct(k, b'<') {
            depth += 1;
        } else if view.punct(k, b'>') && !is_arrow_gt(view, k) {
            depth = depth.checked_sub(1)?;
            if depth == 0 {
                return Some(k);
            }
        } else if view.punct(k, b'(') || view.punct(k, b'[') || view.punct(k, b'{') {
            let close = view.closing(k)?;
            if close >= limit {
                return None;
            }
            k = close;
        }
        k += 1;
    }
    None
}

/// Finds the first `,` in `from..to` outside balanced `()`, `[]`, `{}`, and `<>`.
fn find_top_level_comma(view: &View<'_>, from: usize, to: usize) -> Option<usize> {
    let mut angle = 0usize;
    let mut k = from;
    // Bounded: each turn moves `k` strictly forward.
    while k < to {
        if angle == 0 && view.punct(k, b',') {
            return Some(k);
        }
        if view.punct(k, b'<') {
            angle += 1;
        } else if view.punct(k, b'>') && !is_arrow_gt(view, k) {
            angle = angle.saturating_sub(1);
        } else if view.punct(k, b'(') || view.punct(k, b'[') || view.punct(k, b'{') {
            let close = view.closing(k)?;
            if close >= to {
                return None;
            }
            k = close;
        }
        k += 1;
    }
    None
}

/// Finds the first single `:` (not `::`) in `from..to` outside balanced `()`, `[]`, `{}`, and `<>`.
fn find_top_level_single_colon(view: &View<'_>, from: usize, to: usize) -> Option<usize> {
    let mut angle = 0usize;
    let mut k = from;
    // Bounded: each turn moves `k` strictly forward.
    while k < to {
        if angle == 0 && view.punct(k, b':') {
            if view.colons(k) {
                k += 2;
                continue;
            }
            return Some(k);
        }
        if view.punct(k, b'<') {
            angle += 1;
        } else if view.punct(k, b'>') && !is_arrow_gt(view, k) {
            angle = angle.saturating_sub(1);
        } else if view.punct(k, b'(') || view.punct(k, b'[') || view.punct(k, b'{') {
            let close = view.closing(k)?;
            if close >= to {
                return None;
            }
            k = close;
        }
        k += 1;
    }
    None
}

/// Returns `true` if the `>` at `k` is the second half of `->` or `=>`.
#[inline]
fn is_arrow_gt(view: &View<'_>, k: usize) -> bool {
    k > 0 && (view.pair(k - 1, b'-', b'>') || view.pair(k - 1, b'=', b'>'))
}

/// One normalized token slice (`from..to`) plus its FNV-1a hash for fast grouping.
#[derive(Clone, Copy)]
struct TypeSlice {
    from: u32,
    to: u32,
    hash: u64,
}

/// Fixed-capacity stack collector for grouping identical normalized types inside one struct or fn.
pub(crate) struct TypeGroupCollector {
    entries: [TypeSlice; MAX_ENTRIES],
    len: usize,
}

impl TypeGroupCollector {
    #[inline]
    pub(crate) fn new() -> Self {
        Self { entries: [TypeSlice { from: 0, to: 0, hash: 0 }; MAX_ENTRIES], len: 0 }
    }

    /// Records the normalized type slice `from..to`.
    pub(crate) fn push(&mut self, view: &View<'_>, from: usize, to: usize) {
        if self.len >= MAX_ENTRIES || from >= to {
            return;
        }
        let hash = hash_normalized_type(view, from, to);
        self.entries[self.len] = TypeSlice { from: from as u32, to: to as u32, hash };
        self.len += 1;
    }

    /// Returns `true` if at least `min_group` collected entries share an exact normalized type.
    pub(crate) fn has_parallel_group(&self, view: &View<'_>, min_group: usize) -> bool {
        if self.len < min_group {
            return false;
        }
        let mut visited = 0u64;
        // Bounded: `self.len <= MAX_ENTRIES == 64`.
        for i in 0..self.len {
            if (visited & (1u64 << i)) != 0 {
                continue;
            }
            visited |= 1u64 << i;
            let mut count = 1usize;
            let a = self.entries[i];
            for j in (i + 1)..self.len {
                if (visited & (1u64 << j)) != 0 {
                    continue;
                }
                let b = self.entries[j];
                if a.hash == b.hash
                    && normalized_types_eq(
                        view,
                        (a.from as usize, a.to as usize),
                        (b.from as usize, b.to as usize),
                    )
                {
                    visited |= 1u64 << j;
                    count += 1;
                    if count >= min_group {
                        return true;
                    }
                }
            }
        }
        false
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum NormTok<'u> {
    /// Any lifetime parameter (`'a`, `'b`, `'_`) inside a generic type, normalized uniformly.
    Lifetime,
    /// Any concrete token (ident, int, punctuation, etc.).
    Concrete(K, &'u str),
}

/// Zero-alloc iterator yielding normalized type tokens in `cur..to`:
/// - drops a leading `::`
/// - drops trailing commas immediately before `)`, `]`, or `>`
/// - drops lifetimes immediately following `&` (`&'a str` == `&'b str` == `&str`)
/// - normalizes remaining lifetimes (`Foo<'a>` == `Foo<'b>`)
/// - normalizes `&uniq` to `&mut` right after `&`
struct NormIter<'v, 'u> {
    view: &'v View<'u>,
    cur: usize,
    to: usize,
    after_amp: bool,
}

impl<'v, 'u> NormIter<'v, 'u> {
    fn new(view: &'v View<'u>, mut from: usize, to: usize) -> Self {
        if from + 1 < to && view.colons(from) {
            from += 2;
        }
        Self { view, cur: from, to, after_amp: false }
    }

    fn next_tok(&mut self) -> Option<NormTok<'u>> {
        // Bounded: every iteration advances `self.cur` strictly forward.
        while self.cur < self.to {
            let idx = self.cur;
            self.cur += 1;
            let t = self.view.tok(idx)?;
            // Skip trailing commas right before closing delimiters.
            if t.k == K::P(b',')
                && self.cur < self.to
                && matches!(self.view.kind(self.cur), Some(K::P(b')' | b']' | b'>')))
            {
                continue;
            }
            if t.k == K::Life {
                if self.after_amp {
                    // Keep `after_amp` true so `&'a uniq T` still sees `uniq` after `&`.
                    continue;
                }
                return Some(NormTok::Lifetime);
            }
            let was_amp = self.after_amp;
            self.after_amp = t.k == K::P(b'&');
            let s = self.view.str_at(idx);
            if was_amp && t.k == K::Ident && s == "uniq" {
                return Some(NormTok::Concrete(K::Ident, "mut"));
            }
            return Some(NormTok::Concrete(t.k, s));
        }
        None
    }
}

fn hash_normalized_type(view: &View<'_>, from: usize, to: usize) -> u64 {
    let mut h = Fnv1a64::from_state(FNV64_OFFSET);
    let mut it = NormIter::new(view, from, to);
    while let Some(tok) = it.next_tok() {
        match tok {
            NormTok::Lifetime => {
                h = h.byte(0xfe);
            }
            NormTok::Concrete(_, s) => {
                h = h.bytes(s.as_bytes()).byte(0xff);
            }
        }
    }
    h.get()
}

fn normalized_types_eq(view: &View<'_>, a: (usize, usize), b: (usize, usize)) -> bool {
    let mut ia = NormIter::new(view, a.0, a.1);
    let mut ib = NormIter::new(view, b.0, b.1);
    loop {
        match (ia.next_tok(), ib.next_tok()) {
            (Some(ta), Some(tb)) if ta == tb => {}
            (None, None) => return true,
            _ => return false,
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, kinds, none};
    use crate::{Rule, Scope, Template, TestBits};

    const R: Rule = Rule::ParallelSameKeyMaps;

    #[test]
    fn registration_and_metadata() {
        assert_eq!(R.name(), "parallel-same-key-maps");
        assert_eq!(Rule::from_lint("parallel_same_key_maps"), Some(R));
        assert_eq!(Template::ParallelSameKeyMaps.rule(), R);
    }

    #[test]
    fn flags_own_process_six_by_hash_pattern_and_struct_maps() {
        // Exact `own_process.rs` 6x ByHash<[u8; 32], ...> struct pattern (including RefCell wrappers).
        let own_process_struct = r#"
pub struct OwnTierState<'a, 'l> {
    blzlir_keys: RefCell<ByHash<[u8; 32], [u8; 32], Alloc<'a>>>,
    loaded_sota_records: RefCell<ByHash<[u8; 32], &'l [u8], Alloc<'a>>>,
    loaded_sota_symbols: RefCell<ByHash<[u8; 32], (), Alloc<'a>>>,
    loaded_no_tierup: RefCell<ByHash<[u8; 32], (), Alloc<'a>>>,
    pre_sota: ByHash<[u8; 32], SotaOverride<'a>, Alloc<'a>>,
    observed_heat: ByHash<[u8 ; 32], u32, Alloc<'a>>,
}
"#;
        assert_eq!(found(R, own_process_struct, FILE), [("struct-fields", "struct OwnTierState")]);

        // UnmanagedMap / FrameMap / UnmanagedSet / FrameSet mixing lifetimes and wrappers.
        let branded_struct = r#"
struct SymbolIndex<'id, 'a> {
    names: bstd::brand::UnmanagedMap<'id, ItemKey, u32>,
    meta: Option<FrameMap<'a, ItemKey, Meta>>,
    seen: UnmanagedSet<'id, ItemKey>,
}
"#;
        assert_eq!(found(R, branded_struct, FILE), [("struct-fields", "struct SymbolIndex")]);

        // Tuple struct with 3 same-key maps.
        let tuple_struct = r#"
struct Triple(HashMap<SymbolId, u32>, BTreeMap<SymbolId, u64>, HashSet<SymbolId>);
"#;
        assert_eq!(found(R, tuple_struct, FILE), [("struct-fields", "struct Triple")]);
    }

    #[test]
    fn flags_fn_params_sharing_key_type() {
        let bad_fn = r#"
fn apply_tierup<'a>(
    loaded_sota: &mut ByHash<[u8; 32], (), Alloc<'a>>,
    loaded_no_tierup: &mut ByHash<[u8; 32], (), Alloc<'a>>,
    observed_heat: &uniq ByHash<[u8; 32], u32, Alloc<'a>>,
) {}
"#;
        assert_eq!(found(R, bad_fn, FILE), [("fn-params", "fn apply_tierup")]);

        // Normalized reference lifetimes (`&'a str` vs `&'b str` vs `&str`).
        let bad_str_keys = r#"
fn merge<'a, 'b>(
    a: &HashMap<&'a str, u32>,
    b: &FrameMap<'b, &'b str, u64>,
    c: &FrameSet<'a, &str>,
) {}
"#;
        assert_eq!(kinds(R, bad_str_keys), ["fn-params"]);
    }

    #[test]
    fn stays_silent_on_disjoint_keys_two_maps_and_tests() {
        none(
            R,
            &[
                // Disjoint key types: 3+ maps, all distinct keys.
                r#"
struct Disjoint<'id, 'a> {
    by_hash: ByHash<[u8; 32], u64, Alloc<'a>>,
    by_item: UnmanagedMap<'id, ItemKey, u32>,
    by_sym: FrameMap<'a, SymbolId, Meta>,
    by_name: HashSet<&'a str>,
}
"#,
                // Only 2 maps with the same key (below threshold 3).
                r#"
struct TwoSame<'a> {
    a: ByHash<[u8; 32], u32, Alloc<'a>>,
    b: ByHash<[u8; 32], (), Alloc<'a>>,
}
"#,
                // Function with disjoint key maps.
                r#"
fn ok(
    a: &HashMap<ItemKey, u32>,
    b: &HashMap<SymbolId, u32>,
    c: &HashSet<[u8; 32]>,
) {}
"#,
                // Test module inside a file is ignored (`TestBits::ANY`).
                r#"
#[cfg(test)]
mod tests {
    struct TestMaps {
        a: HashMap<ItemKey, u32>,
        b: HashMap<ItemKey, u64>,
        c: HashSet<ItemKey>,
    }
    fn test_fn(a: &HashMap<ItemKey, u32>, b: &HashMap<ItemKey, u64>, c: &HashSet<ItemKey>) {}
}
"#,
                // `#[test]` fn is ignored.
                r#"
#[test]
fn t() {
    struct Local {
        a: HashMap<ItemKey, u32>,
        b: HashMap<ItemKey, u64>,
        c: HashSet<ItemKey>,
    }
}
"#,
            ],
        );

        // File-level test scope is exempt.
        let bad = "struct S { a: HashMap<K, u32>, b: HashMap<K, u64>, c: HashSet<K> }";
        assert!(found(R, bad, Scope::file(TestBits::CFG, false, false)).is_empty());
    }
}
