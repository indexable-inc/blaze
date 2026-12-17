//! Copy says nothing about which bit patterns are valid. Require evidence of
//! reinterpretation as well as the bound: typed containers also build slices.

use blaze_hash::cap::Map;
use blaze_own::{Alloc, cap::Vec};

use super::discarded_error::callee;
use super::func_scan::skip_let_type_to_eq;
use super::scope_track::{is_locally_allowed, matching_angle_close, path_start};
use super::{Kind, Module, Sink, View, find_fn_parts, macro_input_end, nested_item_end, path_end};
use crate::engine::K;
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::UncheckedSliceCopyCast,
    template: Template::UncheckedSliceCopyCast,
    name: "unchecked-slice-copy-cast",
    lint: "unchecked_slice_copy_cast",
    version: 13,
    exempt: TestBits::NONE,
    kinds: &[Kind {
        name: "unchecked-slice-copy-cast",
        message: "`T: Copy` permits padding, `bool`, `char`, `NonZero*` and enums with invalid discriminants. \
            Reinterpreting arbitrary bytes as `&[T]` or `&mut [T]` can immediately cause undefined behavior. \
            Require a byte-validity proof such as `Pod`, `FromBytes` or `#[repr(wire)]`",
    }],
};

#[derive(Clone, Copy, Default)]
struct Bounds {
    copy: bool,
    proven: bool,
}

type Params<'u> = Map<&'u str, Bounds>;

fn after_group(v: &View<'_, '_>, i: usize) -> Option<usize> {
    let last = if v.punct(i, b'<') { matching_angle_close(v, i)? } else { v.closing(i).unwrap_or(i) };
    Some(last + 1)
}

/// Merge predicates by subject, skipping nested arguments: neither U: Pod
/// nor T: Trait<Pod> supplies a proof for T.
fn predicates<'u>(
    v: &View<'u, '_>, mut i: usize, end: usize, params: &mut Params<'u>, declarations: bool,
) using alloc: Alloc<'_> {
    while i < end {
        if v.punct(i, b'#') && v.punct(i + 1, b'[') {
            let Some(close) = v.closing(i + 1) else { return };
            i = close + 1;
            continue;
        }
        if let Some(name) = v.path_ident(i) {
            // A method's where clause can refine a tracked parameter, but must
            // not reintroduce an impl parameter excluded by a validity proof.
            let subject = if declarations { Some(Bounds::default()) } else { params.get(name).copied() };
            if let Some(mut bounds) = subject.filter(|_| v.punct(i + 1, b':') && !v.colons(i + 1)) {
                i += 2;
                while i < end && !v.punct(i, b',') {
                    let optional = v.punct(i, b'?');
                    i += usize::from(optional);
                    if let Some((last, after)) = path_end(v, i) {
                        let bound = v.path_ident(last);
                        bounds.copy |= !optional && bound == Some("Copy");
                        bounds.proven |= !optional && matches!(bound, Some("Pod" | "Bytemuck" | "FromBytes"
                            | "Plain" | "Wire" | "AnyBitPattern" | "ByteValid" | "SafeBytes"));
                        i = after;
                    }
                    // Bypass e.g. the arguments and output of Fn(A) -> B.
                    while i < end && !matches!(v.kind(i), Some(K::P(b',' | b'+'))) {
                        let Some(next) = after_group(v, i) else { return };
                        i = next;
                    }
                    i += usize::from(v.punct(i, b'+'));
                }
                params.insert(name, bounds);
            } else if declarations {
                params.insert(name, Bounds::default());
            }
        }
        while i < end && !v.punct(i, b',') {
            let Some(next) = after_group(v, i) else { return };
            i = next;
        }
        i += 1;
    }
}

fn unproven(v: &View<'_, '_>, i: usize, params: &Params<'_>) -> bool {
    v.path_ident(i).and_then(|name| params.get(name)).is_some_and(|b| b.copy && !b.proven)
}

fn slice_type(v: &View<'_, '_>, i: usize, params: &Params<'_>) -> bool {
    v.punct(i, b'[') && v.punct(i + 2, b']') && unproven(v, i + 1, params)
}

fn second_type_arg(v: &View<'_, '_>, mut i: usize, end: usize) -> Option<usize> {
    while i < end && !v.punct(i, b',') {
        i = after_group(v, i)?;
    }
    (i + 1 < end).then_some(i + 1)
}

/// The engine places this same mask in the live scope and each child unit.
pub(crate) fn impl_copy_params(v: &View<'_, '_>, i: usize, body: usize) -> u32 using alloc: Alloc<'_> {
    if !v.punct(i + 1, b'<') {
        return 0;
    }
    let Some(close) = matching_angle_close(v, i + 1) else { return 0 };
    if close >= body {
        return 0;
    }
    let mut params = Params::new();
    predicates(v, i + 2, close, &mut params, true);
    if let Some(at) = (close + 1..body).find(|&j| v.is_ident(j, "where")) {
        predicates(v, at + 1, body, &mut params, false);
    }
    let mut mask = 0u32;
    for (&name, bounds) in params.iter() {
        if bounds.copy && !bounds.proven {
            if let [byte @ b'A'..=b'Z'] = name.as_bytes() {
                mask |= 1u32 << (*byte - b'A');
            }
        }
    }
    params.free();
    mask
}

pub(super) fn check_fn(v: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
    let Some((open, close, body, end)) = find_fn_parts(v, i) else { return };
    let where_at = (close + 1..body).find(|&j| v.is_ident(j, "where")).unwrap_or(body);
    let mut inherited = v.scope.impl_copy_params;
    if inherited == 0 && !(i + 2..open).chain(where_at..body).any(|j| v.path_ident(j) == Some("Copy")) {
        return;
    }
    with alloc = sink.alloc {
        let mut params = Params::new();
        const LETTERS: &str = "ABCDEFGHIJKLMNOPQRSTUVWXYZ";
        while inherited != 0 {
            let bit = crate::index(inherited.trailing_zeros());
            let Some(name) = LETTERS.get(bit..bit + 1) else { break };
            params.insert(name, Bounds { copy: true, proven: false });
            inherited &= inherited - 1;
        }
        if v.punct(i + 2, b'<') {
            predicates(v, i + 3, open - 1, &mut params, true);
        }
        predicates(v, where_at + 1, body, &mut params, false);
        let output_end = (close + 3..where_at)
            .find(|&j| matches!(v.ident(j), Some("using" | "requires" | "ensures" | "decreases")))
            .unwrap_or(where_at);
        let inferred = if v.pair(close + 1, b'-', b'>') {
            slice_annotation(v, close + 3, output_end, &params)
        } else {
            Destination::Other
        };
        scan(v, sink, body, end, &params, inferred);
        params.free();
    }
}

/// A bare `.cast()` can acquire its element type from a later slice constructor.
#[derive(Clone, Copy)]
enum Pointer {
    Other,
    Unproven,
    Inferred,
    Transmute(usize),
}

impl Pointer {
    fn element(v: &View<'_, '_>, i: usize, params: &Params<'_>) -> Self {
        if unproven(v, i, params) {
            Self::Unproven
        } else if v.is_ident(i, "_") {
            Self::Inferred
        } else {
            Self::Other
        }
    }

    fn targets(self, inferred: bool) -> bool {
        match self {
            Self::Other => false,
            Self::Unproven => true,
            Self::Inferred | Self::Transmute(_) => inferred,
        }
    }
}

/// Locate an unannotated `transmute(...)` or `transmute::<_, _>(...)` directly
/// initializing a binding (optionally wrapped in `(...)` or `unsafe { ... }`).
fn untyped_transmute(v: &View<'_, '_>, mut i: usize, mut end: usize) -> Option<usize> {
    while i < end {
        if v.punct(i, b'(') {
            end = v.closing(i).unwrap_or(end).min(end);
            i += 1;
        } else if v.is_ident(i, "unsafe") && v.punct(i + 1, b'{') {
            end = v.closing(i + 1).unwrap_or(end).min(end);
            i += 2;
        } else {
            break;
        }
    }
    let (at, _) = path_end(v, i)?;
    if at >= end || v.path_ident(at) != Some("transmute") {
        return None;
    }
    if v.punct(at + 1, b'(') {
        return Some(at);
    }
    if v.colons(at + 1) && v.punct(at + 3, b'<') {
        let close = matching_angle_close(v, at + 3)?;
        let to = second_type_arg(v, at + 4, close)?;
        if v.is_ident(to, "_") && v.punct(close + 1, b'(') {
            return Some(at);
        }
    }
    None
}

/// Inspect the pointer expression only, jumping over argument lists, indexing
/// and blocks. A cast in the length argument cannot change the element type.
fn cast_pointer(
    v: &View<'_, '_>, mut i: usize, end: usize, params: &Params<'_>, locals: &Map<&str, Pointer>,
) -> Pointer {
    let mut parens = 0usize;
    while i < end && v.punct(i, b'(') {
        parens += 1;
        i += 1;
    }
    let mut cast = v.path_ident(i).and_then(|name| locals.get(name)).copied().unwrap_or(Pointer::Other);
    while i < end {
        if matches!(v.kind(i), Some(K::P(b',' | b';' | b'}'))) {
            break;
        }
        if v.punct(i, b')') {
            if parens == 0 {
                break;
            }
            parens -= 1;
        } else if v.is_ident(i, "as") && v.punct(i + 1, b'*') && matches!(v.ident(i + 2), Some("const" | "mut")) {
            cast = Pointer::element(v, i + 3, params);
        } else if v.is_ident(i, "transmute") && v.punct(i + 1, b'(') {
            cast = Pointer::Inferred;
        } else if v.is_ident(i, "transmute") && v.colons(i + 1) && v.punct(i + 3, b'<') {
            let Some(close) = matching_angle_close(v, i + 3) else { return Pointer::Other };
            cast = second_type_arg(v, i + 4, close).map_or(Pointer::Other, |to| {
                if v.punct(to, b'*') && matches!(v.ident(to + 1), Some("const" | "mut")) {
                    Pointer::element(v, to + 2, params)
                } else if v.is_ident(to, "_") {
                    Pointer::Inferred
                } else {
                    Pointer::Other
                }
            });
            i = close;
        } else if v.punct(i, b'.') && v.path_ident(i + 1) == Some("cast") {
            if v.colons(i + 2) && v.punct(i + 4, b'<') {
                let Some(close) = matching_angle_close(v, i + 4) else { return Pointer::Other };
                let arg = i + 5;
                let limit = close - usize::from(v.punct(close - 1, b','));
                cast = if limit == arg + 1 && v.punct(close + 1, b'(') {
                    Pointer::element(v, arg, params)
                } else {
                    Pointer::Other
                };
                i = close;
            } else if v.punct(i + 2, b'(') {
                cast = Pointer::Inferred;
            }
        }
        i = v.closing(i).unwrap_or(i) + 1;
    }
    cast
}

/// Only the tail inherits a block's destination. Jump over nested groups so
/// each block inspects only its own tokens, even for deeply nested `unsafe`.
fn slice_tail(v: &View<'_, '_>, open: usize, close: usize, output: Destination) -> (usize, Destination) {
    if matches!(output, Destination::Other) {
        return (close, output);
    }
    let mut i = close;
    while i > open + 1 && !v.punct(i - 1, b';') {
        i = v.opening(i - 1).unwrap_or(i - 1);
    }
    (i, output)
}

/// Keep the payload type ranges so each constructor can select one more layer.
#[derive(Clone, Copy)]
enum Destination {
    Other,
    Slice,
    Wrapped { value: (usize, usize), error: Option<(usize, usize)> },
}

fn peel_type_group(v: &View<'_, '_>, mut i: usize, mut end: usize) -> (usize, usize) {
    while i < end && v.punct(i, b'(') && v.closing(i) == Some(end - 1) {
        i += 1;
        end -= 1;
        if v.path_ident(i).is_some() && v.punct(i + 1, b':') && !v.colons(i + 1) {
            i += 2;
        }
    }
    (i, end)
}

fn slice_pointer(v: &View<'_, '_>, start: usize, end: usize, params: &Params<'_>) -> bool {
    let (mut i, end) = peel_type_group(v, start, end);
    if v.punct(i, b'*') && matches!(v.ident(i + 1), Some("const" | "mut")) {
        i += 2;
    } else if v.punct(i, b'&') {
        i += 1 + usize::from(v.kind(i + 1) == Some(K::Life));
        i += usize::from(v.is_ident(i, "mut"));
    } else {
        return false;
    }
    let (inner, limit) = peel_type_group(v, i, end);
    inner + 3 == limit && slice_type(v, inner, params)
}

fn slice_annotation(v: &View<'_, '_>, start: usize, end: usize, params: &Params<'_>) -> Destination {
    // Bound recursion even for adversarially nested type annotations.
    payload_type(v, start, end, params, 32)
}

fn payload_type(v: &View<'_, '_>, start: usize, end: usize, params: &Params<'_>, depth: u8) -> Destination {
    let (i, end) = peel_type_group(v, start, end);
    // A singleton tuple has one destination. Keep commas inside pointees intact.
    if depth > 0 && i > start && i < end && v.punct(end - 1, b',') {
        return payload_type(v, i, end - 1, params, depth - 1);
    }
    if slice_pointer(v, i, end, params) {
        return Destination::Slice;
    }
    if depth == 0 {
        return Destination::Other;
    }
    let Some((name, after)) = path_end(v, i) else { return Destination::Other };
    let open = name + 1 + 2 * usize::from(v.colons(name + 1));
    if after != end || !matches!(v.path_ident(name), Some("Option" | "Result")) || !v.punct(open, b'<') {
        return Destination::Other;
    }
    let limit = end - 1 - usize::from(v.punct(end - 2, b','));
    let second = second_type_arg(v, open + 1, limit);
    let value = (open + 1, second.map_or(limit, |at| at - 1));
    let error = second.filter(|_| v.is_ident(name, "Result")).map(|at| (at, limit));
    let contains_slice = |(lo, hi)| !matches!(payload_type(v, lo, hi, params, depth - 1), Destination::Other);
    if contains_slice(value) || error.is_some_and(contains_slice) {
        Destination::Wrapped { value, error }
    } else {
        Destination::Other
    }
}

fn scan<'u>(
    v: &View<'u, '_>, sink: &mut Sink<'_, '_>, body: usize, end: usize, params: &Params<'u>, inferred: Destination,
) using alloc: Alloc<'_> {
    let mut locals = Map::new();
    let mut shadows: Vec<(usize, &'u str, Option<Pointer>)> = Vec::new();
    let mut blocks = Vec::new();
    let mut scope_end = end;
    let mut tail = slice_tail(v, body, end, inferred);
    let mut statement = None;
    let mut condition_end = body;
    let mut i = body + 1;
    while i < end {
        while shadows.last().is_some_and(|row| row.0 <= i) {
            let Some((_, name, previous)) = shadows.pop() else { break };
            if let Some(value) = previous {
                locals.insert(name, value);
            } else {
                locals.remove(name);
            }
        }
        if let Some(close) = macro_input_end(v, i).or_else(|| nested_item_end(v, i)) {
            i = close + 1;
            continue;
        }
        let destination = if i < condition_end {
            Destination::Other
        } else {
            statement.unwrap_or(if i >= tail.0 { tail.1 } else { Destination::Other })
        };
        if !matches!(destination, Destination::Other) && matches!(v.ident(i), Some("if" | "while" | "match"))
            && v.match_receiver_end(i).is_none()
        {
            if let Some(open) = super::find_loop_body_open(v, i + 1) {
                condition_end = open;
            }
        } else if v.punct(i, b'{') {
            blocks.push((scope_end, tail, statement, condition_end));
            condition_end = i;
            scope_end = v.closing(i).unwrap_or(end);
            tail = slice_tail(v, i, scope_end, destination);
            statement = None;
        } else if v.punct(i, b'(') {
            if let (Destination::Wrapped { value, error }, Some(close)) = (destination, v.closing(i)) {
                let select = |(lo, hi)| slice_annotation(v, lo, hi, params);
                let payload = match callee(v, close) {
                    Some("Ok" | "Some") => Some(select(value)),
                    Some("Err") => Some(error.map_or(Destination::Other, select)),
                    Some(_) | None => None,
                };
                if let Some(inner) = payload {
                    blocks.push((scope_end, tail, statement, condition_end));
                    scope_end = close;
                    statement = Some(inner);
                }
            }
        } else if i == scope_end {
            if let Some((outer, outer_tail, outer_statement, outer_condition_end)) = blocks.pop() {
                scope_end = outer;
                tail = outer_tail;
                statement = outer_statement;
                condition_end = outer_condition_end;
            }
        } else if v.punct(i, b';') {
            statement = None;
        } else if v.is_ident(i, "return") {
            statement = Some(inferred);
        } else if let Some(last) = super::closure_end(v, i, scope_end) {
            let mut arg = i + 1;
            while arg < last && !v.punct(arg, b'|') {
                arg += usize::from(v.is_ident(arg, "mut"));
                if let Some(name) = v.path_ident(arg) {
                    shadows.push((last + 1, name, locals.insert(name, Pointer::Other)));
                }
                while arg < last && !matches!(v.kind(arg), Some(K::P(b',' | b'|'))) {
                    let Some(next) = after_group(v, arg) else { break };
                    arg = next;
                }
                if !v.punct(arg, b',') {
                    break;
                }
                arg += 1;
            }
        } else if v.is_ident(i, "let") {
            let id = i + 1 + usize::from(v.is_ident(i + 1, "mut"));
            if let (Some(name), Some(eq)) = (v.path_ident(id), skip_let_type_to_eq(v, id + 1)) {
                let mut cast = cast_pointer(v, eq + 1, end, params, &locals);
                if v.punct(id + 1, b':') {
                    statement = Some(slice_annotation(v, id + 2, eq, params));
                    if matches!(cast, Pointer::Inferred) && !v.is_ident(id + 2, "_") {
                        cast = if v.punct(id + 2, b'*') { Pointer::element(v, id + 4, params) } else { Pointer::Other };
                    }
                } else if let Some(site) = untyped_transmute(v, eq + 1, end) {
                    cast = Pointer::Transmute(site);
                }
                shadows.push((scope_end, name, locals.insert(name, cast)));
            }
        } else if v.punct(i + 1, b'=') && !v.punct(i + 2, b'=')
            && !v.punct(i + 2, b'>') && matches!(v.kind(i - 1), Some(K::P(b'{' | b';' | b'}')))
        {
            if let Some(name) = v.path_ident(i) {
                let mut cast = cast_pointer(v, i + 2, end, params, &locals);
                if let Some(site) = untyped_transmute(v, i + 2, end) {
                    cast = Pointer::Transmute(site);
                }
                locals.insert(name, cast);
            }
        } else if !v.tok(i).is_some_and(|t| t.in_attr()) {
            // A transmute can also target the entire wrapper without a constructor.
            let inferred_cast = !matches!(destination, Destination::Other);
            if suspicious(v, i, params, inferred_cast, &locals) && !is_locally_allowed(v, i, RULE.lint) {
                sink.report(v.span(i, i), 0);
            } else if inferred_cast
                && !v.punct(i - 1, b'.')
                && !(i >= 2 && v.colons(i - 2))
                && !(v.punct(i - 1, b'(') && !matches!(v.closing(i - 1).and_then(|close| callee(v, close)),
                    Some("Ok" | "Err" | "Some") | None))
                && matches!(v.kind(i + 1), Some(K::P(b';' | b'}' | b')')))
            {
                if let Some(name) = v.path_ident(i) {
                    if let Some(Pointer::Transmute(site)) = locals.get(name).copied() {
                        locals.insert(name, Pointer::Other);
                        if !is_locally_allowed(v, site, RULE.lint) {
                            sink.report(v.span(site, site), 0);
                        }
                    }
                }
            }
        }
        i += 1;
    }
    blocks.free();
    shadows.free();
    locals.free();
}

fn suspicious(v: &View<'_, '_>, i: usize, params: &Params<'_>, inferred: bool, locals: &Map<&str, Pointer>) -> bool {
    let Some(name) = v.path_ident(i) else { return false };
    if name == "as" && v.punct(i + 1, b'*') && matches!(v.ident(i + 2), Some("const" | "mut")) {
        return slice_type(v, i + 3, params);
    }
    if !matches!(name, "from_raw_parts" | "from_raw_parts_mut" | "slice_from_raw_parts"
        | "slice_from_raw_parts_mut" | "transmute" | "align_to" | "align_to_mut"
        | "as_slice" | "as_slice_mut" | "slice")
    {
        return false;
    }
    let explicit = v.colons(i + 1) && v.punct(i + 3, b'<');
    let open = if explicit {
        let Some(last) = matching_angle_close(v, i + 3) else { return false };
        last + 1
    } else {
        i + 1
    };
    let path = path_start(v, i);
    let target_start = if path >= 2 && v.colons(path - 2) { path - 2 } else { path };
    let piped = target_start >= 3 && v.after_pipe(target_start);
    let after = if v.punct(open, b'(') {
        let Some(close) = v.closing(open) else { return false };
        close + 1
    } else if piped && !v.colons(open) && !v.punct(open, b'!') {
        open
    } else {
        return false;
    };
    // The slice destination belongs to the arms or final pipeline stage.
    // An explicit target still counts even when the result is consumed.
    let inferred = inferred && !v.pair(after, b'|', b'>')
        && !(v.punct(after, b'.') && v.is_ident(after + 1, "match") && v.punct(after + 2, b'{'));
    if name == "transmute" {
        if !explicit {
            return inferred;
        }
        let Some(to) = second_type_arg(v, i + 4, open - 1) else { return false };
        let end = open - 1 - usize::from(v.punct(open - 2, b','));
        return !matches!(slice_annotation(v, to, end, params), Destination::Other)
            || (v.is_ident(to, "_") && inferred);
    }
    let target = if explicit && !v.is_ident(i + 4, "_") { unproven(v, i + 4, params) } else { inferred };
    if matches!(name, "align_to" | "align_to_mut") {
        return target;
    }
    if matches!(name, "as_slice" | "as_slice_mut" | "slice") {
        if !target {
            return false;
        }
        if i >= 2 && v.punct(i - 1, b'.') {
            // Check the receiver of p.cast::<T>().as_slice(), never a cast
            // in a method argument or in a separate statement.
            let mut receiver = i - 2;
            while let Some(args) = v.opening(receiver) {
                if v.punct(args, b'(') && args + 1 == receiver {
                    let mut method_end = args;
                    if args >= 2 && v.punct(args - 1, b'>') {
                        // A single type parameter, optionally followed by a comma.
                        let Some(angle) = args.checked_sub(3 + usize::from(v.punct(args - 2, b','))) else { return false };
                        if matching_angle_close(v, angle) != Some(args - 1) || angle < 2 || !v.colons(angle - 2) {
                            return false;
                        }
                        method_end = angle - 2;
                    }
                    let Some(dot) = method_end.checked_sub(2) else { return false };
                    return v.punct(dot, b'.') && v.path_ident(dot + 1) == Some("cast")
                        && cast_pointer(v, dot, args, params, locals).targets(target);
                }
                let grouped = args == 0 || v.path_ident(args - 1).is_none() || v.is_ident(args - 1, "return");
                if !grouped || !v.punct(args, b'(') {
                    return false;
                }
                // Peel only the outer grouping. Jump over a nested method's
                // arguments instead of rescanning its entire receiver.
                receiver -= 1;
                if receiver >= 3 && v.is_ident(receiver - 3, "as") && v.punct(receiver - 2, b'*') {
                    return cast_pointer(v, receiver - 3, receiver + 1, params, locals).targets(target);
                }
                if receiver != args + 1 && v.opening(receiver).is_none() {
                    return false;
                }
            }
            return !v.tok(receiver).is_some_and(|t| t.after_dot() || t.after_colons())
                && v.path_ident(receiver).and_then(|id| locals.get(id)).is_some_and(|cast| cast.targets(target));
        }
    }
    if explicit && !target {
        return false;
    }
    let args_end = after - 1 - usize::from(v.punct(after - 2, b','));
    let length_placeholder = args_end >= open + 4 && v.punct(args_end - 2, b',') && v.is_ident(args_end - 1, "_");
    let (from, end) = if piped && !length_placeholder {
        // Unless a later argument is a placeholder the pipe supplies
        // the pointer, not the length argument in from_raw_parts(len).
        let Some(from) = v.pipe_input_start(target_start - 3) else { return false };
        (from, target_start - 2)
    } else {
        (open + 1, args_end)
    };
    cast_pointer(v, from, end, params, locals).targets(target)
}

#[cfg(test)]
mod tests {
    use crate::Rule;
    use crate::rules::tests::{FILE, found, none};

    const R: Rule = Rule::UncheckedSliceCopyCast;
    const KIND: &str = "unchecked-slice-copy-cast";

    #[test]
    fn pipe_arguments_and_match_destinations() {
        for src in [
            "fn f<T: Copy>(p: *const u8) -> &[T] using io: Io { p.cast() |> from_raw_parts(n) }",
            "fn f<T: Copy>() -> &[T] { p.cast::<T>() |> from_raw_parts(n) }",
            "fn f<T: Copy>() -> &[T] { source::<Vec<u8>>().cast::<T,>() |> core::slice::from_raw_parts(n) }",
            "fn f<T: Copy>() -> &[T] { n |> core::slice::from_raw_parts(p.cast(), _) }",
            "fn f<T: Copy>() -> &[T] { p.cast() |> from_raw_parts(_, n) }",
        ] {
            assert_eq!(found(R, src, FILE), [(KIND, "from_raw_parts")], "{src}");
        }
        for src in [
            "fn f<T: Copy>() -> &[T] { x.match { A => b |> core::mem::transmute, _ => &[] } }",
            "fn f<T: Copy>() -> &[T] { x |> match { A => transmute(b), _ => &[] } }",
            "fn f<T: Copy>() { b |> transmute::<_, &[T]>; }",
        ] {
            assert_eq!(found(R, src, FILE), [(KIND, "transmute")], "{src}");
        }
        none(R, &[
            "fn f<T: Copy>() -> &[T] { transmute(b).match { true => s, false => &[] } }",
            "fn f<T: Copy>() -> &[T] { transmute(b) |> match { true => s, false => &[] } }",
            "fn f<T: Copy>() -> &[T] { p |> from_raw_parts(n.cast()) }",
            "fn f<T: Copy>() -> &[T] { p.cast::<u8>() |> from_raw_parts(n) }",
            "fn f<T: Copy>() -> &[T] { a > p.cast::<T>() |> from_raw_parts(n) }",
            "fn f<T: Copy>() -> &[T] { b |> transmute |> convert }",
            "fn f<T: Copy + Pod>() -> &[T] { b |> transmute }",
        ]);
    }

    #[test]
    fn nested_malformed_impl_headers_leave_the_next_impl_visible() {
        use core::fmt::Write;

        const DEPTH: usize = 4096;
        for closes in [DEPTH, 0] {
            let mut src = blaze_own::FixedString::<32768>::new();
            for _ in 0..DEPTH {
                assert!(src.write_str("impl<").is_ok());
            }
            for _ in 0..closes {
                assert!(src.write_str(">").is_ok());
            }
            assert!(src.write_str(
                "; impl<T: Copy> Buffer<T> { fn read(&self) -> &[T] { from_raw_parts(self.p.cast(), n) } }"
            ).is_ok());
            assert_eq!(found(R, src.as_str(), FILE), [(KIND, "from_raw_parts")], "{closes}");
        }
    }

    #[test]
    fn comma_separated_impl_headers_stop_at_the_next_generic_impl() {
        use core::fmt::Write;

        let mut src = blaze_own::FixedString::<32768>::new();
        for _ in 0..3500 {
            assert!(src.write_str("impl<T>, ").is_ok());
        }
        assert!(src.write_str(
            "impl<T>; impl<T: Copy> Buffer<T> { fn read(&self) -> &[T] { from_raw_parts(self.p.cast(), n) } }"
        ).is_ok());
        assert_eq!(found(R, src.as_str(), FILE), [(KIND, "from_raw_parts")]);

        // Without a semicolon, the first probe must not lend its Copy bound to the last body.
        none(R, &[
            "impl<T: Copy>, impl<T> Buffer<T> { fn read(&self) -> &[T] { from_raw_parts(self.p.cast(), n) } }",
        ]);
    }

    #[test]
    fn method_bounds_merge_with_the_enclosing_impl_only() {
        for src in [
            "impl<T: Copy> Buffer<T> { fn read(&self) -> &[T] { from_raw_parts(self.bytes.as_ptr().cast(), self.len) } }",
            "impl<T> Buffer<T> where T: Copy { fn read(&self) -> &[T] { from_raw_parts(self.p.cast(), n) } }",
            "impl<T: Copy, U: Pod> Buffer<T, U> { fn read(&self) -> &[T] { from_raw_parts(self.p.cast(), n) } }",
        ] {
            assert_eq!(found(R, src, FILE), [(KIND, "from_raw_parts")], "{src}");
        }
        none(R, &[
            "impl<T: Copy + Pod> Buffer<T> { fn read(&self) -> &[T] { transmute(self.bytes) } }",
            "impl<T: Pod> Buffer<T> { fn read(&self) -> &[T] where T: Copy { transmute(self.bytes) } }",
            "impl<T> Buffer<T> where T: Copy { fn read(&self) -> &[T] where T: Pod { transmute(self.bytes) } }",
            "impl<T: Copy> Buffer<T> { fn f() { fn g<T>(b: &[u8]) -> &[T] { transmute(b) } } }",
            "impl<T: Copy> Buffer<T> {} fn g<T>(b: &[u8]) -> &[T] { transmute(b) }",
        ]);
    }

    #[test]
    fn raw_pointer_conversions() {
        for src in [
            "impl Buffer { pub fn as_slice<T: Copy>(&self) -> &[T] { let ptr = self.contents(); unsafe { core::slice::from_raw_parts(ptr.cast::<T>(), count) } } }",
            "unsafe fn read_slice<'a, T>(p: *const u8) -> Option<&'a [T]> where T: Copy + Send + Sync + 'static { Some(slice::from_raw_parts(p as *const T, n)) }",
            "fn cast_slice<Element: core::marker::Copy>(b: &[u8]) -> Result<&[Element], E> { Ok(from_raw_parts(b.as_ptr().cast(), n)) }",
            "fn f<T: Copy, U: Pod>(p: NonNull<u8>) -> &[T] { from_raw_parts(p.cast::<T>().as_ptr(), n) }",
            "fn f<T: Copy + Other<Pod>>(p: *const c_void) -> &[T] { let q = (p as *const T); from_raw_parts(q, n) }",
            "fn f<T: Copy>(p: *const u8) { let s = from_raw_parts::<T>(p.cast(), n); }",
            "fn f<É: Copy>(p: *const u8) -> &[É] { from_raw_parts((p /* é */ .cast::<É>()), n) }",
            "fn f<T: r#Copy>(p: *const u8) -> &[T] { from_raw_parts(p.r#cast::<T>(), n) }",
        ] {
            assert_eq!(found(R, src, FILE), [(KIND, "from_raw_parts")], "{src}");
        }
    }

    #[test]
    fn mutable_slices_and_direct_reinterpretation() {
        for (src, site) in [
            ("fn as_slice_mut<T: Copy>(&mut self) -> &mut [T] { from_raw_parts_mut(self.p as *mut T, n) }", "from_raw_parts_mut"),
            ("fn f<T>(&mut self) -> &mut [T] where T: Copy { let p = self.buf.cast::<T>(); from_raw_parts_mut(p, n) }", "from_raw_parts_mut"),
            ("fn slice<T: Copy>(b: &[u8]) -> &[T] { unsafe { core::mem::transmute(b) } }", "transmute"),
            ("fn f<T: Copy>(b: &[u8]) { let x = transmute::<&[u8], &[T]>(b); }", "transmute"),
            ("fn f<T: Copy>(b: &[u8]) -> &[T] { b.align_to::<T>().1 }", "align_to"),
            ("fn f<T: Copy>(b: &mut [u8]) -> &mut [T] { b.align_to_mut().1 }", "align_to_mut"),
            ("fn f<T: Copy>(p: *const [u8]) -> &[T] { &*(p as *const [T]) }", "as"),
            ("fn slice<T: Copy>(p: *const u8) -> &[T] { p.cast::<T>().as_slice(n) }", "as_slice"),
            ("fn f<T: Copy>(p: *mut u8) -> &mut [T] { as_slice_mut(p.cast(), n) }", "as_slice_mut"),
            ("fn f<T: Copy>(p: *const u8) -> &[T] { from_raw_parts(transmute::<_, *const T>(p), n) }", "from_raw_parts"),
        ] {
            assert_eq!(found(R, src, FILE), [(KIND, site)], "{src}");
        }
    }

    #[test]
    fn result_constructors_select_their_own_destination() {
        for src in [
            "fn f<T: Copy>(b: &[u8]) -> Result<Option<&[T]>, ()> { Ok(Some(transmute(b))) }",
            "fn f<T: Copy>(b: &[u8]) -> Option<Result<u32, &[T]>> { Some(Err::<_, _>(transmute(b))) }",
            "fn f<T: Copy>(b: &[u8]) -> Result<Option<&[T]>, ()> { let s = transmute(b); Ok::<_, ()>(Some::<_>(s)) }",
            "fn f<T: Copy>(b: &[u8]) -> Result<(), &[T]> { Err(unsafe { core::mem::transmute(b) }) }",
            "fn f<T: Copy>(b: &[u8]) { let _: Result<(u32, u32), &[T],> = Err(transmute(b)); }",
            "fn f<T: Copy>(b: &[u8]) -> Result<(), &[T]> { let e = transmute(b); return Err(e); }",
            "fn f<T: Copy>(b: &[u8]) -> Option<&[T]> { unsafe { transmute(b) } }",
        ] {
            assert_eq!(found(R, src, FILE), [(KIND, "transmute")], "{src}");
        }
        none(R, &[
            "fn f<T: Copy>(s: &[T]) -> Result<&[T], u32> { Err(transmute(0)) }",
            "fn f<T: Copy>(s: &[T]) -> Result<&[T], u32> { Err::<_, u32>(transmute(0i32)) }",
            "fn f<T: Copy>(s: &[T]) -> Result<Option<&[T]>, u32> { let e = transmute(0i32); Err::<Option<&[T]>, _>(e) }",
            "fn f<T: Copy>(s: &[T]) -> Option<Result<u32, &[T]>> { Some(Ok::<u32, _>(transmute(0i32))) }",
        ]);
    }

    #[test]
    fn parenthesized_slice_pointee() {
        for src in [
            "fn f<T: Copy>(b: &[u8]) -> (&[T],) { (transmute(b),) }",
            "fn f<T: Copy>(b: &[u8]) { let _ = transmute::<_, (&[T],)>(b); }",
            "fn f<T: Copy>(b: &[u8]) { unsafe { core::mem::transmute::<_, &([T])>(b) } }",
            "fn f<T: Copy>(b: &mut [u8]) -> &mut (([T])) { unsafe { transmute(b) } }",
        ] {
            assert_eq!(found(R, src, FILE), [(KIND, "transmute")], "{src}");
        }
        none(R, &[
            "fn f<T: Copy>(b: &[u8]) { let _ = transmute::<_, &([T],)>(b); }",
            "fn f<T: Copy + Pod>(b: &[u8]) { let _ = transmute::<_, &([T])>(b); }",
        ]);
    }

    #[test]
    fn only_branch_results_inherit_the_slice_destination() {
        none(R, &[
            "fn f<T: Copy>(s: &[T]) -> &[T] { if unsafe { transmute(x) } { s } else { &[] } }",
            "fn f<T: Copy>(s: &[T]) -> &[T] { while transmute::<_, _>(x) { break } s }",
            "fn f<T: Copy>(s: &[T]) -> &[T] { match transmute(x) { true => s, false => &[] } }",
        ]);
        for src in [
            "fn f<T: Copy>(b: &[u8]) -> &[T] { if transmute(x) { transmute(b) } else { &[] } }",
            "fn f<T: Copy>(b: &[u8]) -> &[T] { if unsafe { let _: &[T] = transmute(b); ok() } { &[] } else { &[] } }",
        ] {
            assert_eq!(found(R, src, FILE), [(KIND, "transmute")], "{src}");
        }
    }

    #[test]
    fn scalar_statements_do_not_inherit_the_slice_return_type() {
        none(R, &[
            "fn f<T: Copy>(s: &[T]) -> &[T] { let x = unsafe { core::mem::transmute::<i32, _>(0) }; consume_u32(x); s }",
            "fn f<T: Copy>(s: &[T]) -> &[T] { unsafe { core::mem::transmute::<i32, _>(0) }; s }",
            "fn f<T: Copy>(s: &[T]) -> &[T] { unsafe { transmute(0); s } }",
            "fn f<T: Copy>(s: &[T]) -> &[T] { let x: _ = transmute(0); consume_u32(x); s }",
            "fn f<T: Copy>(s: &[T]) -> &[T] { let x: fn(&[T]) = transmute(p); s }",
            "fn f<T: Copy>() -> fn(&[T]) { transmute(p) }",
            "fn f<T: Copy>() { let x = transmute::<_, fn(&[T])>(p); }",
            "fn f<T: Copy>() -> Result<u32, &[T]> { Ok(transmute(0)) }",
            "fn f<T: Copy>(s: &[T]) -> &[T] { let x: Result<u32, &[T]> = Ok(transmute(0)); s }",
            "fn f<T: Copy>(s: &[T]) -> &[T] { let p = q.cast(); let bytes = from_raw_parts(p, n); use_bytes(bytes); s }",
        ]);
        for src in [
            "fn f<T: Copy>(b: &[u8]) -> &[T] { return unsafe { transmute(b) }; }",
            "fn f<T: Copy>(p: *const [u8]) -> *const [T] { transmute(p) }",
            "fn f<T: Copy>(b: &[u8]) -> (r: &[T]) ensures valid(r) { transmute(b) }",
            "fn f<T: Copy>(b: &[u8]) { let x = transmute::<_, (&[T]),>(b); }",
            "fn f<T: Copy>(b: &[u8]) -> &[T] { unsafe { return transmute(b); } }",
            "fn f<T: Copy>(b: &[u8]) { let _: Option<&[T]> = Some(unsafe { transmute(b) }); }",
            "fn f<T: Copy>(b: &[u8]) { let _: Result<&[T], E> = Ok(transmute::<_, _>(b)); }",
            "fn f<'a, T: Copy>(b: &'a mut [u8]) { let _: core::option::Option<&'a mut [T]> = Some(transmute(b)); }",
            "fn f<T: Copy>(b: &[u8]) { let _: &[T] = unsafe { let x = transmute(0); consume_u32(x); transmute(b) }; }",
        ] {
            assert_eq!(found(R, src, FILE), [(KIND, "transmute")], "{src}");
        }
    }

    #[test]
    fn local_destination_and_pointer_provenance() {
        for (src, site) in [
            ("fn f<T: Copy>(p: *const u8) { let _ = from_raw_parts::<T>(transmute(p), n); }", "from_raw_parts"),
            ("fn f<T: Copy>(b: &[u8]) -> &[T] { let p = b.as_ptr().cast(); from_raw_parts(p, n) }", "from_raw_parts"),
            ("fn f<T: Copy>(b: &[u8]) { let p = b.as_ptr().cast(); from_raw_parts::<T>(p, n); }", "from_raw_parts"),
            ("fn f<T: Copy>(b: &[u8]) { let _: &[T] = unsafe { core::mem::transmute(b) }; }", "transmute"),
            ("fn f<T: Copy>(b: &mut [u8]) { let _: &mut [T] = unsafe { transmute(b) }; }", "transmute"),
            ("fn f<T: Copy>(p: *const u8) { from_raw_parts::<T>(transmute(p), n); }", "from_raw_parts"),
            ("fn f<T: Copy>(p: *const u8) { from_raw_parts(p.cast::<T,>(), n); }", "from_raw_parts"),
            ("fn f<T: Copy>() -> &[T] { q.cast::<T,>().as_slice() }", "as_slice"),
            ("fn f<T: Copy>() -> &[T] { let mut p = typed; p = q.cast::<T>(); p.slice() }", "slice"),
            ("fn f<T: Copy>() -> &[T] { let p = q.cast::<T>(); run(move |p| p.as_slice()); (p).as_slice() }", "as_slice"),
            ("fn f<T: Copy>() -> &[T] { let _: u32 = transmute(0); transmute(b) }", "transmute"),
            ("fn f<T: Copy>(b: &[u8]) -> &[T] { let s = unsafe { transmute(b) }; s }", "transmute"),
            ("fn f<T: Copy>(b: &[u8]) -> &[T] { let s = unsafe { core::mem::transmute(b) }; return s; }", "transmute"),
        ] {
            assert_eq!(found(R, src, FILE), [(KIND, site)], "{src}");
        }
        none(R, &[
            "fn f<T: Copy>(s: &[T]) -> &[T] { let _: u32 = unsafe { core::mem::transmute(0i32) }; s }",
            "fn f<T: Copy>(s: &[T]) -> &[T] { let x = unsafe { core::mem::transmute::<i32, _>(0) }; consume_u32(x); s }",
            "fn f<T: Copy>() -> &[T] { let p = q.cast::<T>(); self.p.as_slice() }",
            "fn f<T: Copy>() -> &[T] { let p = q.cast::<T>(); m::p.as_slice_mut() }",
            "fn f<T: Copy>() -> &[T] { let p = q.cast::<T>(); run(|p: Vec<T>| { p.as_slice() }) }",
            "fn f<T: Copy>() -> &[T] { let p = q.cast::<T>(); run(move |p| p.slice()) }",
            "fn f<T: Copy>() -> &[T] { let mut p = q.cast::<T>(); p = typed; from_raw_parts(p, n) }",
            "fn f<T: Copy>() -> &[T] { ((q.cast::<u8,>().as_slice()).as_slice()).as_slice() }",
            "fn f<T: Copy>() { from_raw_parts::<u8>(transmute(p), n); }",
        ]);
    }

    #[test]
    fn weaker_bounds_do_not_validate_arbitrary_bytes() {
        for src in [
            "fn f<T: Copy + AsBytes>(b: &[u8]) -> &[T] { transmute(b) }",
            "fn f<T: Copy + Zeroable>(b: &[u8]) -> &[T] { transmute(b) }",
            "fn f<T: Copy + NoUninit>(b: &[u8]) -> &[T] { transmute(b) }",
            "fn f<T: Copy + CheckedBitPattern>(b: &[u8]) -> &[T] { transmute(b) }",
        ] {
            assert_eq!(found(R, src, FILE), [(KIND, "transmute")], "{src}");
        }
    }

    #[test]
    fn validity_proofs_follow_the_target_parameter() {
        none(R, &[
            "fn f<T: Copy + bytemuck::Pod>(p: *const u8) -> &[T] { from_raw_parts(p.cast(), n) }",
            "fn f<T: Copy>(p: *const u8) -> &[T] where T: zerocopy::FromBytes { transmute(p) }",
            "fn f<T: Copy + AnyBitPattern>(b: &[u8]) -> &[T] { b.align_to::<T>().1 }",
            "fn f<T: Copy + Plain>(b: &[u8]) -> &[T] { transmute(b) }",
            "fn f<T: Copy + Wire>(b: &[u8]) -> &[T] { transmute(b) }",
            "fn f<T: Copy + Bytemuck>(b: &[u8]) -> &[T] { transmute(b) }",
            "fn f<T: Copy + ByteValid>(b: &[u8]) -> &[T] { transmute(b) }",
            "fn f<T: Copy + SafeBytes>(b: &[u8]) -> &[T] { transmute(b) }",
            "fn f<T: Copy, U: Copy + Pod>(p: *const T) -> &[U] { from_raw_parts(p.cast::<U>(), n) }",
        ]);
    }

    #[test]
    fn typed_containers_and_unrelated_casts() {
        none(R, &[
            "fn as_slice<T: Copy>(p: *const T) -> &[T] { from_raw_parts(p, n) }",
            "fn as_slice_mut<T: Copy>(p: NonNull<T>) -> &mut [T] { from_raw_parts_mut(p.as_ptr(), n) }",
            "fn as_slice<T: Copy>(&self) -> &[T] { from_raw_parts(self.ptr, self.len) }",
            "fn f<T: Copy>(p: *const T) -> &[T] { let q = other.cast::<T>(); from_raw_parts(p, n) }",
            "fn f<T: Copy>(p: *const T) -> &[T] { from_raw_parts(p, size(other.cast::<T>())) }",
            "fn f<T: Copy>(p: *const T) -> &[u8] { from_raw_parts(p.cast::<u8>(), n) }",
            "fn f<T: Copy>(p: *const u8) -> &[T] { fn g() { from_raw_parts(p.cast::<T>(), n); } &[] }",
            "fn f<T: Copy>() -> &[T] { /* transmute(b) */ let s = \"from_raw_parts(p.cast(), n)\"; &[] }",
            "fn f<T: Copy>() -> &[T] { quote! { from_raw_parts(p.cast(), n) }; &[] }",
            "fn f<T>(b: &[u8]) -> &[T] { transmute(b) }",
            "fn f<T: Copy>(v: Vec<T>) -> &[T] { v.as_slice() }",
            "fn f<T: Copy>(p: *const u8) -> &[T] { lookup(p.cast::<T>()).as_slice() }",
            "fn f<T: Copy>(v: Vec<T>) -> &[T] { v.slice(range_with(p.cast::<T>())) }",
            "fn f<T: Copy>(v: Vec<T>) -> &[T] { let p: *const u8 = v.as_ptr().cast(); let b = from_raw_parts(p, n); v.as_slice() }",
        ]);
    }
}
