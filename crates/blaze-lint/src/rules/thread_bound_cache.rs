//! `blaze::thread_bound_cache` (docs/v2/plan/design/shared-memo.md): a struct field that is a
//! cache or a slot behind a thread-bound cell: `RefCell<`, `Cell<` or `UnsafeCell<` (any path
//! before it: `core::cell::RefCell<`) around a map, a set, a vec or an option (the last path
//! segment of the cell's first type argument is `Option`, `VecDeque`, or ends `Map`, `Set` or
//! `Vec`: `HashMap`, `AVec`, `blaze_hash::HashSet`).
//!
//! Such a field makes its struct `!Sync`, so every worker that reads it holds its own copy, or
//! one thread serves them all (the 16-worker cap of `blaze test`'s code making, test-serving.md,
//! was `Records`' `RefCell` caches). A value per key computed once is a `bstd::sync::Memo`
//! (shared by every thread, its compute checked pure by `bstd::sync::Immutable`); state that
//! changes per ask belongs to the asker (its frame, a `&mut` it is handed), not to a struct
//! every asker shares.
//!
//! The shape is read from tokens, in each struct's own unit: the fields of `struct S { .. }`
//! and `struct S(..);`, after their attributes and visibility. Not read: a cell around anything
//! else (`Cell<u32>`, a counter: not a cache), a cell in a local, an enum's or a union's fields,
//! a type alias (`type Cache = RefCell<HashMap<..>>;` then a field `Cache` is missed: the rule
//! sees spellings), and test code.
//!
//! Advice by default; a crate falls by the ratchet (the per-crate counts in shared-memo.md, to
//! be `tools/ratchets/thread-bound-caches.txt`) and, at zero, denies it
//! (`#![deny(blaze::thread_bound_cache)]`): blaze-ladder, blaze-scope, blaze-typeck and
//! blaze-cli's engine modules first.

use crate::rules::{Kind, Module, Sink, View};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::ThreadBoundCache,
    template: Template::ThreadBoundCache,
    name: "thread-bound-cache",
    lint: "thread_bound_cache",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "cell-field",
        message: "a cache in a thread-bound cell makes its struct `!Sync`: a value per key computed once is a \
                  `bstd::sync::Memo` (shared, its compute `Immutable`); state that changes per ask belongs to the \
                  asker (its frame or a `&mut` it is handed), not to a struct every asker shares",
    }],
    check,
};

const CELL_FIELD: u8 = 0;

/// The thread-bound cells.
const CELLS: [&str; 3] = ["RefCell", "Cell", "UnsafeCell"];

/// Fused single-pass entry point called from `Pass::on_word` on `struct` when `SAW_CELL` is set.
/// Returns `Some(close + 1)` to skip past the checked struct body.
#[inline]
pub(crate) fn check_struct_at(view: &View<'_>, sink: &mut Sink<'_, '_>, i: usize) -> Option<usize> {
    if let Some((open, braced)) = body_open(view, i + 1)
        && let Some(close) = view.closing(open)
    {
        fields(view, open, close, braced, sink);
        return Some(close + 1);
    }
    None
}

fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    let n = view.len();
    let mut i = 0;
    // Bounded: one turn per token; a struct's body jumps `i` past its close.
    while i < n {
        if view.is_ident(i, "struct")
            && let Some((open, braced)) = body_open(view, i + 1)
            && let Some(close) = view.closing(open)
        {
            fields(view, open, close, braced, sink);
            i = close;
        }
        i += 1;
    }
}

/// The `{` or `(` that opens the body of the struct whose name is at or after `from`, and
/// whether it is braced; none for a unit struct (`struct S;`). After a `where` only a `{` opens
/// it (`where F: Fn(u32) { .. }`: the parentheses are the bound's).
fn body_open(view: &View<'_>, from: usize) -> Option<(usize, bool)> {
    let mut k = from;
    let mut after_where = false;
    // Bounded: each turn moves `k` forward.
    while k < view.len() {
        if view.punct(k, b';') {
            return None;
        }
        if view.is_ident(k, "where") {
            after_where = true;
        }
        if view.punct(k, b'{') {
            return Some((k, true));
        }
        if view.punct(k, b'(') && !after_where {
            return Some((k, false));
        }
        k += 1;
    }
    None
}

/// Each field of the body `open..close`: reported when its type is a cell around a container.
fn fields(view: &View<'_>, open: usize, close: usize, braced: bool, sink: &mut Sink<'_, '_>) {
    let mut start = open + 1;
    // Bounded: each turn moves `start` past one field (its next top-level `,`).
    while start < close {
        let end = next_comma(view, start, close);
        let mut k = skip_attributes_and_visibility(view, start, end);
        let first = k;
        if braced {
            // `name :` (a single colon, not `::`).
            if view.ident(k).is_some() && view.punct(k + 1, b':') && !view.colons(k + 1) {
                k += 2;
            } else {
                start = end + 1;
                continue;
            }
        }
        if let Some(inner) = cell_around_container(view, k, end) {
            sink.report(view.span(first, inner), CELL_FIELD);
        }
        start = end + 1;
    }
}

/// The first `,` in `from..to` outside brackets and angle brackets, else `to`.
fn next_comma(view: &View<'_>, from: usize, to: usize) -> usize {
    let mut k = from;
    let mut angles = 0usize;
    // Bounded: each turn moves `k` forward; a bracket jumps to its close.
    while k < to {
        if view.punct(k, b',') && angles == 0 {
            return k;
        }
        if view.punct(k, b'<') {
            angles += 1;
        } else if view.punct(k, b'>') && !(k > 0 && view.punct(k - 1, b'-') && view.touching(k - 1)) {
            angles = angles.saturating_sub(1);
        } else if (view.punct(k, b'(') || view.punct(k, b'[') || view.punct(k, b'{'))
            && let Some(shut) = view.closing(k)
        {
            k = shut;
        }
        k += 1;
    }
    to
}

/// Past a field's `#[..]` attributes and its `pub`, `pub(crate)`, `pub(in path)`.
fn skip_attributes_and_visibility(view: &View<'_>, from: usize, to: usize) -> usize {
    let mut k = from;
    // Bounded: each turn moves `k` past one attribute, or ends.
    while k < to && view.punct(k, b'#') && view.punct(k + 1, b'[') {
        match view.closing(k + 1) {
            Some(shut) => k = shut + 1,
            None => return to,
        }
    }
    if view.is_ident(k, "pub") {
        k += 1;
        if view.punct(k, b'(')
            && let Some(shut) = view.closing(k)
        {
            k = shut + 1;
        }
    }
    k
}

/// Past `a::b::` path segments from `from`: the token of the last segment.
fn last_segment(view: &View<'_>, from: usize, to: usize) -> usize {
    let mut k = from;
    // Bounded: each turn moves `k` past one `ident ::`.
    while k + 2 < to && view.ident(k).is_some() && view.colons(k + 1) {
        k += 3;
    }
    k
}

/// When the type at `from` is `Cell<..>` (or `RefCell<`, `UnsafeCell<`, a path before it) whose
/// first argument is a container, that argument's last segment's token.
fn cell_around_container(view: &View<'_>, from: usize, to: usize) -> Option<usize> {
    let cell = last_segment(view, from, to);
    let word = view.ident(cell)?;
    if !CELLS.contains(&word) || !view.punct(cell + 1, b'<') {
        return None;
    }
    let inner = last_segment(view, cell + 2, to);
    container(view.ident(inner)?).then_some(inner)
}

/// A map, a set, a vec or an option, by its type's name.
fn container(name: &str) -> bool {
    name == "Option" || name == "VecDeque" || name.ends_with("Map") || name.ends_with("Set") || name.ends_with("Vec")
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, kinds, none};
    use crate::{Rule, Scope, TestBits};

    const R: Rule = Rule::ThreadBoundCache;

    #[test]
    fn a_cell_around_a_container_is_reported() {
        assert_eq!(
            found(R, "pub struct Records<'n> {\n    beginnings: RefCell<HashMap<[u8; 16], Option<ItemKey>, Alloc<'n>>>,\n}", FILE),
            [("cell-field", "beginnings: RefCell<HashMap")]
        );
        assert_eq!(kinds(R, "struct S { #[doc = \"x\"] pub(crate) seen: core::cell::Cell<Option<u32>> }"), ["cell-field"]);
        assert_eq!(kinds(R, "struct S { errors: RefCell<AVec<'static, u32>>, rows: UnsafeCell<blaze_hash::HashSet<u32>> }"), [
            "cell-field",
            "cell-field"
        ]);
        // A tuple struct; a field after one whose type has a comma inside its angles.
        assert_eq!(kinds(R, "struct S(Vec<u8>, RefCell<VecDeque<u8>>);"), ["cell-field"]);
        assert_eq!(kinds(R, "struct S { a: HashMap<u8, u8>, b: Cell<Option<u8>> }"), ["cell-field"]);
        // A `where` clause's parentheses are not a tuple body.
        assert_eq!(kinds(R, "struct S<F> where F: Fn(u32) { f: F, c: RefCell<Vec<u32>> }"), ["cell-field"]);
    }

    #[test]
    fn other_cells_and_the_shared_forms_are_not() {
        none(R, &[
            // A counter, not a cache: its removal from `CELLS`' match would not flip this.
            "struct S { n: Cell<u32> }",
            // The shared form.
            "struct S { beginnings: Memo<[u8; 16], Option<ItemKey>, Alloc<'static>> }",
            // A container of cells, a cell in a local, an enum's field.
            "struct S { slots: Vec<Cell<u8>> }",
            "fn f() { let seen: RefCell<Vec<u8>> = RefCell::new(Vec::new()); }",
            "enum E { A { c: RefCell<Vec<u8>> } }",
            // A unit struct, and a path that is not a field (`a::b` is not `a: b`).
            "struct S;",
            "struct S { a: u8 } fn g() { x::RefCell::<Vec<u8>>::new(); }",
        ]);
        // Test code: `exempt: TestBits::ANY` (set NONE and this flips).
        assert!(found(R, "struct S { c: RefCell<Vec<u8>> }", Scope::file(TestBits::CFG, false, false)).is_empty());
        // The control for the container test: `container` answering true for every name flips
        // the counter above; the cell list without `Cell` flips the second reported case.
    }
}
