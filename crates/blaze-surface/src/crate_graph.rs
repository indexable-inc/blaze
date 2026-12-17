//! The `CrateGraph` record: the crates of one build, each with its dependencies, its edition
//! and flags, and two bit matrices, the crates each one loads and the crates that load each
//! one, so a closure, a dependency test and the set of crates that can hold an impl are a row
//! read or an AND of rows.
//!
//! The crates are in dependency order: every crate after each crate it depends on, the ties
//! broken by [`CrateItemKey`]. That order is a function of the graph alone, so two builders of
//! one graph write equal bytes, and a walk in index order meets a crate's dependencies first.
//!
//! What a crate loads (its closure) is rustc's: itself, and every crate reached through its
//! dependencies, but never into a crate that loads only macros ([`CrateFlags::PROC_MACRO`])
//! nor through one. rustc resolves none of a proc-macro crate's dependencies into its
//! dependent's graph, and its metadata holds only its macros, so its impls, its lang items and
//! its own `std` are never the dependent's (`base_db::Crate::loads_only_macros`). The edge to
//! it is kept, with its name.
//!
//! The layout (`GraphRoot`, version 1):
//!
//! | field | holds |
//! |---|---|
//! | `crates` | `CrateRow` per crate in index order: key, its edges' run, edition (its year), flags |
//! | `edges` | `EdgeRow` per edge, each crate's run sorted by extern name: name's range, the dependency's index, flags |
//! | `names` | the extern names' bytes, UTF-8, back to back |
//! | `prefixes` | `PrefixRow` per crate sorted by key prefix: the prefix and the crate's index |
//! | `closure` | row `i`, `words` words: bit `j` when crate `i` loads crate `j` (`i` loads itself) |
//! | `dependents` | the transpose: bit `i` of row `j` when crate `i` loads crate `j` |
//!
//! The record is built here and read here; the lookups across it (`blaze_impls::candidates`,
//! `blaze_impls::lang_item`) are blaze-impls'.

use core::fmt;
#[cfg(test)]
use core::mem::offset_of;

use blaze_format::{FormatError, Part, Record, SchemaHash, Slice, Writer, WriterOpts, schema_of};
use blaze_id::{ContentId, CrateItemKey};
use blaze_own::{Alloc, Int};

use crate::scratch::ScratchVec;

use crate::column::{RecordBytes, field_at, wide};
use crate::kind::Edition;

/// The most crates a graph holds: each bit matrix is `n * n` bits, 8 MiB at this bound.
pub const MAX_CRATES: usize = 8192;

/// The longest extern name an edge holds, in bytes.
pub const MAX_EXTERN_NAME: usize = 255;

/// The most edges a graph holds.
const MAX_EDGES: usize = 1 << 20;

// The cycle walk shares the rank column with the topological sort.
const UNPLACED: u32 = u32::MAX;
const VISITED: u32 = UNPLACED - 1;
const _: () = assert!(MAX_CRATES <= wide(VISITED));

// The builder checks these limits before packing crate ranks, edge runs and
// name offsets. The reader's decreasing stack stores crate ranks in u16.
const _: () = assert!(MAX_CRATES <= blaze_own::blaze_int::Cast::<u16, usize>::widen(u16::MAX));
const _: () = assert!(words_for(MAX_CRATES) <= 128);
const _: () = assert!(MAX_EDGES <= wide(u32::MAX) / MAX_EXTERN_NAME);

/// An edition's year, as a crate row holds it.
const fn year_of(edition: Edition) -> u16 {
    match edition {
        Edition::E2015 => 2015,
        Edition::E2018 => 2018,
        Edition::E2021 => 2021,
        Edition::E2024 => 2024,
    }
}

/// The edition of a year a crate row holds; `None` for a year no edition is.
const fn edition_of_year(year: u16) -> Option<Edition> {
    match year {
        2015 => Some(Edition::E2015),
        2018 => Some(Edition::E2018),
        2021 => Some(Edition::E2021),
        2024 => Some(Edition::E2024),
        _ => None,
    }
}

/// A crate's place in one graph record: meaningful only with the record that gave it. A
/// view's methods index by it and panic on one past the graph's end, which only an index of
/// another graph can be.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct CrateIndex(u32);

impl CrateIndex {
    pub const fn get(self) -> u32 {
        self.0
    }

    const fn at(self) -> usize {
        wide(self.0)
    }

    /// The index at bit `at` of a row of this graph's ([`CrateGraphView::closure_row`],
    /// [`CrateGraphView::dependents_row`]): what a walk over a row gives.
    /// Positions beyond u32 stay out of range instead of aliasing a valid bit.
    pub const fn of_bit(at: usize) -> CrateIndex {
        CrateIndex(match blaze_own::blaze_int::len32(at) {
            Ok(index) => index,
            Err(_) => u32::MAX,
        })
    }
}

/// What a crate is, as far as the graph's readers ask.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct CrateFlags(u16);

impl CrateFlags {
    pub const NONE: CrateFlags = CrateFlags(0);
    /// A proc-macro crate: its dependents load its macros alone.
    pub const PROC_MACRO: CrateFlags = CrateFlags(1);
    /// A crate of the language (`core`, `alloc`, `std`, `proc_macro`, `test`: base-db's
    /// `CrateOrigin::Lang`): the crates that may hold incoherent inherent impls
    /// (`#[rustc_has_incoherent_inherent_impls]` types' and primitives').
    pub const LANG: CrateFlags = CrateFlags(1 << 1);
    /// A crate that may define lang items: a crate of the language, or one with
    /// `#![feature(lang_items)]`, from its roots. `blaze_impls::lang_item` reads these alone.
    pub const LANG_ITEMS: CrateFlags = CrateFlags(1 << 2);
    /// A crate that may write an inherent impl of a type it does not define: its root turns
    /// on `#![feature(rustc_attrs)]` (for `#[rustc_allow_incoherent_impl]`) or writes
    /// `#![rustc_coherence_is_core]`, from its roots. An inherent question about a built-in
    /// type, or a type marked `#[rustc_has_incoherent_inherent_impls]`, asks these crates.
    pub const INCOHERENT: CrateFlags = CrateFlags(1 << 3);

    const ALL: u16 = (1 << 4) - 1;

    pub const fn bits(self) -> u16 {
        self.0
    }

    pub const fn from_bits(bits: u16) -> Option<CrateFlags> {
        match bits & !CrateFlags::ALL {
            0 => Some(CrateFlags(bits)),
            _ => None,
        }
    }

    #[must_use]
    pub const fn union(self, other: CrateFlags) -> CrateFlags {
        CrateFlags(self.0 | other.0)
    }

    pub const fn contains(self, other: CrateFlags) -> bool {
        self.0 & other.0 == other.0
    }
}

/// An edge's marks: `blaze_units::schema::EdgeMarks`' two (`prelude`, `sysroot`, the one rule
/// being `EdgeFacts::marks`) and base-db's `private` (a dependency without `public = true`
/// under `-Zpublic-dependency`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct EdgeFlags(u16);

impl EdgeFlags {
    pub const NONE: EdgeFlags = EdgeFlags(0);
    /// In the dependent's extern prelude: nameable with no `extern crate`.
    pub const PRELUDE: EdgeFlags = EdgeFlags(1);
    /// Injected by the toolchain: a sysroot crate under a crate that is not one.
    pub const SYSROOT: EdgeFlags = EdgeFlags(1 << 1);
    /// A private dependency: its types may not appear in the dependent's public interface.
    pub const PRIVATE: EdgeFlags = EdgeFlags(1 << 2);

    const ALL: u16 = (1 << 3) - 1;

    pub const fn bits(self) -> u16 {
        self.0
    }

    pub const fn from_bits(bits: u16) -> Option<EdgeFlags> {
        match bits & !EdgeFlags::ALL {
            0 => Some(EdgeFlags(bits)),
            _ => None,
        }
    }

    #[must_use]
    pub const fn union(self, other: EdgeFlags) -> EdgeFlags {
        EdgeFlags(self.0 | other.0)
    }

    pub const fn contains(self, other: EdgeFlags) -> bool {
        self.0 & other.0 == other.0
    }
}

/// One dependency of a crate given to [`build_crate_graph`]: the crate depended on by its
/// key, the name the dependent's code calls it, and the edge's marks.
#[derive(Clone, Copy, Debug)]
pub struct DepInput<'a> {
    pub on: CrateItemKey,
    pub name: &'a str,
    pub flags: EdgeFlags,
}

/// One crate given to [`build_crate_graph`].
#[derive(Clone, Copy, Debug)]
pub struct CrateInput<'a> {
    pub key: CrateItemKey,
    pub edition: Edition,
    pub flags: CrateFlags,
    pub deps: &'a [DepInput<'a>],
}

/// Why crates are not a graph.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GraphError {
    TooManyCrates { count: usize },
    TooManyEdges { count: usize },
    /// A crate key whose first 8 bytes are zero: they mark a self shape with no definition
    /// ([`crate::SelfShape`]), so no item key may begin with them.
    ReservedPrefix { krate: CrateItemKey },
    /// One crate given twice.
    DuplicateCrate { krate: CrateItemKey },
    /// Two crates whose keys share their first 8 bytes, which every item key of each begins
    /// with: an item could not be told to be of one or the other.
    PrefixClash { first: CrateItemKey, second: CrateItemKey },
    /// A dependency on a crate not given.
    UnknownDependency { krate: CrateItemKey, on: CrateItemKey },
    SelfDependency { krate: CrateItemKey },
    /// A cycle of dependencies through `krate`, the crate of least key left on one.
    Cycle { krate: CrateItemKey },
    /// An extern name that is empty or longer than [`MAX_EXTERN_NAME`].
    ExternName { krate: CrateItemKey, on: CrateItemKey, len: usize },
    /// Two dependencies of `krate` by one name.
    DuplicateExternName { krate: CrateItemKey, first: CrateItemKey, second: CrateItemKey },
}

impl fmt::Display for GraphError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            GraphError::TooManyCrates { count } => {
                write!(f, "a crate graph of {count} crates, past its bound of {MAX_CRATES}")
            }
            GraphError::TooManyEdges { count } => {
                write!(f, "a crate graph of {count} edges, past its bound of {MAX_EDGES}")
            }
            GraphError::ReservedPrefix { krate } => write!(
                f,
                "the crate key {krate:x} begins with 8 zero bytes, which mark a self shape with no definition"
            ),
            GraphError::DuplicateCrate { krate } => {
                write!(f, "the crate {krate:x} is given to the crate graph twice")
            }
            GraphError::PrefixClash { first, second } => write!(
                f,
                "the crates {first:x} and {second:x} share their key's first 8 bytes, which their item keys begin with"
            ),
            GraphError::UnknownDependency { krate, on } => {
                write!(f, "the crate {krate:x} depends on {on:x}, which is not in the graph")
            }
            GraphError::SelfDependency { krate } => write!(f, "the crate {krate:x} depends on itself"),
            GraphError::Cycle { krate } => {
                write!(f, "the crate {krate:x} is on a cycle of dependencies")
            }
            GraphError::ExternName { krate, on, len } => write!(
                f,
                "the crate {krate:x} names its dependency {on:x} by {len} bytes: a name is 1 to {MAX_EXTERN_NAME}"
            ),
            GraphError::DuplicateExternName { krate, first, second } => write!(
                f,
                "the crate {krate:x} names its dependencies {first:x} and {second:x} by one name"
            ),
        }
    }
}

impl core::error::Error for GraphError {}

blaze_format::record! {
    #[derive(Clone, Copy, Debug)]
    struct CrateRow: 1 {
        key: ContentId,
        edges_at: u32,
        edges_len: u32,
        edition: u16,
        flags: u16,
    }
}

blaze_format::record! {
    #[derive(Clone, Copy, Debug)]
    struct EdgeRow: 1 {
        name_at: u32,
        name_len: u32,
        dep: u32,
        flags: u32,
    }
}

blaze_format::record! {
    #[derive(Clone, Copy, Debug)]
    struct PrefixRow: 1 {
        prefix: [u8; 8],
        index: u32,
    }
}

blaze_format::record! {
    #[derive(Clone, Copy)]
    struct GraphRoot: 1 {
        crates: Slice<CrateRow>,
        edges: Slice<EdgeRow>,
        names: Slice<u8>,
        prefixes: Slice<PrefixRow>,
        closure: Slice<u64>,
        dependents: Slice<u64>,
        words: u32,
    }
}

type GraphRootOffsets = crate::RecordOffsets<
    GraphRoot, { blaze_format::declared::Reflected::<GraphRoot>::COUNT },
>;

/// The schema a crate graph buffer's header names.
pub const GRAPH_SCHEMA: SchemaHash =
    schema_of(&[Part::Str("CrateGraph"), Part::U64(1), Part::Schema(GraphRoot::SCHEMA)]);

/// Words in a row of `bits` bits.
pub(crate) const fn words_for(bits: usize) -> usize {
    bits / 64 + if bits % 64 == 0 { 0 } else { 1 }
}

/// The slice a field `offset` bytes into a record at `record_at` holds of `len` values at
/// `target`.
pub(crate) fn slice_field<T>(record_at: u64, offset: usize, target: u64, len: usize) -> Slice<T> {
    Slice::between(field_at(record_at, offset), target, len)
}

/// The graph of `crates`, in any order, as one buffer in `alloc`: equal bytes for every order
/// of the same crates and of each crate's dependencies.
pub fn build_crate_graph<'a>(
    crates: &[CrateInput<'_>],
    alloc: Alloc<'a>,
) -> Result<RecordBytes<'a>, GraphError> {
    with alloc = alloc {
        build_graph(crates)
    }
}

fn build_graph<'a>(crates: &[CrateInput<'_>]) -> Result<RecordBytes<'a>, GraphError>
    using alloc: Alloc<'a>
{
    let n = crates.len();
    if n > MAX_CRATES {
        return Err(GraphError::TooManyCrates { count: n });
    }
    let edge_count = crates.iter().try_fold(0usize, |total, krate| {
        total.checked_add(krate.deps.len()).ok_or(GraphError::TooManyEdges { count: usize::MAX })
    })?;
    if edge_count > MAX_EDGES {
        return Err(GraphError::TooManyEdges { count: edge_count });
    }
    // The crates by key: input places sorted by key, which sorts them by prefix as well.
    let mut by_key: ScratchVec<'a, u32> = ScratchVec::with_capacity_in(n, alloc);
    by_key.extend_from_iter(0..n.truncate_to::<u32>());
    by_key.sort_unstable_by_key(|&p| crates[wide(p)].key);
    for &p in by_key.iter() {
        let krate = crates[wide(p)].key;
        if krate.prefix() == [0; 8] {
            return Err(GraphError::ReservedPrefix { krate });
        }
    }
    for pair in by_key.windows(2) {
        let (first, second) = (crates[wide(pair[0])].key, crates[wide(pair[1])].key);
        if first == second {
            return Err(GraphError::DuplicateCrate { krate: first });
        }
        if first.prefix() == second.prefix() {
            return Err(GraphError::PrefixClash { first, second });
        }
    }
    let mut rank = ScratchVec::from_elem_in(0u32, n, alloc);
    for (r, &p) in by_key.iter().enumerate() {
        rank[wide(p)] = r.truncate_to::<u32>();
    }
    let place_of = |key: CrateItemKey| {
        by_key
            .binary_search_by_key(&key, |&p| crates[wide(p)].key)
            .ok()
            .map(|r| wide(by_key[r]))
    };
    // Each edge's target, by input place, in each crate's run of `starts`.
    let mut starts = ScratchVec::from_elem_in(0usize, n + 1, alloc);
    let mut targets: ScratchVec<'a, u32> = ScratchVec::with_capacity_in(edge_count, alloc);
    for (p, krate) in crates.iter().enumerate() {
        starts[p] = targets.len();
        for dep in krate.deps {
            let Some(q) = place_of(dep.on) else {
                return Err(GraphError::UnknownDependency { krate: krate.key, on: dep.on });
            };
            if q == p {
                return Err(GraphError::SelfDependency { krate: krate.key });
            }
            if dep.name.is_empty() || dep.name.len() > MAX_EXTERN_NAME {
                return Err(GraphError::ExternName { krate: krate.key, on: dep.on, len: dep.name.len() });
            }
            targets.push(q.truncate_to::<u32>());
        }
    }
    starts[n] = targets.len();
    // Who depends on each crate, by input place: the reverse edges, as runs.
    let mut rev_starts = ScratchVec::from_elem_in(0usize, n + 1, alloc);
    for &q in targets.iter() {
        rev_starts[wide(q) + 1] += 1;
    }
    for q in 0..n {
        rev_starts[q + 1] += rev_starts[q];
    }
    let mut rev_fill = ScratchVec::from_slice_in(&rev_starts, alloc);
    let mut rev = ScratchVec::from_elem_in(0u32, targets.len(), alloc);
    for p in 0..n {
        for &q in &targets[starts[p]..starts[p + 1]] {
            rev[rev_fill[wide(q)]] = p.truncate_to::<u32>();
            rev_fill[wide(q)] += 1;
        }
    }
    // Kahn's order, the ready crate of least key first: a bit per rank.
    let mut remaining = ScratchVec::from_elem_in(0usize, n, alloc);
    let mut ready = ScratchVec::from_elem_in(0u64, words_for(n), alloc);
    // One bit per nonempty word, so finding the least ready rank takes two bit scans.
    let mut ready_words = 0u128;
    for p in 0..n {
        remaining[p] = starts[p + 1] - starts[p];
        if remaining[p] == 0 {
            let r = wide(rank[p]);
            ready[r / 64] |= 1 << (r % 64);
            ready_words |= 1u128 << (r / 64);
        }
    }
    let mut index = ScratchVec::from_elem_in(UNPLACED, n, alloc);
    let mut order: ScratchVec<'a, u32> = ScratchVec::with_capacity_in(n, alloc);
    for i in 0..n {
        if ready_words == 0 {
            // Kahn also leaves acyclic dependents of cycles. Find the nontrivial
            // strongly connected components of the remainder with two iterative
            // DFS passes, reusing the builder's stack, cursors and finish list.
            let stack = &mut order;
            let cursor = &mut remaining;
            let finish = &mut rev_fill;
            stack.clear();
            cursor.copy_from_slice(&starts[..n]);
            finish.clear();
            for &root in by_key.iter() {
                if index[wide(root)] != UNPLACED {
                    continue;
                }
                index[wide(root)] = VISITED;
                stack.push(root);
                while let Some(&top) = stack.last() {
                    let p = wide(top);
                    if cursor[p] == starts[p + 1] {
                        finish.push(p);
                        let _ = stack.pop();
                    } else {
                        let dep = targets[cursor[p]];
                        cursor[p] += 1;
                        if index[wide(dep)] == UNPLACED {
                            index[wide(dep)] = VISITED;
                            stack.push(dep);
                        }
                    }
                }
            }
            // At least one crate remains. The first to finish has an edge
            // to a remaining crate, necessarily an ancestor still on the stack.
            let mut krate = crates[finish[0]].key;
            for &root in finish.iter().rev() {
                if index[root] != VISITED {
                    continue;
                }
                index[root] = 0;
                stack.push(root.truncate_to::<u32>());
                while let Some(top) = stack.pop() {
                    let p = wide(top);
                    for &other in &rev[rev_starts[p]..rev_starts[p + 1]] {
                        let q = wide(other);
                        if index[q] == VISITED {
                            // Discovering a second member proves both are cyclic.
                            krate = krate.min(crates[root].key).min(crates[q].key);
                            index[q] = 0;
                            stack.push(other);
                        }
                    }
                }
            }
            return Err(GraphError::Cycle { krate });
        }
        let word = wide(ready_words.trailing_zeros());
        let r = word * 64 + wide(ready[word].trailing_zeros());
        ready[word] &= ready[word] - 1;
        if ready[word] == 0 {
            ready_words &= ready_words - 1;
        }
        let p = wide(by_key[r]);
        index[p] = i.truncate_to::<u32>();
        order.push(p.truncate_to::<u32>());
        for &d in &rev[rev_starts[p]..rev_starts[p + 1]] {
            let d = wide(d);
            remaining[d] -= 1;
            if remaining[d] == 0 {
                let r = wide(rank[d]);
                ready[r / 64] |= 1 << (r % 64);
                ready_words |= 1u128 << (r / 64);
            }
        }
    }
    // The rows, the edges and the names, in index order.
    let mut crate_rows: ScratchVec<'a, CrateRow> = ScratchVec::with_capacity_in(n, alloc);
    let mut edge_rows: ScratchVec<'a, EdgeRow> = ScratchVec::with_capacity_in(edge_count, alloc);
    let mut names: ScratchVec<'a, u8> = ScratchVec::new_in(alloc);
    let mut slots: ScratchVec<'a, usize> = ScratchVec::new_in(alloc);
    for &p in order.iter() {
        let krate = &crates[wide(p)];
        slots.clear();
        slots.extend_from_iter(0..krate.deps.len());
        let target_index = |slot: usize| index[wide(targets[starts[wide(p)] + slot])];
        slots.sort_unstable_by(|&a, &b| {
            (krate.deps[a].name.as_bytes(), target_index(a))
                .cmp(&(krate.deps[b].name.as_bytes(), target_index(b)))
        });
        for pair in slots.windows(2) {
            if krate.deps[pair[0]].name == krate.deps[pair[1]].name {
                return Err(GraphError::DuplicateExternName {
                    krate: krate.key,
                    first: krate.deps[pair[0]].on,
                    second: krate.deps[pair[1]].on,
                });
            }
        }
        crate_rows.push(CrateRow {
            key: krate.key.0,
            edges_at: edge_rows.len().truncate_to::<u32>(),
            edges_len: slots.len().truncate_to::<u32>(),
            edition: year_of(krate.edition),
            flags: krate.flags.bits(),
        });
        for &slot in slots.iter() {
            let dep = &krate.deps[slot];
            edge_rows.push(EdgeRow {
                name_at: names.len().truncate_to::<u32>(),
                name_len: dep.name.len().truncate_to::<u32>(),
                dep: target_index(slot),
                flags: u32::from(dep.flags.bits()),
            });
            names.extend_from_slice(dep.name.as_bytes());
        }
    }
    // What each crate loads, its dependencies' rows before its own; and the transpose.
    let words = words_for(n);
    let mut closure = ScratchVec::from_elem_in(0u64, n * words, alloc);
    for i in 0..n {
        let (done, rest) = closure.split_at_mut(i * words);
        let row = &mut rest[..words];
        let edges = &edge_rows[wide(crate_rows[i].edges_at)..][..wide(crate_rows[i].edges_len)];
        fill_closure(row, i, &crate_rows, edges, done);
    }
    let mut dependents = ScratchVec::from_elem_in(0u64, n * words, alloc);
    for i in 0..n {
        for j in (Members { words: &closure[i * words..(i + 1) * words], at: 0, bits: 0 }) {
            dependents[j.at() * words + i / 64] |= 1 << (i % 64);
        }
    }
    let mut prefix_rows: ScratchVec<'a, PrefixRow> = ScratchVec::with_capacity_in(n, alloc);
    prefix_rows.extend_from_iter(by_key.iter().map(|&p| PrefixRow {
        prefix: crates[wide(p)].key.prefix(),
        index: index[wide(p)],
    }));

    let mut out = Writer::new(WriterOpts { schema: GRAPH_SCHEMA, alloc: alloc, capacity: None });
    let names_at = out.push_slice(&names);
    let edges_at = out.push_slice(&edge_rows);
    let crates_at = out.push_slice(&crate_rows);
    let prefixes_at = out.push_slice(&prefix_rows);
    let closure_at = out.push_slice(&closure);
    let dependents_at = out.push_slice(&dependents);
    let at = out.next::<GraphRoot>();
    let root = GraphRoot {
        crates: slice_field(at, const { GraphRootOffsets::field("crates") }, crates_at, crate_rows.len()),
        edges: slice_field(at, const { GraphRootOffsets::field("edges") }, edges_at, edge_rows.len()),
        names: slice_field(at, const { GraphRootOffsets::field("names") }, names_at, names.len()),
        prefixes: slice_field(at, const { GraphRootOffsets::field("prefixes") }, prefixes_at, prefix_rows.len()),
        closure: slice_field(at, const { GraphRootOffsets::field("closure") }, closure_at, closure.len()),
        dependents: slice_field(at, const { GraphRootOffsets::field("dependents") }, dependents_at, dependents.len()),
        words: words.truncate_to::<u32>(),
    };
    let written = out.push(&root);
    debug_assert_eq!(written, at);
    Ok(out.finish(at))
}

/// Compute a row from already established rows. Both callers bound the matrix by
/// MAX_CRATES and establish that every dependency precedes i.
fn fill_closure(row: &mut [u64], i: usize, crates: &[CrateRow], edges: &[EdgeRow], done: &[u64]) {
    let words = row.len();
    row[i / 64] |= 1 << (i % 64);
    for edge in edges {
        let t = wide(edge.dep);
        if !CrateFlags(crates[t].flags).contains(CrateFlags::PROC_MACRO) {
            for (it, from) in row.iter_mut().zip(&done[t * words..][..words]) {
                *it |= *from;
            }
        }
    }
}

/// One dependency as the graph holds it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DepEdge<'a> {
    pub on: CrateIndex,
    pub name: &'a str,
    pub flags: EdgeFlags,
}

/// The crates of a bit row, in index order.
#[derive(Clone, Debug)]
pub struct Members<'a> {
    words: &'a [u64],
    /// The next word to load.
    at: usize,
    /// What is left of the word before `at`.
    bits: u64,
}

impl Iterator for Members<'_> {
    type Item = CrateIndex;

    fn next(&mut self) -> Option<CrateIndex> {
        loop {
            if self.bits != 0 {
                let bit = self.bits.trailing_zeros();
                self.bits &= self.bits - 1;
                return Some(CrateIndex(((self.at - 1) * 64).truncate_to::<u32>() + bit));
            }
            self.bits = *self.words.get(self.at)?;
            self.at += 1;
        }
    }
}

/// A crate graph read in place, its every index checked once when read: what a view's
/// methods read is in bounds.
#[derive(Clone, Copy, Debug)]
pub struct CrateGraphView<'a> {
    crates: &'a [CrateRow],
    edges: &'a [EdgeRow],
    names: &'a [u8],
    prefixes: &'a [PrefixRow],
    closure: &'a [u64],
    dependents: &'a [u64],
    words: usize,
}

impl<'a> CrateGraphView<'a> {
    /// The graph in `buffer`, which [`build_crate_graph`] wrote: its schema and layout
    /// checked, and every index and name in it.
    pub fn read(buffer: &'a [u8]) -> Result<CrateGraphView<'a>, FormatError> {
        let root = blaze_format::open_as::<GraphRoot>(buffer, GRAPH_SCHEMA)?;
        let at = blaze_format::header(buffer)?.root;
        let bad = |what: &'static str| FormatError::Invalid { at, what };
        let mut layout = crate::column::Layout::new(buffer);
        let view = CrateGraphView {
            names: layout.pushed(&root.names)?,
            edges: layout.pushed(&root.edges)?,
            crates: layout.pushed(&root.crates)?,
            prefixes: layout.pushed(&root.prefixes)?,
            closure: layout.pushed(&root.closure)?,
            dependents: layout.pushed(&root.dependents)?,
            words: wide(root.words),
        };
        layout.finish::<GraphRoot>()?;
        let n = view.crates.len();
        if n > MAX_CRATES || view.words != words_for(n) {
            return Err(bad("a crate graph whose row width is not its crates'"));
        }
        if view.edges.len() > MAX_EDGES {
            return Err(bad("too many edges in a crate graph"));
        }
        let cells = n.checked_mul(view.words).ok_or(bad("crate graph matrix size overflow"))?;
        if view.closure.len() != cells || view.dependents.len() != cells {
            return Err(bad("a crate graph whose bit matrices are not n by n"));
        }
        if view.prefixes.len() != n {
            return Err(bad("a crate graph with a prefix row count that is not its crates'"));
        }
        let mut next_edge = 0usize;
        let mut next_name = 0usize;
        let mut loaded = 0usize;
        // A decreasing stack of keys finds the nearest earlier crate with a larger
        // key in amortized constant time. Each index is below MAX_CRATES.
        let mut larger = [0u16; MAX_CRATES];
        let mut depth = 0usize;
        for (i, krate) in view.crates.iter().enumerate() {
            if edition_of_year(krate.edition).is_none() {
                return Err(bad("a crate of an edition blaze does not know"));
            }
            if CrateFlags::from_bits(krate.flags).is_none() {
                return Err(bad("a crate with flags blaze does not know"));
            }
            if wide(krate.edges_at) != next_edge {
                return Err(bad("crate runs do not partition the edges"));
            }
            let end = next_edge.checked_add(wide(krate.edges_len)).ok_or(bad("edge run overflow"))?;
            let edges = view.edges.get(next_edge..end).ok_or(bad("edge run past the table"))?;
            next_edge = end;
            let mut previous: Option<&[u8]> = None;
            let mut ready_at = 0usize;
            for edge in edges {
                if wide(edge.dep) >= i {
                    return Err(bad("an edge to a crate not before its dependent"));
                }
                ready_at = ready_at.max(wide(edge.dep) + 1);
                if edge.flags & !u32::from(EdgeFlags::ALL) != 0 {
                    return Err(bad("an edge with flags blaze does not know"));
                }
                if wide(edge.name_at) != next_name
                    || !(1..=MAX_EXTERN_NAME).contains(&wide(edge.name_len))
                {
                    return Err(bad("invalid extern name run"));
                }
                let end = next_name.checked_add(wide(edge.name_len)).ok_or(bad("extern name overflow"))?;
                let name = view.names.get(next_name..end).ok_or(bad("extern name past the table"))?;
                next_name = end;
                if core::str::from_utf8(name).is_err() {
                    return Err(bad("an extern name that is not UTF-8"));
                }
                if previous.map_or(false, |last| last >= name) {
                    return Err(bad("extern names not sorted strictly"));
                }
                previous = Some(name);
            }
            while depth != 0 && view.crates[usize::from(larger[depth - 1])].key < krate.key {
                depth -= 1;
            }
            if depth != 0 && usize::from(larger[depth - 1]) >= ready_at {
                return Err(bad("a ready crate skipped in key order"));
            }
            larger[depth] = i.truncate_to::<u16>();
            depth += 1;

            let index = CrateIndex::of_bit(i);
            let mut expected = [0u64; words_for(MAX_CRATES)];
            let row = &mut expected[..view.words];
            fill_closure(row, i, view.crates, edges, view.closure);
            if view.closure_row(index) != &*row {
                return Err(bad("crate closure disagrees with dependencies"));
            }
            // Only enumerate established bits. Check inclusion and equal cardinality
            // (at most MAX_CRATES squared), so even extra padding bits are refused.
            for dep in view.closure(index) {
                if view.dependents_row(dep)[i / 64] & (1 << (i % 64)) == 0 {
                    return Err(bad("a missing dependent in the transpose"));
                }
                loaded += 1;
            }
        }
        if next_edge != view.edges.len() || next_name != view.names.len() {
            return Err(bad("unclaimed edges or extern name bytes"));
        }
        if loaded != view.dependents.iter().map(|word| wide(word.count_ones())).sum::<usize>() {
            return Err(bad("an extra dependent in the transpose"));
        }
        for pair in view.prefixes.windows(2) {
            if pair[0].prefix >= pair[1].prefix {
                return Err(bad("prefix rows not sorted strictly"));
            }
        }
        for row in view.prefixes {
            if row.prefix == [0; 8] {
                return Err(bad("a reserved crate prefix"));
            }
            match view.crates.get(wide(row.index)) {
                Some(krate) if CrateItemKey(krate.key).prefix() == row.prefix => {}
                Some(_) | None => return Err(bad("a prefix row naming a crate of another prefix")),
            }
        }
        Ok(view)
    }

    /// How many crates the graph has.
    pub fn len(&self) -> usize {
        self.crates.len()
    }

    pub fn is_empty(&self) -> bool {
        self.crates.is_empty()
    }

    /// Every crate, in index order: each after the crates it depends on.
    pub fn crates(&self) -> impl Iterator<Item = CrateIndex> + 'static {
        (0..self.crates.len().truncate_to::<u32>()).map(CrateIndex)
    }

    pub fn key(&self, of: CrateIndex) -> CrateItemKey {
        CrateItemKey(self.crates[of.at()].key)
    }

    pub fn edition(&self, of: CrateIndex) -> Edition {
        match edition_of_year(self.crates[of.at()].edition) {
            Some(edition) => edition,
            None => unreachable!("an edition checked when the graph was read"),
        }
    }

    pub fn flags(&self, of: CrateIndex) -> CrateFlags {
        CrateFlags(self.crates[of.at()].flags)
    }

    /// The crate's dependencies, sorted by extern name.
    pub fn deps(&self, of: CrateIndex) -> impl Iterator<Item = DepEdge<'a>> + 'a {
        let krate = self.crates[of.at()];
        let (names, edges): (&'a [u8], &'a [EdgeRow]) = (self.names, self.edges);
        edges[wide(krate.edges_at)..][..wide(krate.edges_len)].iter().map(move |edge| {
            let bytes = &names[wide(edge.name_at)..][..wide(edge.name_len)];
            let name = match core::str::from_utf8(bytes) {
                Ok(name) => name,
                Err(_) => unreachable!("a name checked when the graph was read"),
            };
            DepEdge { on: CrateIndex(edge.dep), name, flags: EdgeFlags(edge.flags.truncate_to::<u16>()) }
        })
    }

    /// The crate whose key begins with `prefix`: what an item key's crate is found by.
    pub fn crate_of_prefix(&self, prefix: [u8; 8]) -> Option<CrateIndex> {
        let at = self.prefixes.binary_search_by(|row| row.prefix.cmp(&prefix)).ok()?;
        Some(CrateIndex(self.prefixes[at].index))
    }

    /// The crate of key `key`.
    pub fn index_of(&self, key: CrateItemKey) -> Option<CrateIndex> {
        self.crate_of_prefix(key.prefix()).filter(|&it| self.key(it) == key)
    }

    /// The bit row of what `of` loads, [`CrateGraphView::closure`] as words (bit `j` for
    /// [`CrateIndex::of_bit`]`(j)`): what a lookup ANDs with other rows.
    pub fn closure_row(&self, of: CrateIndex) -> &'a [u64] {
        let closure: &'a [u64] = self.closure;
        &closure[of.at() * self.words..][..self.words]
    }

    /// The bit row of the crates that load `of`, [`CrateGraphView::dependents`] as words.
    pub fn dependents_row(&self, of: CrateIndex) -> &'a [u64] {
        let dependents: &'a [u64] = self.dependents;
        &dependents[of.at() * self.words..][..self.words]
    }

    /// What `of` loads: itself and every crate reached through its dependencies, never into a
    /// proc-macro crate nor through one; in index order.
    pub fn closure(&self, of: CrateIndex) -> Members<'a> {
        Members { words: self.closure_row(of), at: 0, bits: 0 }
    }

    /// The crates that load `of`, itself among them, in index order.
    pub fn dependents(&self, of: CrateIndex) -> Members<'a> {
        Members { words: self.dependents_row(of), at: 0, bits: 0 }
    }

    /// Whether `a` loads `b`: true for `a == b`.
    pub fn depends_on(&self, a: CrateIndex, b: CrateIndex) -> bool {
        self.closure_row(a)[b.at() / 64] & (1 << (b.at() % 64)) != 0
    }
}

#[cfg(test)]
mod tests {
    use super::{
        ContentId, CrateFlags, CrateGraphView, CrateIndex, CrateInput, CrateItemKey, CrateRow,
        DepInput, EdgeFlags, EdgeRow, Edition, GraphError, GraphRoot, PrefixRow, build_crate_graph,
        offset_of,
    };
    use crate::column::{at_of, at_of_record};
    use blaze_format::Aligned;
    use core::num::TryFromIntError;

    fn graph() -> Aligned {
        let key = |n| CrateItemKey(ContentId([n; 32]));
        let deps = [
            DepInput { on: key(1), name: "a", flags: EdgeFlags::NONE },
            DepInput { on: key(2), name: "b", flags: EdgeFlags::NONE },
        ];
        let input = [
            CrateInput { key: key(1), edition: Edition::E2021, flags: CrateFlags::NONE, deps: &[] },
            CrateInput { key: key(2), edition: Edition::E2021, flags: CrateFlags::PROC_MACRO, deps: &[] },
            CrateInput { key: key(3), edition: Edition::E2021, flags: CrateFlags::NONE, deps: &deps },
            CrateInput { key: key(4), edition: Edition::E2021, flags: CrateFlags::NONE, deps: &deps[..1] },
        ];
        let Ok(bytes) = build_crate_graph(&input, blaze_own::testing::heap().alloc()) else {
            panic!("failed to build the four-crate graph");
        };
        Aligned::copy_from(&bytes)
    }

    fn reject(bytes: &[u8], at: usize, replacement: &[u8]) {
        let mut corrupt = bytes.to_vec();
        corrupt[at..at + replacement.len()].copy_from_slice(replacement);
        assert!(CrateGraphView::read(&Aligned::copy_from(&corrupt)).is_err(), "accepted edit at {at}");
    }

    #[test]
    fn cycle_reports_the_least_cyclic_crate_even_with_smaller_blocked_dependents() {
        let key = |n| CrateItemKey(ContentId([n; 32]));
        // 1 -> 5 <-> 4, 3 <-> 2. Crate 1 is blocked but on neither cycle.
        let edges = [5, 3, 2, 5, 4].map(|n| DepInput { on: key(n), name: "dep", flags: EdgeFlags::NONE });
        let mut input = [1, 2, 3, 4, 5].map(|n| CrateInput {
            key: key(n),
            edition: Edition::E2021,
            flags: CrateFlags::NONE,
            deps: core::slice::from_ref(&edges[usize::from(n - 1)]),
        });
        for _ in 0..2 {
            let result = build_crate_graph(&input, blaze_own::testing::heap().alloc());
            let Err(error) = result else { panic!("accepted a cyclic graph") };
            assert_eq!(error, GraphError::Cycle { krate: key(2) });
            input.reverse();
        }
    }

    #[test]
    fn empty_graph_still_has_canonical_column_offsets() {
        let Ok(bytes) = build_crate_graph(&[], blaze_own::testing::heap().alloc()) else {
            panic!("failed to build the empty graph");
        };
        let bytes = Aligned::copy_from(&bytes);
        let Ok(view) = CrateGraphView::read(&bytes) else { panic!("failed to read the empty graph") };
        assert!(view.is_empty());
        let Ok(header) = blaze_format::header(&bytes) else { panic!("failed to read graph header") };
        let Ok(root) = usize::try_from(header.root) else { panic!("root offset exceeds usize") };
        reject(&bytes, root + offset_of!(GraphRoot, edges), &i32::MAX.to_le_bytes());
    }

    #[test]
    fn graph_requires_exact_layout_and_partitions() -> Result<(), TryFromIntError> {
        let bytes = graph();
        let Ok(view) = CrateGraphView::read(&bytes) else { panic!("failed to read graph") };
        for end in 0..bytes.len() {
            assert!(CrateGraphView::read(&bytes[..end]).is_err());
        }
        let mut longer = bytes.to_vec();
        longer.extend_from_slice(&[0; blaze_format::ALIGN]);
        let len = u64::try_from(longer.len())?;
        let len_at = offset_of!(blaze_format::Header, len);
        longer[len_at..len_at + 8].copy_from_slice(&len.to_le_bytes());
        assert!(CrateGraphView::read(&Aligned::copy_from(&longer)).is_err());
        let Ok(header) = blaze_format::header(&bytes) else { panic!("failed to read graph header") };
        let root = usize::try_from(header.root)?;
        reject(&bytes, root + offset_of!(GraphRoot, words), &u32::MAX.to_le_bytes());
        reject(&bytes, root + offset_of!(GraphRoot, names) + 4, &u32::MAX.to_le_bytes());
        reject(&bytes, root + offset_of!(GraphRoot, names) + 4, &4u32.to_le_bytes());
        let field = root + offset_of!(GraphRoot, dependents);
        let closure = i32::try_from(at_of_record(&view.closure[0], &bytes))?;
        reject(&bytes, field, &(closure - i32::try_from(field)?).to_le_bytes());
        let last = usize::try_from(at_of_record(&view.crates[3], &bytes))?;
        for start in [0u32, 1, 3, u32::MAX] {
            reject(&bytes, last + offset_of!(CrateRow, edges_at), &start.to_le_bytes());
        }
        for len in [0u32, u32::MAX] {
            reject(&bytes, last + offset_of!(CrateRow, edges_len), &len.to_le_bytes());
        }
        let second = usize::try_from(at_of_record(&view.edges[1], &bytes))?;
        for start in [0u32, 2, u32::MAX] {
            reject(&bytes, second + offset_of!(EdgeRow, name_at), &start.to_le_bytes());
        }
        for len in [0u32, 2, 256, u32::MAX] {
            reject(&bytes, second + offset_of!(EdgeRow, name_len), &len.to_le_bytes());
        }
        let names_at = usize::try_from(at_of(view.names, &bytes))?;
        for names in [b"aa", b"ba", b"a\xff"] {
            reject(&bytes, names_at, names);
        }
        Ok(())
    }

    #[test]
    fn transitive_loads_cross_word_boundaries() -> Result<(), TryFromIntError> {
        let key = |n| CrateItemKey(ContentId([n; 32]));
        let mut input: [CrateInput<'_>; 65] = core::array::from_fn(|i| {
            let Ok(id) = u8::try_from(i + 1) else { panic!("crate number exceeds u8") };
            CrateInput { key: key(id), edition: Edition::E2021, flags: CrateFlags::NONE, deps: &[] }
        });
        let first = [DepInput { on: key(1), name: "first", flags: EdgeFlags::NONE }];
        let second = [DepInput { on: key(2), name: "second", flags: EdgeFlags::NONE }];
        input[1].deps = &first;
        input[64].deps = &second;
        let Ok(bytes) = build_crate_graph(&input, blaze_own::testing::heap().alloc()) else {
            panic!("failed to build the 65-crate graph");
        };
        let bytes = Aligned::copy_from(&bytes);
        let Ok(view) = CrateGraphView::read(&bytes) else { panic!("failed to read graph") };
        let loads = view.closure_row(CrateIndex(64));
        let loaded_by = view.dependents_row(CrateIndex(0));
        assert_eq!(loads, &[3, 1]);
        assert_eq!(loaded_by, &[3, 1]);
        // Dropping just the transitive edge in both matrices preserves the transpose.
        let mut shortened = bytes.to_vec();
        shortened[usize::try_from(at_of_record(&loads[0], &bytes))?] = 2;
        reject(&shortened, usize::try_from(at_of_record(&loaded_by[1], &bytes))?, &[0]);
        Ok(())
    }

    #[test]
    fn graph_rejects_bad_tags_indices_order_and_matrices() -> Result<(), TryFromIntError> {
        let bytes = graph();
        let Ok(view) = CrateGraphView::read(&bytes) else { panic!("failed to read graph") };
        let first = usize::try_from(at_of_record(&view.crates[0], &bytes))?;
        reject(&bytes, first + offset_of!(CrateRow, edition), &0u16.to_le_bytes());
        reject(&bytes, first + offset_of!(CrateRow, flags), &16u16.to_le_bytes());
        let edge = usize::try_from(at_of_record(&view.edges[0], &bytes))?;
        for flags in [8u32, 65536] {
            reject(&bytes, edge + offset_of!(EdgeRow, flags), &flags.to_le_bytes());
        }
        for dep in [2u32, 3, u32::MAX] {
            reject(&bytes, edge + offset_of!(EdgeRow, dep), &dep.to_le_bytes());
        }
        let prefix = usize::try_from(at_of_record(&view.prefixes[0], &bytes))?;
        reject(&bytes, prefix, &[2; 8]);
        for index in [1u32, u32::MAX] {
            reject(&bytes, prefix + offset_of!(PrefixRow, index), &index.to_le_bytes());
        }
        let mut reserved = bytes.to_vec();
        reserved[prefix..prefix + 8].fill(0);
        reject(&reserved, first, &[0; 8]);
        // Even a consistent prefix index must not permit skipping a smaller ready crate.
        let mut reversed = bytes.to_vec();
        let second = usize::try_from(at_of_record(&view.crates[1], &bytes))?;
        reversed[first..first + 8].fill(2);
        reversed[second..second + 8].fill(1);
        let index = prefix + offset_of!(PrefixRow, index);
        reversed[index..index + 4].copy_from_slice(&1u32.to_le_bytes());
        reject(&reversed, index + core::mem::size_of::<PrefixRow>(), &0u32.to_le_bytes());
        let closure = usize::try_from(at_of_record(&view.closure[2], &bytes))?;
        for bits in [1u64, 4, 7, 5 | (1 << 63)] {
            reject(&bytes, closure, &bits.to_le_bytes());
        }
        let dependents = usize::try_from(at_of_record(&view.dependents[0], &bytes))?;
        for bits in [9u64, 15, 13 | (1 << 63)] {
            reject(&bytes, dependents, &bits.to_le_bytes());
        }
        Ok(())
    }
}
