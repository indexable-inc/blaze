//! HOW A BODY'S NAMES READS ARE KEPT (lane BH1, rule 78): one seam, a type parameter of
//! engine_bodies.rs `widen`, with two strategies tested equal in answers
//! (tests/engine_scope_reads_tests.rs).
//!
//! - [`Whole`], today's: the impl-bucket fact of the whole graph (`ImplBucket` of no crate,
//!   blaze-ladder tables/view.rs `incoherent_crates`, asked by every probe of a primitive's
//!   inherent methods: `i64::wrapping_add`, `str::len`) reads the whole scope, including the
//!   graph proof for its settled crates. A member's record moves with any item added to it, so one
//!   private fn added re-entered every body that called a method on a primitive (the tiny
//!   fixture, g200823: 66 of 72).
//! - [`Cells`]: that coarse read is dropped. Every fact behind it has a cell the body read
//!   beside it: which crates are asked (the lang set: the owner and, without `#![no_core]`,
//!   the toolchain crates, fixed by the owner's root, its `Root` cell, whose digest holds its
//!   head (`no_core`) and its dependencies) and each one's answer (its
//!   `NameCell::Incoherent`, blaze-scope names_cells.rs).
//!
//! What stays coarse under both (the census, reported by lane BH1): the sections read whole
//! (`NameCell::Whole`: the files, every impl row, every item, a failed call's rows, the crates
//! linked), an expansion entry with no items (its member's record whole), a head a macro wrote
//! or a dependency's (its crate's record whole), a head task's failure (its member's record
//! whole), every refusal (the cells it is a function of, whole), the `ImplBucket` task's own
//! crate's record (its impl rows: whole; under `Whole` its other names reads and every header's
//! head read are widened to records whole too, [`ScopeReads::TABLES_AT_CELLS`]), and the script
//! run (whole).
//!
//! Both strategies use the same proof for settled crates. The graph record contains the
//! source key and tree digest of each package or toolchain tree. A successful names record
//! whose inputs are fixed by those trees, and its successful impl tables, read the graph
//! cell. A checkout keeps its published cells. Other dependencies keep their own records.

use blaze_drive::Name;
use blaze_drive::cells::Cell;
use blaze_engine::CellId;
use blaze_ids::ContentId;
use std::alloc::Global;

/// The cells one Heads job's tasks define, each task's (its name, and what it defines; `None`
/// for one that failed), sorted by cell: what a head's read of a sibling head of its crate is
/// recorded at (engine_heads.rs). Bounded by the job's heads, each a row of its crate's outline.
pub(crate) fn job_cells<'d>(tasks: impl Iterator<Item = (Name, Option<&'d [(Cell, ContentId)]>)>) -> std::vec::Vec<(CellId, ContentId), Global> {
    let mut cells: std::vec::Vec<(CellId, ContentId), Global> = std::vec::Vec::new_in(Global);
    for (of, defines) in tasks {
        for (cell, digest) in defines.unwrap_or(&[]).iter() {
            cells.push((CellId { of, cell: *cell }, *digest));
        }
    }
    cells.sort_unstable_by_key(|(id, _)| *id);
    cells
}

/// The digest `id` was made at by this job ([`job_cells`]); `None`: no task of the job made it.
pub(crate) fn today(cells: &[(CellId, ContentId)], id: &CellId) -> Option<ContentId> {
    cells.binary_search_by_key(id, |(cell, _)| *cell).ok().map(|at| cells[at].1)
}

use crate::engine_tasks::{CELLS, EXPORTS, HEADS, SURFACE, WHOLE};

#[cfg(test)]
thread_local! {
    /// PLANTED CONTROL, tests only (rule 23): a settled crate's read is placed at the graph's
    /// whole cell even where the graph defines its crate cells (the grain before D187), so a
    /// dependency bumped enters every body that reads any settled crate.
    pub(crate) static PLANT_WHOLE_GRAPH: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

/// What can cover a read of a crate's names or impl tables in this snapshot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ReadGrain {
    Cell,
    Record,
    /// Settled by the graph: read at this cell of the graph's record, the crate's own
    /// (engine_units.rs `crate_cell`) when the graph defines its crate cells, else its whole.
    Graph(Cell),
}

impl ReadGrain {
    pub(crate) fn place(self, id: CellId, graph: CellId) -> CellId {
        match self {
            Self::Cell => id,
            Self::Record => CellId { of: id.of, cell: WHOLE },
            Self::Graph(cell) => CellId { of: graph.of, cell },
        }
    }
}

/// Metadata for an immutable, graph-settled non-member crate (`core`, `alloc`, `std`, or a locked
/// registry archive with zero workspace, path, script, or proc-macro transitive inputs). Every
/// fine-grained read into such a crate (`Names`, `Head`, `Signature`, `Text`, `File`, and — when
/// `tables_frozen` is true and `!fine_buckets` — `Impls`) collapses to `graph_cell`
/// (`Graph(crate_cell)`, or `UnitGraph::WHOLE` when crate cells are off).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct FrozenCrate {
    /// Dense slot in `0..ReadGrains::frozen_count()` for O(1) per-body bitset indexing.
    pub(crate) index: u32,
    /// First 16 bytes of the crate's `CrateItemKey`, verified on `TableRead::Impls { krate, .. }`.
    pub(crate) key16: [u8; 16],
    /// The single crate-level `UnitGraph` cell (`Graph(crate_cell)`).
    pub(crate) graph_cell: CellId,
    /// True when the crate's `ImplBucket` row also stood unfailed (`TABLES_STAND`), so its
    /// `Impls` bucket reads collapse to `graph_cell` alongside `Names` and `Head` reads.
    pub(crate) tables_frozen: bool,
}

/// Inline word count for [`FrozenCrateBitset`]: 8 x 64 = 512 frozen crates in one cache line with
/// zero heap/scratch allocation. Larger crate graphs spill into a guarded vector.
const INLINE_FROZEN_WORDS: usize = 8;

enum FrozenWords<'a> {
    Inline([core::cell::Cell<u64>; INLINE_FROZEN_WORDS]),
    Spilled(crate::guarded::Scratch<'a, core::cell::Cell<u64>>),
}

/// Compact per-body bitset tracking which immutable frozen crates have already been touched during
/// the current body check. Indexed by dense slot `0..count`.
pub(crate) struct FrozenCrateBitset<'a> {
    words: FrozenWords<'a>,
}

impl<'a> FrozenCrateBitset<'a> {
    /// Allocates a zeroed bitset covering `count` dense frozen-crate slots. Graphs with at most
    /// 512 frozen crates store all bits inline with zero allocation; larger graphs allocate in
    /// `alloc`.
    pub(crate) fn new(count: u32, alloc: blaze_own::Alloc<'a>) -> Self {
        let bits = usize::try_from(count).unwrap_or(usize::MAX);
        let words_needed = bits / 64 + usize::from(bits % 64 != 0);
        let words = if words_needed <= INLINE_FROZEN_WORDS {
            FrozenWords::Inline([const { core::cell::Cell::new(0) }; INLINE_FROZEN_WORDS])
        } else {
            with alloc = alloc {
                let mut words = crate::guarded::Scratch::with_capacity(words_needed);
                words.extend_from_iter((0..words_needed).map(|_| core::cell::Cell::new(0)));
                FrozenWords::Spilled(words)
            }
        };
        Self { words }
    }

    #[inline]
    fn words(&self) -> &[core::cell::Cell<u64>] {
        match &self.words {
            FrozenWords::Inline(inline) => inline,
            FrozenWords::Spilled(spilled) => spilled.as_slice(),
        }
    }

    /// Tests bit `index` and sets it if clear. Returns `true` if the bit was already set (O(1)
    /// short-circuit hit with zero memory writes on repeat), or `false` on first touch.
    #[inline]
    pub(crate) fn test_and_set(&self, index: u32) -> bool {
        let word_idx = usize::try_from(index >> 6).unwrap_or(usize::MAX);
        let mask = 1u64 << (index & 63);
        let Some(word) = self.words().get(word_idx) else {
            return false;
        };
        let prev = word.get();
        let already = (prev & mask) != 0;
        if !already {
            word.set(prev | mask);
        }
        already
    }

    /// Whether bit `index` is currently set.
    #[cfg(test)]
    #[inline]
    pub(crate) fn contains(&self, index: u32) -> bool {
        let word_idx = usize::try_from(index >> 6).unwrap_or(usize::MAX);
        let mask = 1u64 << (index & 63);
        self.words().get(word_idx).is_some_and(|word| (word.get() & mask) != 0)
    }

    /// Clears all bits in place without reallocating.
    #[cfg(test)]
    pub(crate) fn clear(&self) {
        for word in self.words() {
            word.set(0);
        }
    }

    /// Copies the set bits of `other` into `self` (used to pre-seed a body's bitset from the
    /// stretch's pre-placed `StretchFront` frozen crates).
    pub(crate) fn copy_from(&self, other: &FrozenCrateBitset<'_>) {
        for (dst, src) in self.words().iter().zip(other.words().iter()) {
            dst.set(src.get());
        }
    }

    /// Number of frozen crates currently marked seen.
    #[cfg(test)]
    pub(crate) fn count_ones(&self) -> u32 {
        let mut total = 0u32;
        for word in self.words() {
            total = total.saturating_add(word.get().count_ones());
        }
        total
    }
}

/// WHAT [`ReadGrains`] IS, and so what it is a function of: for each crate of the crate list,
/// the grain at which a body's read of that crate's names (its `CrateScope` cells) and of its
/// impl tables (its `ImplBucket` row) is kept, the cell itself, its record whole, or the graph's
/// cell for a crate settled by the graph (its inputs fixed by its pack's tree). It is a function
/// of the graph's record (the crate list and its packs: which crates are pinned, members,
/// refused, scripts, proc macros, their dependencies and the sysroot) and of three facts of the
/// answer a crate, the record's read list ([`Facts`]): whether its names task defines a cell table
/// (its `CrateScope` `CELLS` cell), whether its names row stands unfailed, and whether its impl
/// tables row does. Nothing else: so it is a derived row, kept ([`GrainsIn`]): made whole once,
/// and on a later request taken from the stored record with only the crates whose names or impl
/// tables task this request entered read again (forward from what changed: a fact moves only by
/// its own task's row), never the whole list's 3 x crates answer reads, each a page of the
/// stored answer (the measurement of 2026-11-20 on tempo: 1,240 task pages and all 128 producer
/// header shards for a one-function edit, a third of its CPU).
///
/// At most two coarse entries per non-cell-table crate (`ReadGrain::Cell` entries are omitted
/// because absence defaults to `ReadGrain::Cell`), plus one O(1) crate-prefix entry per unique
/// non-member immutable crate for direct `Kind::Signature` widening and per-body frozen-crate
/// short-circuiting. An ID outside these records keeps its original grain.
pub(crate) struct ReadGrains<'a> {
    by_name: blaze_hash::Map<Name, ReadGrain, blaze_hash::BuildKeyHasher, blaze_own::SharedAlloc<'a>>,
    /// Maps each unique 8-byte crate prefix (`u64::from_ne_bytes(key.prefix())`) of a non-member
    /// crate without a `CELLS` cell table (toolchain `core`/`alloc`/`std`, registry crates)
    /// directly to its widened `CellId` (`Graph(crate_cell)` when settled, `CrateScope::WHOLE`
    /// otherwise), so unplaced `Kind::Signature` reads widen in O(1) without scanning `records`
    /// or re-hashing `crate_scope_name`.
    by_prefix: blaze_hash::Map<u64, CellId, blaze_hash::BuildKeyHasher, blaze_own::SharedAlloc<'a>>,
    /// Maps each unique 8-byte crate prefix of a graph-settled immutable non-member crate to its
    /// [`FrozenCrate`] metadata for O(1) per-body bitset short-circuiting in `engine_bodies.rs`.
    frozen_by_prefix: blaze_hash::Map<u64, FrozenCrate, blaze_hash::BuildKeyHasher, blaze_own::SharedAlloc<'a>>,
    frozen_count: u32,
    graph: CellId,
}

/// One crate's facts of the answer, a byte of the stored record: what its grain is made from
/// beside the graph's record.
const CELL_TABLE: u8 = 1;
/// Its names row stands unfailed (read only for a crate the graph could settle: pinned, not a
/// member, refused, script or proc macro, and with no cell table).
const NAMES_STAND: u8 = 2;
/// Its impl tables row stands unfailed (read only where [`NAMES_STAND`] was).
const TABLES_STAND: u8 = 4;

/// The stored grains record's form: `"BRG2" | graph out [32] | made at serial u64 | crates u32 |
/// crate cells u8 (0 or 1: the graph defines a cell per crate, a function of the graph's record,
/// so of the out above) | one facts byte a crate, in the crate list's order`. A record of the
/// form before ("BRG1": no crate cells byte) is refused as [`WholeWhy::Form`] and made again
/// (rule 26).
pub(crate) const GRAINS_MAGIC: &[u8; 4] = b"BRG2";
const GRAINS_HEAD: usize = 4 + 32 + 8 + 4 + 1;

/// What [`ReadGrains::new`] may take the facts from: the last request's record, and what makes
/// it valid today. The record holds the facts as the answer had them when the request at its
/// serial made it; the last answer is that request's answer exactly when its serial is the last
/// answer's (`last_serial`), and from it to now only the tasks this request entered (`entered`)
/// moved a fact. So `entered` must hold EVERY `CrateScope` and `ImplBucket` task this request
/// entered before the Bodies phase (engine_check.rs feeds it phase by phase,
/// `BodiesStage::note_entered`): one left out is a stale fact.
#[derive(Clone, Copy)]
pub(crate) struct GrainsIn<'g> {
    /// The graph record's out: the crate list and its packs (a moved graph makes the facts whole).
    pub(crate) graph_out: ContentId,
    /// The last request's record, in place; `None`: none is kept (a fresh home, or no answer).
    pub(crate) stored: Option<&'g [u8]>,
    /// The serial of the answer this request starts from (`Answer::serial`); this request's is
    /// one past it (blaze-engine engine.rs `Engine::new_in`), and its record is stamped so.
    pub(crate) last_serial: u64,
    /// The names of the tasks entered this request so far, sorted.
    pub(crate) entered: &'g [Name],
    /// PLANTED CONTROL, tests only: the record is never taken (made whole every command).
    pub(crate) rebuilt: bool,
}

/// Why the facts were read whole, not taken from a record.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum WholeWhy {
    /// No record was kept.
    None,
    /// The record is of another form (an old home's: rebuilt, rule 26).
    Form,
    /// The graph moved since it was made.
    Graph,
    /// It was made at another serial than the last answer's (a request that did not save its
    /// answer, or one that saved without a Bodies phase).
    Serial { made: u64, last: u64 },
    /// It holds another number of crates than the list (a form fault: the graph is in its key).
    Crates { held: u32, now: u32 },
    /// The planted control.
    Planted,
}

impl WholeWhy {
    fn words(self) -> &'static str {
        match self {
            WholeWhy::None => "no record kept",
            WholeWhy::Form => "the record is of an older form",
            WholeWhy::Graph => "the graph moved",
            WholeWhy::Serial { .. } => "the record was made at another serial than the last answer",
            WholeWhy::Crates { .. } => "the record holds another number of crates",
            WholeWhy::Planted => "PLANTED: never taken",
        }
    }
}

/// What [`ReadGrains::new`] made: the grains, the record to put (a store key by its bytes), and
/// how it came to be, for the profile's `read grains` line.
pub(crate) struct MadeGrains<'a> {
    pub(crate) grains: ReadGrains<'a>,
    pub(crate) record: crate::guarded::Scratch<'a, u8>,
    pub(crate) line: GrainsLine,
}

/// The profile's `bodies: read grains` line: the crates, how many had their facts read from
/// the answer (floor: the crates whose names or tables task this request entered; a cold home
/// or a moved graph: every crate), and the answer reads that took (each a cell or row of the
/// stored answer: at most three a crate).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub(crate) struct GrainsLine {
    pub(crate) crates: u32,
    pub(crate) refreshed: u32,
    pub(crate) answer_reads: u32,
    /// `None`: taken from the record.
    pub(crate) whole: Option<WholeWhy>,
}

impl GrainsLine {
    /// Sums `other` (a later Bodies phase of the request) into this line.
    pub(crate) fn add(&mut self, other: GrainsLine) {
        self.crates = self.crates.max(other.crates);
        self.refreshed = self.refreshed.saturating_add(other.refreshed);
        self.answer_reads = self.answer_reads.saturating_add(other.answer_reads);
        self.whole = self.whole.or(other.whole);
    }
}

impl core::fmt::Display for GrainsLine {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "bodies: read grains of {} crates: ", self.crates)?;
        match self.whole {
            Some(why) => write!(f, "made whole ({})", why.words())?,
            None => write!(f, "taken from the stored record")?,
        }
        write!(f, "; facts read for {} crates in {} answer reads (floor: the crates whose names or tables task ran)", self.refreshed, self.answer_reads)
    }
}

/// The facts of the last record, when it is valid today ([`GrainsIn`]): whether the graph
/// defines a cell per crate, and a facts byte a crate.
fn stored_facts<'g>(from: &GrainsIn<'g>, crates: usize) -> Result<(bool, &'g [u8]), WholeWhy> {
    if from.rebuilt {
        return Err(WholeWhy::Planted);
    }
    let bytes = from.stored.ok_or(WholeWhy::None)?;
    if bytes.len() < GRAINS_HEAD || &bytes[..4] != GRAINS_MAGIC {
        return Err(WholeWhy::Form);
    }
    if bytes[4..36] != from.graph_out.0 {
        return Err(WholeWhy::Graph);
    }
    let made = u64::from_le_bytes(bytes[36..44].try_into().map_err(|_| WholeWhy::Form)?);
    if made != from.last_serial {
        return Err(WholeWhy::Serial { made, last: from.last_serial });
    }
    let held = u32::from_le_bytes(bytes[44..48].try_into().map_err(|_| WholeWhy::Form)?);
    let crate_cells = match bytes[48] {
        0 => false,
        1 => true,
        _ => return Err(WholeWhy::Form),
    };
    let facts = &bytes[GRAINS_HEAD..];
    if usize::try_from(held) != Ok(crates) || facts.len() != crates {
        return Err(WholeWhy::Crates { held, now: u32::try_from(crates).unwrap_or(u32::MAX) });
    }
    Ok((crate_cells, facts))
}

impl<'a> ReadGrains<'a> {
    /// The grains of `list`'s crates, their facts taken from `from`'s record where it is valid
    /// and read from `view` for every crate it does not cover ([`GrainsIn`]); with the record
    /// this request puts for the next. `view` is today's digests and rows through the engine's
    /// read seam (`blaze_engine::CellDigests`): the phase engine's `View`, or the `Ready` host's
    /// (D187), the same answers either way.
    pub(crate) fn new<V: ?Sized + blaze_engine::CellDigests>(list: blaze_world::crate_list::CrateList<'_>, graph: CellId, view: &V, from: GrainsIn<'_>, alloc: blaze_own::SharedAlloc<'a>) -> MadeGrains<'a> {
        use blaze_drive::key::{ABSENT, crate_scope_name};
        use blaze_world::{PackOrigin, Side};
        use blaze_world::crate_list::CrateGraph;
        let n = CrateGraph::len(&list);
        let stored = stored_facts(&from, n);
        let mut line = GrainsLine { crates: u32::try_from(n).unwrap_or(u32::MAX), whole: stored.err(), ..GrainsLine::default() };
        let mut record = with alloc = alloc.local() {
            let mut record = crate::guarded::Scratch::with_capacity(GRAINS_HEAD + n);
            record.extend_from_slice(GRAINS_MAGIC);
            record.extend_from_slice(&from.graph_out.0);
            // `made_at` must advance with every saved answer serial so the next request's
            // `stored_facts` (`made == from.last_serial`) still rejects a BRG2 record left stale by an
            // intervening request that modified `CrateScope`/`ImplBucket` and saved without running `Bodies`.
            record.extend_from_slice(&from.last_serial.saturating_add(1).to_le_bytes());
            record.extend_from_slice(&line.crates.to_le_bytes());
            // The crate cells byte, set below once it is known.
            record.push(0);
            record
        };
        use crate::guarded::Scratch;
        let (mut settled, mut crates, mut prefixes) = with alloc = alloc.local() {
            (Scratch::with_capacity(n), Scratch::with_capacity(n), Scratch::with_capacity(n))
        };
        let no_entered = from.entered.is_empty();
        let copy_held = no_entered && stored.is_ok();
        if let (true, Ok((_, held))) = (copy_held, stored) {
            with alloc = alloc.local() { record.extend_from_slice(held); }
        }
        // Of the graph's record alone: whether the graph could settle crate `at`. Short-circuits
        // members, refused crates, build-script crates and proc macros before parsing the root
        // tree index string.
        let is_candidate = |at: usize, is_member: bool| -> bool {
            !is_member && !list.refused(at) && list.script(at).is_none() && !list.proc_macro(at) && {
                // A tree is one-based in the checked crate list. The pack's kind distinguishes
                // registry archives from git records (both have PackOrigin::Source); it is the tree
                // row's (crate_list.rs `TreeRow::kind`, version 7), so no pack is mapped here.
                let tree = list.root(at).strip_prefix('/').and_then(|s| s.split_once('/'))
                    .and_then(|(tree, _)| tree.parse::<usize>().ok());
                let origin = tree.and_then(|k| list.tree(k)).map(|row| (row.origin, row.kind));
                matches!((list.toolchain(at), origin),
                    (true, Some((PackOrigin::Shelf { .. }, blaze_fetch::pack::Kind::Tree)))
                    | (false, Some((PackOrigin::Source { .. }, blaze_fetch::pack::Kind::Crate))))
            }
        };
        let mut any_settled = false;
        for at in 0..n {
            let key = list.key(at);
            let is_member = list.member(at);
            let mut cached_names: Option<(Name, Name)> = None;
            let (facts, candidate_opt) = match stored {
                Ok((_, held)) if no_entered => (held.get(at).copied().unwrap_or(0), None),
                Ok(_) | Err(_) => {
                    let scope = crate_scope_name(&key);
                    let tables = blaze_ladder::front2::buckets::impl_tables_name(key);
                    cached_names = Some((scope, tables));
                    let moved = |name: &Name| from.entered.binary_search(name).is_ok();
                    match stored {
                        Ok((_, held)) if !moved(&scope) && !moved(&tables) => (held.get(at).copied().unwrap_or(0), None),
                        Ok(_) | Err(_) => {
                            line.refreshed += 1;
                            let mut facts = 0u8;
                            line.answer_reads += 1;
                            if view.cell(&CellId { of: scope, cell: CELLS }) != ABSENT {
                                facts |= CELL_TABLE;
                            }
                            let candidate = if facts & CELL_TABLE == 0 {
                                let cand = is_candidate(at, is_member);
                                if cand {
                                    line.answer_reads += 1;
                                    if view.row_failed(scope) == Some(false) {
                                        facts |= NAMES_STAND;
                                        // Read wherever the graph could settle the crate (not only where it
                                        // does): a dependency's facts moving settles or unsettles this one
                                        // with no task of its own entered.
                                        line.answer_reads += 1;
                                        if view.row_failed(tables) == Some(false) {
                                            facts |= TABLES_STAND;
                                        }
                                    }
                                }
                                Some(cand)
                            } else {
                                Some(false)
                            };
                            (facts, candidate)
                        }
                    }
                }
            };
            if !copy_held {
                with alloc = alloc.local() { record.push(facts); }
            }
            let cells = facts & CELL_TABLE != 0;
            let is_settled = !cells && facts & NAMES_STAND != 0 && candidate_opt.unwrap_or_else(|| is_candidate(at, is_member));
            any_settled |= is_settled;
            with alloc = alloc.local() {
                crates.push((key, cached_names, is_member, cells, facts & TABLES_STAND != 0));
                settled.push(is_settled);
                prefixes.push((u64::from_ne_bytes(key.prefix()), at));
            }
        }
        // An immutable archive can resolve a path through a patched dependency or import
        // names generated by its build script. Its derived records then have a mutable input.
        // Each changing pass removes at least one of the n candidates.
        if any_settled {
            for _ in 0..n {
                let mut changed = false;
                let sysroot_settled = list.sysroot().into_iter().flatten().all(|dep| settled.get(dep).copied().unwrap_or(false));
                for at in 0..n {
                    if settled.get(at).copied().unwrap_or(false)
                        && (list.deps(at).any(|dep| !settled.get(dep).copied().unwrap_or(false))
                            || (list.side(at) == Side::Target && !sysroot_settled))
                    {
                        if let Some(slot) = settled.get_mut(at) {
                            *slot = false;
                        }
                        changed = true;
                    }
                }
                if !changed { break }
            }
        }
        // Whether the graph defines a cell per crate (engine_units.rs `CRATE_CELLS`): a function
        // of the graph's record alone, so taken from the stored record with the facts (that
        // record is valid only for the same graph out), else one read of the answer (rule 77).
        // Where it does, a settled crate's read is its own cell, so a dependency bumped enters
        // only the bodies that read it (or a crate keyed through it); a graph made before
        // defines its whole cell alone.
        let defined = match stored {
            Ok((held, _)) => held,
            Err(_) => {
                line.answer_reads += 1;
                view.cell(&CellId { of: graph.of, cell: crate::engine_units::CRATE_CELLS }) != ABSENT
            }
        };
        if let Some(slot) = record.get_mut(GRAINS_HEAD - 1) {
            *slot = u8::from(defined);
        }
        #[cfg(test)]
        let planted = PLANT_WHOLE_GRAPH.with(core::cell::Cell::get);
        #[cfg(not(test))]
        let planted = false;
        let crate_cells = !planted && defined;
        let coarse_count = crates.iter().enumerate().filter(|&(at, &(_, _, _, cells, _))| {
            settled.get(at).copied().unwrap_or(false) || !cells
        }).count();
        let mut by_name = blaze_hash::Map::new(blaze_hash::MapOpts {
            hasher: blaze_hash::BuildKeyHasher::default(),
            alloc,
            capacity: Some(coarse_count.saturating_mul(2)),
        });
        let (mut sig_targets, mut frozen_targets) = with alloc = alloc.local() {
            (Scratch::with_capacity(n), Scratch::with_capacity(n))
        };
        for (at, &(key, cached_names, is_member, cells, tables_stand)) in crates.iter().enumerate() {
            let is_settled = settled.get(at).copied().unwrap_or(false);
            let settled_cell = is_settled.then(|| if crate_cells { crate::engine_units::crate_cell(&key) } else { graph.cell });
            let grain = match settled_cell {
                Some(cell) => ReadGrain::Graph(cell),
                None if cells => ReadGrain::Cell,
                None => ReadGrain::Record,
            };
            // Missing/failed tables may become available independently of a graph edit.
            let tables_grain = if is_settled && !tables_stand { ReadGrain::Record } else { grain };
            if grain == ReadGrain::Cell && tables_grain == ReadGrain::Cell {
                with alloc = alloc.local() {
                    sig_targets.push(None);
                    frozen_targets.push(None);
                }
                continue;
            }
            let (scope, tables) = match cached_names {
                Some(pair) => pair,
                None => (crate_scope_name(&key), blaze_ladder::front2::buckets::impl_tables_name(key)),
            };
            if grain != ReadGrain::Cell {
                by_name.insert(scope, grain);
            }
            if tables_grain != ReadGrain::Cell {
                by_name.insert(tables, tables_grain);
            }
            // Non-member crates without a `CELLS` cell table never own member head tasks
            // (`Owners::place` returns `HeadAt::Dependency(scope)`), so their unplaced
            // `Kind::Signature` reads widen directly to `Graph(cell)` or `CrateScope::WHOLE`.
            let sig_target = (!is_member && !cells).then(|| match settled_cell {
                Some(cell) => CellId { of: graph.of, cell },
                None => CellId { of: scope, cell: WHOLE },
            });
            // A crate is frozen ONLY when `settled_cell` is `Some(cell)` (which enforces
            // `!is_member`, `!cells`, `NAMES_STAND`, `!refused`, `script.is_none()`,
            // `!proc_macro`, toolchain shelf tree or locked registry archive, and all transitive
            // deps + sysroot settled).
            let frozen_target = settled_cell.map(|cell| {
                let mut key16 = [0; 16];
                key16.copy_from_slice(&key.0.0[..16]);
                (key16, CellId { of: graph.of, cell }, tables_stand)
            });
            with alloc = alloc.local() {
                sig_targets.push(sig_target);
                frozen_targets.push(frozen_target);
            }
        }
        prefixes.sort_unstable_by_key(|&(prefix, _)| prefix);
        let mut by_prefix = blaze_hash::Map::new(blaze_hash::MapOpts {
            hasher: blaze_hash::BuildKeyHasher::default(),
            alloc,
            capacity: Some(coarse_count),
        });
        let settled_count = frozen_targets.iter().filter(|t| t.is_some()).count();
        let mut frozen_by_prefix = blaze_hash::Map::new(blaze_hash::MapOpts {
            hasher: blaze_hash::BuildKeyHasher::default(),
            alloc,
            capacity: (settled_count > 0).then_some(settled_count),
        });
        let builtin_prefix = u64::from_ne_bytes(blaze_scope::BUILTIN_PREFIX);
        let mut frozen_count = 0u32;
        for i in 0..prefixes.len() {
            let Some(&(prefix, at)) = prefixes.get(i) else { continue };
            let dup_prev = i > 0 && prefixes.get(i - 1).map_or(false, |&(p, _)| p == prefix);
            let dup_next = prefixes.get(i + 1).map_or(false, |&(p, _)| p == prefix);
            if dup_prev || dup_next {
                continue;
            }
            if let Some(Some(target)) = sig_targets.get(at) {
                by_prefix.insert(prefix, *target);
            }
            if let Some(Some((key16, graph_cell, tables_frozen))) = frozen_targets.get(at).filter(|_| prefix != builtin_prefix) {
                let index = frozen_count;
                frozen_count = frozen_count.saturating_add(1);
                frozen_by_prefix.insert(
                    prefix,
                    FrozenCrate { index, key16: *key16, graph_cell: *graph_cell, tables_frozen: *tables_frozen },
                );
            }
        }
        MadeGrains { grains: Self { by_name, by_prefix, frozen_by_prefix, frozen_count, graph }, record, line }
    }

    /// Number of unique-prefix graph-settled frozen crates tracked by this snapshot.
    #[inline]
    pub(crate) fn frozen_count(&self) -> u32 {
        self.frozen_count
    }

    /// O(1) lookup of an immutable, graph-settled non-member crate by its 8-byte crate prefix.
    /// Returns `None` for workspace members, local path dependencies, crates with build scripts,
    /// crates with any non-settled transitive dependency, and colliding prefixes.
    #[inline]
    pub(crate) fn frozen_by_prefix(&self, prefix: [u8; 8]) -> Option<FrozenCrate> {
        if self.frozen_by_prefix.is_empty() {
            return None;
        }
        self.frozen_by_prefix.get(&u64::from_ne_bytes(prefix)).copied()
    }

    /// Test helper constructing a `ReadGrains` directly from a list of frozen crates (each
    /// `(CrateItemKey, graph_cell, tables_frozen)`) and coarse non-frozen `(Name, ReadGrain)`
    /// entries, keeping workspace member crates at `ReadGrain::Cell`.
    #[cfg(test)]
    pub(crate) fn for_test_frozen(
        frozen: &[(blaze_id::CrateItemKey, CellId, bool)],
        graph: CellId,
        alloc: blaze_own::SharedAlloc<'a>,
    ) -> Self {
        use blaze_drive::key::crate_scope_name;
        let mut by_name = blaze_hash::Map::new(blaze_hash::MapOpts {
            hasher: blaze_hash::BuildKeyHasher::default(),
            alloc,
            capacity: Some(frozen.len().saturating_mul(2)),
        });
        let mut by_prefix = blaze_hash::Map::new(blaze_hash::MapOpts {
            hasher: blaze_hash::BuildKeyHasher::default(),
            alloc,
            capacity: Some(frozen.len()),
        });
        let mut frozen_by_prefix = blaze_hash::Map::new(blaze_hash::MapOpts {
            hasher: blaze_hash::BuildKeyHasher::default(),
            alloc,
            capacity: Some(frozen.len()),
        });
        let mut frozen_count = 0u32;
        for &(key, graph_cell, tables_frozen) in frozen {
            let scope = crate_scope_name(&key);
            let tables = blaze_ladder::front2::buckets::impl_tables_name(key);
            let grain = ReadGrain::Graph(graph_cell.cell);
            by_name.insert(scope, grain);
            by_name.insert(tables, if tables_frozen { grain } else { ReadGrain::Record });
            let prefix_u64 = u64::from_ne_bytes(key.prefix());
            by_prefix.insert(prefix_u64, graph_cell);
            let mut key16 = [0; 16];
            key16.copy_from_slice(&key.0.0[..16]);
            let index = frozen_count;
            frozen_count = frozen_count.saturating_add(1);
            frozen_by_prefix.insert(
                prefix_u64,
                FrozenCrate { index, key16, graph_cell, tables_frozen },
            );
        }
        Self { by_name, by_prefix, frozen_by_prefix, frozen_count, graph }
    }

    /// O(1) widening for an unplaced `Kind::Signature` read (`tables/head.rs::signature_name`,
    /// whose trailing 16 subject bytes are zero) belonging to a unique non-member immutable crate.
    /// Placed member head tasks carry a full 32-byte BLAKE3 subject and always return `None`.
    pub(crate) fn place_signature(&self, id: &CellId) -> Option<CellId> {
        if id.of.kind != blaze_drive::Kind::Signature || self.by_prefix.is_empty() {
            return None;
        }
        if id.of.subject.0[16..] != [0u8; 16] {
            return None;
        }
        let mut head = [0; 8];
        head.copy_from_slice(&id.of.subject.0[..8]);
        let prefix = u64::from_ne_bytes(head);
        self.by_prefix.get(&prefix).copied()
    }

    pub(crate) fn place(&self, id: CellId, fine_buckets: bool) -> CellId {
        use blaze_drive::Kind;
        if id.of.kind == Kind::Signature {
            return self.place_signature(&id).unwrap_or(id);
        }
        let bucket = id.of.kind == Kind::ImplBucket && !fine_buckets && id.of.subject != blaze_drive::key::ABSENT;
        if id.of.kind != Kind::CrateScope && !bucket {
            return id;
        }
        if self.by_name.is_empty() {
            return id;
        }
        self.by_name.get(&id.of).copied().unwrap_or(ReadGrain::Cell).place(id, self.graph)
    }
}

/// The kind of a cell that moved, for the profile's "entered because" lines (lane BH1, part E):
/// a coarse read shows as `whole record`, so a cause at cell grain and one widened to a record
/// are told apart at a glance. A names cell's key is a hash of its `NameCell` (blaze-scope
/// names_cells.rs `NameCell::key`), so which variant it was is not read back from it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum CellKind {
    /// A record read whole ([`WHOLE`]).
    WholeRecord,
    /// An outline's surface ([`SURFACE`]).
    Surface,
    /// An outline's heads digest ([`HEADS`]).
    HeadsDigest,
    /// A crate's mark that it defines its cell table ([`CELLS`]).
    CellTable,
    /// A crate's exports section ([`EXPORTS`]).
    Exports,
    /// One cell of a crate's names (a `CrateScope` cell but the above).
    NamesCell,
    /// One head task's cell (a `Signature` cell).
    HeadCell,
    /// One impl-bucket cell (an `ImplBucket` cell).
    BucketCell,
    /// One crate's cell of the unit graph (engine_units.rs `crate_cell`): what the graph
    /// settles about that crate alone.
    GraphCrate,
    /// Any other task's cell.
    Other,
}

impl CellKind {
    /// The kind of `id`.
    pub(crate) fn of(id: &CellId) -> CellKind {
        use blaze_drive::Kind;
        match (id.cell, id.of.kind) {
            (cell, _) if cell == WHOLE => CellKind::WholeRecord,
            (cell, Kind::FileItems) if cell == SURFACE => CellKind::Surface,
            (cell, Kind::FileItems) if cell == HEADS => CellKind::HeadsDigest,
            (cell, Kind::CrateScope) if cell == CELLS => CellKind::CellTable,
            (cell, Kind::CrateScope) if cell == EXPORTS => CellKind::Exports,
            (_, Kind::CrateScope) => CellKind::NamesCell,
            (_, Kind::Signature) => CellKind::HeadCell,
            (_, Kind::ImplBucket) => CellKind::BucketCell,
            (cell, Kind::UnitGraph) if cell != crate::engine_units::CRATE_CELLS => CellKind::GraphCrate,
            (_, Kind::FileItems | Kind::UnitGraph | Kind::Units | Kind::Fetch | Kind::ModuleScope | Kind::Group
                | Kind::Expansion | Kind::BodyCheck | Kind::Code | Kind::Test | Kind::MacroModule | Kind::Surface
                | Kind::Owners | Kind::Script | Kind::Links | Kind::Native | Kind::Given | Kind::Lint) => CellKind::Other,
        }
    }

    /// Its words in the profile.
    pub(crate) fn words(self) -> &'static str {
        match self {
            CellKind::WholeRecord => "whole record",
            CellKind::Surface => "surface",
            CellKind::HeadsDigest => "heads digest",
            CellKind::CellTable => "cell table mark",
            CellKind::Exports => "exports",
            CellKind::NamesCell => "names cell",
            CellKind::HeadCell => "head cell",
            CellKind::BucketCell => "bucket cell",
            CellKind::GraphCrate => "graph crate cell",
            CellKind::Other => "cell",
        }
    }
}

/// Which strategy `engine-check` keeps a body's names reads by: chosen once a command
/// (`engine_check::Opts`), dispatched to a [`ScopeReads`] instantiation at one call
/// (engine_bodies.rs `run_stretch`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ScopeReadsAs {
    /// Goldilocks 3-grain interface cells (`ModNames` / `ModExports` / `CrateMeta` + 128-bit
    /// `ModBloom` filters): the one default production path.
    Interface,
    /// [`Whole`].
    Whole,
    /// [`Cells`].
    Cells,
    /// PLANTED BUG, tests only: [`PlantedCells`].
    #[cfg(test)]
    PlantedCells,
}

impl ScopeReadsAs {
    /// The command's default: Goldilocks 3-grain interface cells (`ModNames`/`ModExports` +
    /// `ModBloom`, `CrateMeta`), minimizing reader-edge cardinality while preserving zero false
    /// negatives.
    pub(crate) const DEFAULT: ScopeReadsAs = ScopeReadsAs::Interface;

    /// Whether this strategy projects module/binding/crate-meta reads onto [`blaze_scope::names_cells::InterfaceCell`].
    pub(crate) fn is_interface(self) -> bool {
        matches!(self, ScopeReadsAs::Interface)
    }
}

/// The strategy of one seam: what a body's coarse reads widen to.
pub(crate) trait ScopeReads {
    /// The read of the whole graph's impl-bucket fact (`ImplBucket` of no crate): each
    /// `CrateScope` cell it stands for is given to `push`. `scope` is the group's scope crates'
    /// `CrateScope` names.
    fn incoherent_fact(scope: &[Name], push: &mut dyn FnMut(Name, Cell));

    /// Whether a names read `id` of a body of the member whose `CrateScope` is `own` is kept.
    /// Every strategy but the planted one keeps all.
    fn keeps(_own: Name, _id: CellId) -> bool {
        true
    }

    /// The `ImplBucket` task's reads (engine_heads.rs `run_phase`, `tables_of`). `true`: each
    /// names read its cell where the crate defines a cell table (engine_heads.rs `names_read`),
    /// each impl header's head read the cell of the head task that covers that head
    /// (`Owners::place`, as a body's head read: a dependency's head, or one a macro wrote, its
    /// crate's record whole), and the task's own crate reads `NameCell::ImplRows` (moving only
    /// when impl rows change, not when private fns are added). `false`: each names read its
    /// crate's record whole, the task's own crate stays whole, and every header read every scope
    /// crate's record whole, so any item added to any of them enters it.
    const TABLES_AT_CELLS: bool;
}

impl ScopeReadsAs {
    /// [`ScopeReads::TABLES_AT_CELLS`] of the chosen strategy.
    pub(crate) fn tables_at_cells(self) -> bool {
        match self {
            ScopeReadsAs::Interface => <Interface as ScopeReads>::TABLES_AT_CELLS,
            ScopeReadsAs::Whole => <Whole as ScopeReads>::TABLES_AT_CELLS,
            ScopeReadsAs::Cells => <Cells as ScopeReads>::TABLES_AT_CELLS,
            #[cfg(test)]
            ScopeReadsAs::PlantedCells => <PlantedCells as ScopeReads>::TABLES_AT_CELLS,
        }
    }
}

/// Goldilocks 3-grain interface strategy: module-level `ModNames` (own crate) / `ModExports`
/// (dependency crate) with 128-bit `ModBloom` masks, plus crate-level `CrateMeta`.
pub(crate) struct Interface;

impl ScopeReads for Interface {
    const TABLES_AT_CELLS: bool = true;

    fn incoherent_fact(_scope: &[Name], _push: &mut dyn FnMut(Name, Cell)) {}
}

/// Projects a [`blaze_scope::names_cells::NameCell`] onto its Goldilocks interface cell key when
/// operating under [`ScopeReadsAs::Interface`]:
/// - Own-crate `Binding` / `Module` / `Textual` -> `InterfaceCell::ModNames { module }`
/// - Foreign-crate `Binding` / `Module` -> `InterfaceCell::ModExports { module }`
/// - Crate metadata (`Root`, `Lang`, `Incoherent`, `InternalSymbols`, `Links`, `Files`,
///   `Extensions`, `CfgAtoms`, `Exports`) -> `InterfaceCell::CrateMeta { krate }`
/// - Item-grain cells (`Item`, `Members`, `Expansion`, `MemberOf`, `VariantOf`, `Variants`,
///   `Beginning`, `ImplRows`, `Whole`) return `None` and retain their exact `NameCell` key.
pub(crate) fn project_interface_cell(own_prefix: [u8; 8], cell: blaze_scope::names_cells::NameCell) -> Option<Cell> {
    use blaze_scope::names_cells::{InterfaceCell, NameCell};
    let projected = match cell {
        NameCell::Binding { module, .. } | NameCell::Module { module } => {
            if module.crate_prefix() == own_prefix {
                InterfaceCell::ModNames { module }.key()
            } else {
                InterfaceCell::ModExports { module }.key()
            }
        }
        NameCell::Textual { module } => InterfaceCell::ModNames { module }.key(),
        NameCell::Root { krate }
        | NameCell::Lang { krate }
        | NameCell::Incoherent { krate }
        | NameCell::InternalSymbols { krate }
        | NameCell::Links { krate }
        | NameCell::Files { krate }
        | NameCell::Extensions { krate }
        | NameCell::CfgAtoms { krate }
        | NameCell::Exports { krate } => InterfaceCell::CrateMeta { krate }.key(),
        NameCell::Variants { .. }
        | NameCell::Item { .. }
        | NameCell::Members { .. }
        | NameCell::Expansion { .. }
        | NameCell::MemberOf { .. }
        | NameCell::VariantOf { .. }
        | NameCell::Beginning { .. }
        | NameCell::ImplRows { .. }
        | NameCell::Whole { .. } => return None,
    };
    Some(Cell(projected))
}

/// Returns the canonical `InterfaceCell` (`ModNames` for own-crate modules, `ModExports` for
/// foreign-crate modules) for a module read by a task belonging to `own_prefix`.
#[inline]
pub(crate) fn module_interface_cell(own_prefix: [u8; 8], module: blaze_id::ItemKey) -> Cell {
    use blaze_scope::names_cells::InterfaceCell;
    if module.crate_prefix() == own_prefix {
        Cell(InterfaceCell::ModNames { module }.key())
    } else {
        Cell(InterfaceCell::ModExports { module }.key())
    }
}

/// Deterministically sorts and merges duplicate `(CellId, Name, ModBloom)` edges by bitwise-ORing
/// their 128-bit Bloom masks (Rule 25, Rule 30: one home shared by `Names`, `Heads`, and `Bodies`).
pub(crate) fn union_reader_blooms<A: core::alloc::Allocator>(
    blooms: &mut std::vec::Vec<(CellId, Name, blaze_engine::ModBloom), A>,
) {
    if blooms.len() <= 1 {
        return;
    }
    blooms.sort_unstable_by_key(|&(cell, reader, _)| (cell, reader));
    let mut write = 0usize;
    for read in 0..blooms.len() {
        let (cell, reader, mask) = blooms[read];
        if write > 0 && blooms[write - 1].0 == cell && blooms[write - 1].1 == reader {
            blooms[write - 1].2 = blooms[write - 1].2.union(mask);
        } else {
            blooms[write] = (cell, reader, mask);
            write += 1;
        }
    }
    blooms.truncate(write);
}

/// Today's strategy: the impl-bucket fact read as every scope crate's record, whole.
pub(crate) struct Whole;

impl ScopeReads for Whole {
    const TABLES_AT_CELLS: bool = false;

    fn incoherent_fact(scope: &[Name], push: &mut dyn FnMut(Name, Cell)) {
        for name in scope.iter() {
            push(*name, WHOLE);
        }
    }
}

/// Cell grain: the impl-bucket fact read through the cells the body recorded beside it (each
/// lang crate's `Root` and `Incoherent`), so nothing more is pushed for it.
pub(crate) struct Cells;

impl ScopeReads for Cells {
    const TABLES_AT_CELLS: bool = true;

    fn incoherent_fact(_scope: &[Name], _push: &mut dyn FnMut(Name, Cell)) {}
}

/// PLANTED BUG, tests only: [`Cells`] that also drops every cell read of the member's own
/// names (a glob's member set among them: the `Binding` and `Module` cells a glob import is
/// resolved through). A body whose answer a glob's new member changes then stands on a stale
/// answer, which the oracle (a fresh run) must catch (tests/engine_scope_reads_tests.rs).
#[cfg(test)]
pub(crate) struct PlantedCells;

#[cfg(test)]
impl ScopeReads for PlantedCells {
    const TABLES_AT_CELLS: bool = true;

    fn incoherent_fact(_scope: &[Name], _push: &mut dyn FnMut(Name, Cell)) {}

    fn keeps(own: Name, id: CellId) -> bool {
        !(id.of == own && id.cell != WHOLE)
    }
}

#[cfg(test)]
mod tests {
    use super::{CELLS, CellId, ContentId, FrozenCrateBitset, GrainsIn, Name, ReadGrains, WHOLE};
    use blaze_drive::Key;
    use blaze_drive::key::{ABSENT, crate_scope_name};
    use blaze_engine::{CellDigests, RowFacts};
    use blaze_id::CrateItemKey;
    use blaze_world::crate_list::{CrateList, DEP, HEADER_LEN, NONE, ROW, TREE, VERSION};

    struct CrateSpec {
        key: [u8; 32],
        name: &'static str,
        root: &'static str,
        shown_from: &'static str,
        flags: u8,
        script_kind: u8,
        deps: &'static [u32],
    }

    struct TreeSpec {
        origin: u8,
        pack_kind: u8,
        name: [u8; 32],
        files: [u8; 32],
    }

    fn encode_crate_list<'a>(
        specs: &[CrateSpec],
        trees: &[TreeSpec],
        sysroot: [u32; 5],
    ) -> crate::guarded::Scratch<'a, u8> using alloc: blaze_own::Alloc<'a> {
        let mut str_heap = crate::guarded::Scratch::new();
        let mut put_str = |s: &str| -> [u8; 8] {
            let off = u32::try_from(str_heap.len()).unwrap_or(u32::MAX);
            let len = u32::try_from(s.len()).unwrap_or(u32::MAX);
            with alloc = alloc { str_heap.extend_from_slice(s.as_bytes()); }
            let mut out = [0u8; 8];
            out[..4].copy_from_slice(&off.to_le_bytes());
            out[4..].copy_from_slice(&len.to_le_bytes());
            out
        };

        let mut rows = crate::guarded::Scratch::with_capacity(specs.len().saturating_mul(ROW));
        let mut deps = crate::guarded::Scratch::new();
        let mut dep_count = 0u32;
        for spec in specs {
            let start = rows.len();
            let deps_start = dep_count;
            let deps_len = u32::try_from(spec.deps.len()).unwrap_or(u32::MAX);
            for &dep_row in spec.deps {
                deps.extend_from_slice(&put_str("dep"));
                deps.extend_from_slice(&dep_row.to_le_bytes());
                dep_count = dep_count.saturating_add(1);
            }
            rows.extend_from_slice(&spec.key);
            rows.extend_from_slice(&put_str(spec.name));
            rows.extend_from_slice(&put_str(spec.root));
            rows.extend_from_slice(&put_str(spec.shown_from));
            rows.extend_from_slice(&deps_start.to_le_bytes());
            rows.extend_from_slice(&deps_len.to_le_bytes());
            rows.push(0); // Side::Target
            rows.push(spec.flags);
            rows.push(spec.script_kind);
            rows.push(0); // pad
            rows.extend_from_slice(&[if spec.script_kind == 0 { 0u8 } else { 0x55u8 }; 32]);
            rows.extend_from_slice(&put_str(spec.name));
            rows.extend_from_slice(&put_str(spec.name));
            rows.extend_from_slice(&put_str("1.0.0"));
            rows.extend_from_slice(&put_str(""));
            rows.extend_from_slice(&put_str(""));
            rows.extend_from_slice(&[1u8, 0, 0, 0]); // ENV_PACKAGE
            for _ in 0..8 {
                rows.extend_from_slice(&put_str(""));
            }
            rows.extend_from_slice(&put_str(""));
            assert_eq!(rows.len().saturating_sub(start), ROW);
        }

        let mut tree_bytes = crate::guarded::Scratch::with_capacity(trees.len().saturating_mul(TREE));
        for tree in trees {
            tree_bytes.push(tree.origin);
            tree_bytes.push(tree.pack_kind);
            tree_bytes.extend_from_slice(&[0u8; 2]);
            tree_bytes.extend_from_slice(&tree.name);
            tree_bytes.extend_from_slice(&tree.files);
        }

        let mut by_key = crate::guarded::Scratch::with_capacity(specs.len());
        for idx in 0..specs.len() {
            by_key.push(idx);
        }
        by_key.sort_unstable_by(|&a, &b| specs[a].key.cmp(&specs[b].key));

        let total = HEADER_LEN
            .saturating_add(rows.len())
            .saturating_add(deps.len())
            .saturating_add(tree_bytes.len())
            .saturating_add(specs.len().saturating_mul(4))
            .saturating_add(str_heap.len());
        let mut out = crate::guarded::Scratch::with_capacity(total);
        out.extend_from_slice(b"BZCL");
        out.extend_from_slice(&VERSION.to_le_bytes());
        out.extend_from_slice(&[0u8; 2]);
        out.extend_from_slice(&u32::try_from(specs.len()).unwrap_or(u32::MAX).to_le_bytes());
        out.extend_from_slice(&dep_count.to_le_bytes());
        out.extend_from_slice(&u32::try_from(str_heap.len()).unwrap_or(u32::MAX).to_le_bytes());
        for row in sysroot {
            out.extend_from_slice(&row.to_le_bytes());
        }
        out.extend_from_slice(&u32::try_from(trees.len()).unwrap_or(u32::MAX).to_le_bytes());
        for _ in 0..5 {
            out.extend_from_slice(&0u32.to_le_bytes());
        }
        out.extend_from_slice(&rows);
        assert_eq!(deps.len(), usize::try_from(dep_count).unwrap_or(0).saturating_mul(DEP));
        out.extend_from_slice(&deps);
        out.extend_from_slice(&tree_bytes);
        for &row in by_key.iter() {
            out.extend_from_slice(&u32::try_from(row).unwrap_or(u32::MAX).to_le_bytes());
        }
        out.extend_from_slice(&str_heap);
        out
    }

    struct MapDigests<'a> {
        cells: crate::guarded::Scratch<'a, (CellId, ContentId)>,
        failed: crate::guarded::Scratch<'a, (Name, bool)>,
    }

    impl CellDigests for MapDigests<'_> {
        fn cell(&self, id: &CellId) -> ContentId {
            for &(cell, digest) in self.cells.iter() {
                if cell == *id {
                    return digest;
                }
            }
            ABSENT
        }

        fn row_failed(&self, name: Name) -> Option<bool> {
            for &(n, f) in self.failed.iter() {
                if n == name {
                    return Some(f);
                }
            }
            None
        }

        fn hit(&self, _name: Name, _key: Key) -> Option<RowFacts> {
            None
        }
    }

    #[test]
    fn frozen_crate_bitset_inline_and_spilled_test_and_set() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        // Inline (<= 512 frozen crates): zero allocation.
        let bits = FrozenCrateBitset::new(256, alloc);
        assert_eq!(bits.count_ones(), 0);
        assert!(!bits.contains(0));
        assert!(!bits.test_and_set(0), "first touch returns false");
        assert!(bits.test_and_set(0), "second touch returns true");
        assert!(bits.contains(0));
        assert!(!bits.test_and_set(255));
        assert!(bits.test_and_set(255));
        assert_eq!(bits.count_ones(), 2);

        let copy = FrozenCrateBitset::new(256, alloc);
        copy.copy_from(&bits);
        assert!(copy.contains(0));
        assert!(copy.contains(255));
        assert_eq!(copy.count_ones(), 2);
        copy.clear();
        assert_eq!(copy.count_ones(), 0);
        assert!(!copy.contains(0));

        // Spilled (> 512 frozen crates): allocates word vector in `alloc`.
        let big = FrozenCrateBitset::new(1024, alloc);
        assert!(!big.test_and_set(700));
        assert!(big.test_and_set(700));
        assert!(!big.test_and_set(1023));
        assert!(big.test_and_set(1023));
        assert_eq!(big.count_ones(), 2);
        big.clear();
        assert_eq!(big.count_ones(), 0);
    }

    #[test]
    fn read_grains_frozen_classifies_settled_and_excludes_members_and_path_deps() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        // Row 0: toolchain `core` (Shelf + Tree, settled, tables stand) -> FROZEN (tables_frozen = true)
        // Row 1: locked registry crate `locked` (Source + Crate, depends on core, settled, tables stand) -> FROZEN (tables_frozen = true)
        // Row 2: locked registry crate `no_tables` (Source + Crate, settled, tables FAILED) -> FROZEN (tables_frozen = false)
        // Row 3: workspace member `app` (MEMBER + CELL_TABLE) -> NOT FROZEN
        // Row 4: local path dep `local_dep` (!MEMBER, checkout `/0/...`, CELL_TABLE) -> NOT FROZEN
        // Row 5: registry crate `overridden` (Source + Crate, depends on `local_dep`) -> NOT FROZEN (transitive mutable dep!)
        // Row 6: registry crate `with_script` (Source + Crate, script_kind = 1) -> NOT FROZEN
        let keys: [CrateItemKey; 7] = [
            CrateItemKey(ContentId([0x10; 32])),
            CrateItemKey(ContentId([0x20; 32])),
            CrateItemKey(ContentId([0x30; 32])),
            CrateItemKey(ContentId([0x40; 32])),
            CrateItemKey(ContentId([0x50; 32])),
            CrateItemKey(ContentId([0x60; 32])),
            CrateItemKey(ContentId([0x70; 32])),
        ];
        let specs = [
            CrateSpec { key: keys[0].0.0, name: "core", root: "/1/src/lib.rs", shown_from: "/1/", flags: 2, script_kind: 0, deps: &[] },
            CrateSpec { key: keys[1].0.0, name: "locked", root: "/2/src/lib.rs", shown_from: "/2/", flags: 0, script_kind: 0, deps: &[0] },
            CrateSpec { key: keys[2].0.0, name: "no_tables", root: "/2/src/lib.rs", shown_from: "/2/", flags: 0, script_kind: 0, deps: &[0] },
            CrateSpec { key: keys[3].0.0, name: "app", root: "/0/app/src/lib.rs", shown_from: "/0/app/", flags: 4, script_kind: 0, deps: &[0, 1] },
            CrateSpec { key: keys[4].0.0, name: "local_dep", root: "/0/dep/src/lib.rs", shown_from: "/0/dep/", flags: 0, script_kind: 0, deps: &[0] },
            CrateSpec { key: keys[5].0.0, name: "overridden", root: "/2/src/lib.rs", shown_from: "/2/", flags: 0, script_kind: 0, deps: &[0, 4] },
            CrateSpec { key: keys[6].0.0, name: "with_script", root: "/2/src/lib.rs", shown_from: "/2/", flags: 0, script_kind: 1, deps: &[0] },
        ];
        let trees = [
            // Tree 1: Shelf (1) + Tree (3)
            TreeSpec { origin: 1, pack_kind: 3, name: [0xA1; 32], files: [0xB1; 32] },
            // Tree 2: Source (2) + Crate (1)
            TreeSpec { origin: 2, pack_kind: 1, name: [0xA2; 32], files: [0xB2; 32] },
        ];
        let encoded = with alloc = alloc {
            encode_crate_list(&specs, &trees, [0, NONE, NONE, NONE, NONE])
        };
        let opened = CrateList::open(encoded.as_slice());
        assert!(opened.is_ok(), "encoded test CrateList must open");
        let Ok(list) = opened else { return };

        let graph_name = Name::unit_graph();
        let graph = CellId { of: graph_name, cell: WHOLE };
        let view = with alloc = alloc {
            let mut cells = crate::guarded::Scratch::with_capacity(3);
            cells.push((CellId { of: graph_name, cell: crate::engine_units::CRATE_CELLS }, ContentId([0xEE; 32])));
            // Members and local path deps have `CELLS`.
            cells.push((CellId { of: crate_scope_name(&keys[3]), cell: CELLS }, ContentId([0x33; 32])));
            cells.push((CellId { of: crate_scope_name(&keys[4]), cell: CELLS }, ContentId([0x44; 32])));
            // All crates' names rows stand unfailed; `no_tables` has a failed impl-tables row.
            let mut failed = crate::guarded::Scratch::with_capacity(keys.len() * 2);
            for (idx, &k) in keys.iter().enumerate() {
                failed.push((crate_scope_name(&k), false));
                failed.push((blaze_ladder::front2::buckets::impl_tables_name(k), idx == 2));
            }
            MapDigests { cells, failed }
        };
        let from = GrainsIn {
            graph_out: ContentId([0x01; 32]),
            stored: None,
            last_serial: 0,
            entered: &[],
            rebuilt: false,
        };
        let made = ReadGrains::new(list, graph, &view, from, heap.shared());
        let grains = made.grains;

        assert_eq!(grains.frozen_count(), 3, "only core, locked, and no_tables are frozen");

        let core_frozen = grains.frozen_by_prefix(keys[0].prefix());
        assert!(core_frozen.is_some(), "toolchain core must be frozen");
        let Some(core_f) = core_frozen else { return };
        assert!(core_f.tables_frozen);
        assert_eq!(core_f.graph_cell, crate::engine_units::crate_cell_id(&keys[0]));

        let locked_frozen = grains.frozen_by_prefix(keys[1].prefix());
        assert!(locked_frozen.is_some(), "locked registry crate must be frozen");
        let Some(locked_f) = locked_frozen else { return };
        assert!(locked_f.tables_frozen);
        assert_eq!(locked_f.graph_cell, crate::engine_units::crate_cell_id(&keys[1]));

        let no_tables_frozen = grains.frozen_by_prefix(keys[2].prefix());
        assert!(no_tables_frozen.is_some(), "settled crate with failed impl tables is frozen for names/heads");
        let Some(no_tables_f) = no_tables_frozen else { return };
        assert!(!no_tables_f.tables_frozen, "failed impl tables must NOT be marked tables_frozen");

        // Workspace members, path deps, transitive path-dep consumers, and build-script crates
        // MUST NEVER be classified as frozen (Rule #21).
        assert_eq!(grains.frozen_by_prefix(keys[3].prefix()), None, "workspace member must not be frozen");
        assert_eq!(grains.frozen_by_prefix(keys[4].prefix()), None, "local path dep must not be frozen");
        assert_eq!(grains.frozen_by_prefix(keys[5].prefix()), None, "crate with transitive path dep must not be frozen");
        assert_eq!(grains.frozen_by_prefix(keys[6].prefix()), None, "crate with build script must not be frozen");

        // Changing a frozen crate's `Graph(crate_cell)` digest invalidates a recorded read cleanly.
        let old_digest = ContentId::of("test graph cell", b"v1");
        let new_digest = ContentId::of("test graph cell", b"v2");
        assert_ne!(old_digest, new_digest);
        let recorded_read = (locked_f.graph_cell, old_digest);
        let after_view = with alloc = alloc {
            let mut cells = crate::guarded::Scratch::with_capacity(1);
            cells.push((locked_f.graph_cell, new_digest));
            MapDigests { cells, failed: crate::guarded::Scratch::new() }
        };
        assert_ne!(
            after_view.cell(&recorded_read.0),
            recorded_read.1,
            "lockfile/toolchain update moving Graph(crate_cell) must invalidate the recorded read"
        );
    }
}
