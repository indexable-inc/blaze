//! The loop-entry variant (WAVE-BACKEND.md piece L; backend-next.md D98, D100 points 2 and 3):
//! the same LIR as a fast function, entered at one of its loop headers with the loop map's
//! values as its parameters, so a running loop tiers up at a back edge's poll.
//!
//! # The convention (one place; blaze-launch-rt poll.rs is its mirror)
//!
//! The caller hands the header's loop-map KEYS in the record's order (sorted, each once:
//! blaze-tier record/form.rs, "each header's live values by value"), in the one key space of
//! blaze-emit compose/loop_map.rs: a key below the function's instruction count is that value;
//! a key at or past it is the stack slot `key - count` whose address was taken.
//!
//! The variant takes ONE pointer-sized integer WORD per key, in key order, under the
//! function's own calling convention, and returns what the function returns:
//!
//! - a value's word is the value ZERO-EXTENDED to the word, the form a fast record keeps in a
//!   register or a cell (blaze-emit compose/emit.rs, "Where values live"): an integer narrower
//!   than the word is `trunc`ated back, an `f64` is the word's bits (`bitcast`), an `f32` the
//!   low 32 bits' (`trunc` then `bitcast`), a pointer is `from_exposed` (the fast frame exposed
//!   it). A value of any other type (wider integers, vectors, compounds) has no word and is
//!   refused by name ([`LoopEntryError::Unpassable`]): the fast tier gives such a value no
//!   register and no cell either.
//! - a slot's word is the ADDRESS of the slot in the fast frame (D100 point 2: a slot whose
//!   address is taken is never moved; the variant runs in a new frame above the fast frame and
//!   reaches it through the pointer). Every `slot_addr` of that slot in the variant is that
//!   pointer; its `slot_live` and `slot_dead` are dropped (the storage is the fast frame's).
//!
//! All words are integers so that the fault handler places each in the next integer argument
//! register (then the stack) knowing only the row's place, never the value's type: a cell does
//! not say whether it holds an integer or a float.
//!
//! # The function
//!
//! Block 0 is the variant's own head: its parameters (the words), each word made back into its
//! value, then a `jump` to the header with the header's parameters (an unused header
//! parameter, which the loop map does not list, is `uninit`). Then every block reached from the
//! header, in the function's order, copied. Block 0 of the function is never reached from a
//! header (it has no predecessor); a header that reaches it is refused by name.
//!
//! A value used in the copied blocks is one of:
//!
//! - made in a copied block: copied with it;
//! - made outside them and listed: the head's value for its word (the definition dominates the
//!   header, so the head stands in for it everywhere);
//! - made outside them and NOT listed: refused by name ([`LoopEntryError::NotInMap`]): the loop
//!   map missed a live value, and nothing is guessed for it.
//!
//! A listed value whose definition is ALSO in a copied block (an outer loop's value, live into
//! an inner header: its definition is reached again by the outer back edge) has two
//! definitions in the variant: the head's and its own. It is DEMOTED to a slot of the
//! variant's own: the head stores the word's value, its definition stores the new one, and a
//! use in any other block loads it (once per block); a use in its own block after the
//! definition takes the definition directly. The simplify stage's scalar replacement
//! (simplify/sroa.rs) and LLVM's make it a value again. Every path to a use passes the head or
//! the definition, so the load reads the right one.
//!
//! The ordinary verifier checks dominance after adding the new entry path.
//!
//! Work lists only, no recursion. Every list is in the caller's allocator.

use core::{alloc::Allocator, fmt};

use blaze_own::{Alloc, Erased, cap};
use crate::{GuardedVec, guard_filled, scratch_vec};

use crate::{
    Block, Func, Op, Ty, View,
    func::{BlockKind, Ext, NONE, ParamKind, ParamRec, SigRec, SlotKind, SlotRec},
    op::{Field, Layout, RewriteSink, WalkError, Word, rewrite_fields, walk},
    VerifyError, verify,
};

/// One row of a header's loop map, by its key (the module's "The convention").
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct LiveKey(pub u32);

/// A planted bug, for the tests' controls. Only test builds act on one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Plant {
    None,
    /// A demoted value's definition does not store it: a later outer iteration reads the
    /// entry's stale word.
    NoSpill,
    /// The words are taken one key late (the last row's word goes to the first key).
    RowsRotated,
}

/// Why no variant is made, naming the thing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LoopEntryError {
    /// The header is invalid for the function or its descriptor is absent from the plan.
    Header { header: u32 },
    /// The function's entry block is reached from the header.
    EntryReached { header: u32 },
    /// A key is not after the key before it: the loop map is sorted, each key once.
    Unsorted { key: u32 },
    /// A key names neither a value nor a stack slot of the function.
    Key { key: u32 },
    /// A listed value whose type has no word (the module's "The convention").
    Unpassable { value: u32, ty: u16 },
    /// A used header parameter, external value or address-taken slot missing from the loop map.
    NotInMap { value: u32 },
    /// A listed slot named by an instruction other than `slot_addr`, `slot_live`, `slot_dead`.
    RowSlotOperand { inst: u32 },
    /// A C-variadic function: its variant would not be.
    Variadic,
    /// More words than a signature row holds, or more rows than LIR numbers.
    TooLarge,
    /// A malformed edge prevented emission, or output verification failed.
    Output(VerifyError),
}

impl fmt::Display for LoopEntryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let rule = "(backend-next.md D100 point 2: the loop-entry variant)";
        match *self {
            LoopEntryError::Header { header } => write!(f, "block{header} is not a loop header of the function {rule}"),
            LoopEntryError::EntryReached { header } => {
                write!(f, "the entry block is reached from loop header block{header} {rule}")
            }
            LoopEntryError::Unsorted { key } => write!(f, "the loop map's key {key} is not after the key before it {rule}"),
            LoopEntryError::Key { key } => write!(f, "the loop map's key {key} names no value and no stack slot {rule}"),
            LoopEntryError::Unpassable { value, ty } => {
                write!(f, "v{value} (type {ty}) is live into the loop but has no word to be passed in {rule}")
            }
            LoopEntryError::NotInMap { value } => {
                write!(f, "live key {value} is missing from the loop map {rule}")
            }
            LoopEntryError::RowSlotOperand { inst } => {
                write!(f, "instruction {inst} names a slot the fast frame keeps, other than by its address {rule}")
            }
            LoopEntryError::Variadic => write!(f, "a C-variadic function has no loop-entry variant {rule}"),
            LoopEntryError::TooLarge => write!(f, "the loop-entry variant has more words or rows than LIR numbers {rule}"),
            LoopEntryError::Output(error) => write!(f, "the loop-entry variant breaks a rule of LIR: {error} {rule}"),
        }
    }
}

impl core::error::Error for LoopEntryError {}

fn index(value: u32) -> Result<usize, LoopEntryError> {
    let Ok(value) = usize::try_from(value) else { return Err(LoopEntryError::TooLarge) };
    Ok(value)
}

fn number(index: usize) -> Result<u32, LoopEntryError> {
    let Ok(value) = u32::try_from(index) else { return Err(LoopEntryError::TooLarge) };
    Ok(value)
}

fn read<T: Copy>(column: &[T], index: usize) -> Result<T, LoopEntryError> {
    match column.get(index) {
        Some(value) => Ok(*value),
        None => Err(LoopEntryError::Output(VerifyError {
            at: verify::At::Inst { inst: number(index)?, op: "?" },
            rule: "loop-entry column index out of bounds",
        })),
    }
}

fn write<T>(column: &mut [T], index: usize, value: T) -> Result<(), LoopEntryError> {
    *column.get_mut(index).ok_or(LoopEntryError::TooLarge)? = value;
    Ok(())
}

/// Whether a loop-entry word can encode a value of this type.
pub fn is_passable_ty(ty: Ty, ptr_bits: u32) -> bool {
    word_form(ty, ptr_bits).is_some()
}

/// One eligible loop header and its range in [`OsrPlan::all_live_keys`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OsrHeaderDesc {
    pub header: Block,
    pub live_start: u32,
    pub live_len: u32,
}

/// Traversal counts independent of allocator and machine speed.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct OsrPlanWork {
    /// Blocks visited by the planner, excluding shared CFG analysis internals.
    pub blocks_visited: u64,
    /// CFG edges examined for back edges and by the two shared searches.
    pub edges_traversed: u64,
    /// Instructions scanned for uses in the union of candidate regions.
    pub insts_scanned: u64,
    /// Seeds, stack pops and predecessor probes across all backward liveness walks.
    pub walk_steps: u64,
}

/// Loop entries in reachable order, sharing one flat array of live keys.
pub struct OsrPlan<'a> {
    headers: cap::Vec<OsrHeaderDesc>,
    live: cap::Vec<LiveKey>,
    work: OsrPlanWork,
    alloc: Alloc<'a>,
}

impl Drop for OsrPlan<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc {
            self.headers.clear_and_free();
            self.live.clear_and_free();
        }
    }
}

impl OsrPlan<'_> {
    pub fn headers(&self) -> &[OsrHeaderDesc] {
        self.headers.as_slice()
    }

    /// Return keys only for a header and range recorded in this plan.
    pub fn live_keys(&self, desc: OsrHeaderDesc) -> Result<&[LiveKey], LoopEntryError> {
        let headers = self.headers();
        // Empty rows precede the unique non-empty row at the same offset.
        let pos = headers.partition_point(|h| {
            (h.live_start, h.live_len > 0) < (desc.live_start, desc.live_len > 0)
        });
        let found = if desc.live_len > 0 {
            headers.get(pos) == Some(&desc)
        } else {
            headers.get(pos..).unwrap_or_default()
                .iter()
                .take_while(|h| h.live_start == desc.live_start && h.live_len == 0)
                .any(|h| *h == desc)
        };
        if !found {
            return Err(LoopEntryError::Header { header: desc.header.0 });
        }
        let start = index(desc.live_start)?;
        let len = index(desc.live_len)?;
        let end = start.checked_add(len).ok_or(LoopEntryError::TooLarge)?;
        self.all_live_keys().get(start..end).ok_or(LoopEntryError::TooLarge)
    }

    /// Visit each header and its keys in constant time per row, including empty rows.
    pub fn entries(&self) -> impl Iterator<Item = Result<(OsrHeaderDesc, &[LiveKey]), LoopEntryError>> + '_ {
        let live = self.all_live_keys();
        self.headers().iter().map(move |&desc| {
            let start = index(desc.live_start)?;
            let len = index(desc.live_len)?;
            let end = start.checked_add(len).ok_or(LoopEntryError::TooLarge)?;
            let keys = live.get(start..end).ok_or(LoopEntryError::TooLarge)?;
            Ok((desc, keys))
        })
    }

    pub fn all_live_keys(&self) -> &[LiveKey] {
        self.live.as_slice()
    }

    pub fn work(&self) -> OsrPlanWork {
        self.work
    }

    /// Construct the variant using the same key order as the emitted poll.
    pub fn entry_variant<A: Allocator + Copy>(
        &self,
        view: View<'_>,
        desc: OsrHeaderDesc,
        alloc: A,
    ) -> Result<Func<A>, LoopEntryError> {
        entry_variant(view, desc.header, self.live_keys(desc)?, alloc)
    }
}

struct HeaderKeys<'a> {
    // None permanently excludes the header. During scatter each surviving
    // count becomes the next write position in that header's slice.
    counts: GuardedVec<'a, Option<usize>>,
    pairs: GuardedVec<'a, (u32, LiveKey)>,
    remaining: usize,
    max_live: usize,
}

impl HeaderKeys<'_> {
    fn record(&mut self, h: u32, key: LiveKey, passable: bool) -> Result<(), LoopEntryError> {
        if h == NONE {
            return Ok(());
        }
        let i = index(h)?;
        let Some(count) = read(&self.counts, i)? else { return Ok(()) };
        if !passable || count >= self.max_live {
            write(&mut self.counts, i, None)?;
            self.remaining = self.remaining.checked_sub(1).ok_or(LoopEntryError::TooLarge)?;
        } else {
            write(&mut self.counts, i, Some(count + 1))?;
            self.pairs.push((h, key));
        }
        Ok(())
    }

    fn scatter(&mut self, candidates: &[u32], plan: &mut OsrPlan<'_>) -> Result<(), LoopEntryError> {
        let mut total = 0u32;
        for (h, &block) in candidates.iter().enumerate() {
            let Some(count) = read(&self.counts, h)? else { continue };
            let live_len = number(count)?;
            let desc = OsrHeaderDesc { header: Block(block), live_start: total, live_len };
            write(&mut self.counts, h, Some(index(total)?))?;
            total = total.checked_add(live_len).ok_or(LoopEntryError::TooLarge)?;
            with alloc = plan.alloc { plan.headers.push(desc); }
        }
        let len = index(total)?;
        with alloc = plan.alloc { plan.live.resize(len, LiveKey(0)); }
        // Walks visit keys in ascending order and stamp each block once per
        // key. Stable scatter therefore produces strictly increasing rows.
        for &(h, key) in self.pairs.iter() {
            let i = index(h)?;
            let Some(next) = read(&self.counts, i)? else { continue };
            write(plan.live.as_mut_slice(), next, key)?;
            write(&mut self.counts, i, Some(next + 1))?;
        }
        Ok(())
    }
}

/// Plan OSR for a verified function using the emitter's reachable block order,
/// inverse positions (`NONE` for unreachable blocks), and instruction owners.
/// The caller excludes frame layouts that cannot support fixed-offset polls.
pub fn plan_osr_entries<'a>(
    view: &View<'_>,
    reachable_order: &[usize],
    ord_pos: &[u32],
    inst_block: &[u32],
    max_live: usize,
    alloc: Alloc<'a>,
) -> Result<OsrPlan<'a>, LoopEntryError> {
    let mut plan = OsrPlan {
        headers: cap::Vec::new(),
        live: cap::Vec::new(),
        work: OsrPlanWork::default(),
        alloc,
    };
    let limit = index(NONE)?;
    if view.blocks() <= 1
        || view.len().checked_add(view.slots.len()).is_none_or(|it| it >= limit)
        || Ty::int(view.head.ptr_bits).is_none()
        || read(view.sigs, index(view.head.sig)?)?.bits & SigRec::VARIADIC != 0
    {
        return Ok(plan);
    }
    let cfg = osr_cfg(view, reachable_order, ord_pos, &mut plan.work, alloc)?;
    let remaining = cfg.candidates.len();
    if remaining == 0 {
        return Ok(plan);
    }
    let uses = osr_uses(view, inst_block, &cfg.region, &mut plan.work, alloc)?;
    let effective_max_live = max_live.min(usize::from(u16::MAX));
    let mut keys = HeaderKeys {
        counts: guard_filled(remaining, Some(0), alloc),
        pairs: scratch_vec(0, alloc),
        remaining,
        max_live: effective_max_live,
    };
    walk_osr_keys(view, inst_block, &cfg, &uses, &mut keys, &mut plan.work, alloc)?;
    keys.scatter(&cfg.candidates, &mut plan)?;
    Ok(plan)
}

fn normal_successor(view: &View<'_>, at: usize) -> Option<Block> {
    let op = view.op(at);
    if !matches!(op, Op::Invoke | Op::InvokeIndirect | Op::AsmBr) {
        return None;
    }
    let mut operands = view.operands(at);
    operands.word(); // callee or asm row
    if op != Op::AsmBr {
        operands.sig();
    }
    Some(operands.block())
}

struct OsrCfg<'a> {
    cfg: crate::cfg::CfgAnalysis<Alloc<'a>>,
    candidates: GuardedVec<'a, u32>,
    header_idx: GuardedVec<'a, u32>,
    region: GuardedVec<'a, bool>,
}

/// Share the verified function's CFG and dominators. Two multi-block searches suffice regardless of
/// the number of headers or how much of their downstream code overlaps.
fn osr_cfg<'a>(
    view: &View<'_>,
    order: &[usize],
    ord_pos: &[u32],
    work: &mut OsrPlanWork,
    alloc: Alloc<'a>,
) -> Result<OsrCfg<'a>, LoopEntryError> {
    let n = view.blocks();
    let cfg = crate::cfg::CfgAnalysis::build(view, alloc);
    if !cfg.dom_settled {
        return Err(LoopEntryError::Output(VerifyError {
            at: verify::At::Block(0),
            rule: "OSR dominator tree did not settle",
        }));
    }

    let mut seen_order = guard_filled(n, false, alloc);
    let mut prev_pos = None;
    for &b in order {
        work.blocks_visited += 1;
        if b >= n || read(&seen_order, b)? {
            continue;
        }
        let src_pos = read(ord_pos, b)?;
        if src_pos == NONE {
            continue;
        }
        if prev_pos.is_some_and(|p| src_pos <= p) {
            return Err(LoopEntryError::Output(VerifyError {
                at: verify::At::Block(number(b)?),
                rule: "non-increasing OSR block position",
            }));
        }
        prev_pos = Some(src_pos);
        write(&mut seen_order, b, true)?;
    }
    if !read(&seen_order, 0)? {
        return Err(LoopEntryError::Output(VerifyError {
            at: verify::At::Block(0),
            rule: "entry block missing from OSR block order",
        }));
    }

    let mut back_edge = guard_filled(n, false, alloc);
    let mut invoke_normal = guard_filled(n, false, alloc);
    for &src in cfg.rpo.as_slice() {
        work.blocks_visited += 1;
        // Selection can fold away arms that entry_variant still copies.
        // Only back edges depend on the emitted order.
        let sb = index(src)?;
        if read(&seen_order, sb)? {
            let src_pos = read(ord_pos, sb)?;
            for &dst in cfg.succs(src) {
                work.edges_traversed += 1;
                let db = index(dst)?;
                if dst != 0
                    && let Some(&dst_pos) = ord_pos.get(db)
                    && dst_pos != NONE
                    && dst_pos <= src_pos
                {
                    write(&mut back_edge, db, true)?;
                }
            }
        }
        if !view.block(Block(src)).is_empty()
            && let Some(normal) = normal_successor(view, view.terminator(Block(src)))
        {
            // A variant head cannot add a predecessor to a normal return block.
            write(&mut invoke_normal, normal.index(), true)?;
        }
    }

    // Any header that can get back to block zero would copy the original entry.
    let mut reaches_entry = guard_filled(n, false, alloc);
    let mut queue = scratch_vec(0, alloc);
    write(&mut reaches_entry, 0, true)?;
    queue.push(0u32);
    let mut head = 0;
    while let Some(&cur) = queue.get(head) {
        head += 1;
        work.blocks_visited += 1;
        for &pred in cfg.preds(cur) {
            work.edges_traversed += 1;
            let p = index(pred)?;
            if !read(&reaches_entry, p)? {
                write(&mut reaches_entry, p, true)?;
                queue.push(pred);
            }
        }
    }

    let mut header_idx = guard_filled(n, NONE, alloc);
    let mut candidates = scratch_vec(0, alloc);
    let mut region = guard_filled(n, false, alloc);
    queue.clear();
    for &b in order {
        work.blocks_visited += 1;
        if b < n
            && read(&seen_order, b)?
            && read(&header_idx, b)? == NONE
            && read(&back_edge, b)?
            && !read(&reaches_entry, b)?
            && !read(&invoke_normal, b)?
        {
            let block = number(b)?;
            if view.block_kind(Block(block)) != BlockKind::Normal {
                continue;
            }
            write(&mut header_idx, b, number(candidates.len())?)?;
            write(&mut region, b, true)?;
            candidates.push(block);
            queue.push(block);
        }
    }

    // Only uses reachable from at least one candidate can contribute a row.
    head = 0;
    while let Some(&cur) = queue.get(head) {
        head += 1;
        work.blocks_visited += 1;
        for &dst in cfg.succs(cur) {
            work.edges_traversed += 1;
            let db = index(dst)?;
            if !read(&region, db)? {
                write(&mut region, db, true)?;
                queue.push(dst);
            }
        }
    }
    Ok(OsrCfg { cfg, candidates, header_idx, region })
}

/// Use sites grouped by value or slot number.
struct Buckets<'a> {
    offsets: GuardedVec<'a, usize>,
    pairs: GuardedVec<'a, (u32, u32)>,
    data: GuardedVec<'a, u32>,
}

impl<'a> Buckets<'a> {
    fn new(n: usize, alloc: Alloc<'a>) -> Self {
        Self {
            offsets: guard_filled(n, 0, alloc),
            pairs: scratch_vec(0, alloc),
            data: scratch_vec(0, alloc),
        }
    }

    fn push(&mut self, row: u32, block: u32) -> Result<(), LoopEntryError> {
        let count = self.offsets.get_mut(index(row)?).ok_or(LoopEntryError::TooLarge)?;
        *count = count.checked_add(1).ok_or(LoopEntryError::TooLarge)?;
        self.pairs.push((row, block));
        Ok(())
    }

    fn finish(&mut self) -> Result<(), LoopEntryError> {
        // Prefix sums give row ends. Scatter backwards to leave row starts in
        // the same column, preserving insertion order without a cursor copy.
        let mut end = 0usize;
        for count in self.offsets.iter_mut() {
            end = end.checked_add(*count).ok_or(LoopEntryError::TooLarge)?;
            *count = end;
        }
        self.data.resize(end, 0);
        while let Some((row, block)) = self.pairs.pop() {
            let cursor = self.offsets.get_mut(index(row)?).ok_or(LoopEntryError::TooLarge)?;
            *cursor = cursor.checked_sub(1).ok_or(LoopEntryError::TooLarge)?;
            write(&mut self.data, *cursor, block)?;
        }
        with alloc = self.pairs.1 { self.pairs.0.clear_and_free() }
        Ok(())
    }

    fn row(&self, at: usize) -> Result<&[u32], LoopEntryError> {
        let start = read(&self.offsets, at)?;
        let end = self.offsets.get(at + 1).copied().unwrap_or(self.data.len());
        self.data.get(start..end).ok_or(LoopEntryError::TooLarge)
    }
}

struct OsrUses<'a> {
    values: Buckets<'a>,
    slots: Buckets<'a>,
    overflow: GuardedVec<'a, u32>,
}

fn osr_uses<'a>(
    view: &View<'_>,
    inst_block: &[u32],
    region: &[bool],
    work: &mut OsrPlanWork,
    alloc: Alloc<'a>,
) -> Result<OsrUses<'a>, LoopEntryError> {
    let n = number(view.len())?;
    let mut values = Buckets::new(view.len(), alloc);
    let mut slots = Buckets::new(view.slots.len(), alloc);
    let mut overflow = scratch_vec(0, alloc);
    let mut last_value = guard_filled(view.len(), NONE, alloc);
    let mut last_slot = guard_filled(view.slots.len(), NONE, alloc);
    for b in 0..view.blocks() {
        if !read(region, b)? {
            continue;
        }
        work.blocks_visited += 1;
        let block = number(b)?;
        for inst in view.block(Block(block)) {
            work.insts_scanned += 1;
            if view.op(inst) == Op::SlotAddr {
                let slot = view.operands(inst).slot().0;
                let si = index(slot)?;
                if n.checked_add(slot).is_none_or(|k| k == NONE) || si >= view.slots.len() {
                    if overflow.last() != Some(&block) {
                        overflow.push(block);
                    }
                } else if read(&last_slot, si)? != block {
                    write(&mut last_slot, si, block)?;
                    slots.push(slot, block)?;
                }
                continue;
            }
            // Local instructions kill their uses before entry. Parameters
            // are live at their own header, so keep those seeds.
            let mut record = |v: u32| -> Result<(), LoopEntryError> {
                let vi = index(v)?;
                if vi >= view.len() || read(&last_value, vi)? == block {
                    return Ok(());
                }
                if read(inst_block, vi)? == block && view.op(vi) != Op::Param {
                    return Ok(());
                }
                write(&mut last_value, vi, block)?;
                values.push(v, block)
            };
            let mut result = Ok(());
            view.each_value(inst, |v| {
                if result.is_ok() {
                    result = record(v);
                }
            });
            result?;
        }
    }
    values.finish()?;
    slots.finish()?;
    Ok(OsrUses { values, slots, overflow })
}

/// Reverse RPO visits children before their immediate dominators. Mark only
/// parents so a candidate never counts as its own strict descendant.
fn refresh_dom_cands(
    cfg: &crate::cfg::CfgAnalysis<Alloc<'_>>,
    header_idx: &[u32],
    counts: &[Option<usize>],
    dom_has_cand: &mut [bool],
) -> Result<(), LoopEntryError> {
    dom_has_cand.fill(false);
    for &block in cfg.rpo.as_slice().iter().rev() {
        let b = index(block)?;
        let h = read(header_idx, b)?;
        let eligible = h != NONE && read(counts, index(h)?)?.is_some();
        if (eligible || read(dom_has_cand, b)?) && block != 0 {
            let parent = cfg.idom(block);
            if parent != NONE && parent != block {
                write(dom_has_cand, index(parent)?, true)?;
            }
        }
    }
    Ok(())
}

/// Walk from all uses of one key together. A block receives that key at most
/// once, even when the uses converge or a back edge returns to a seed.
fn walk_osr_keys(
    view: &View<'_>,
    inst_block: &[u32],
    cfg: &OsrCfg<'_>,
    uses: &OsrUses<'_>,
    keys: &mut HeaderKeys<'_>,
    work: &mut OsrPlanWork,
    alloc: Alloc<'_>,
) -> Result<(), LoopEntryError> {
    #[derive(Clone, Copy)]
    enum Source {
        InvalidSlot,
        Value { def: u32, external: bool },
        Slot,
    }

    let mut seen = guard_filled(view.blocks(), 0u32, alloc);
    let mut unkilled_count = guard_filled(view.blocks(), 0usize, alloc);
    let mut group_seen = guard_filled(view.blocks(), 0u32, alloc);
    let mut group_count = guard_filled(view.blocks(), 0usize, alloc);
    let mut group_stamp = 0u32;
    let mut last_group = None;
    let mut stack = scratch_vec(0, alloc);
    let mut stamp = 0u32;
    let mut walk = |seeds: &[u32], source: Source, key: LiveKey, passable: bool,
                    keys: &mut HeaderKeys<'_>| -> Result<u64, LoopEntryError> {
        let start = work.walk_steps;
        if stamp == u32::MAX {
            seen.fill(0);
            stamp = 1;
        } else {
            stamp += 1;
        }
        // Consecutive internal definitions with the same kill boundary can
        // share saturation. Slots and external values have no regional kill.
        let group = match source {
            Source::Value { def, external: false } => Some(def),
            Source::Value { external: true, .. } | Source::Slot | Source::InvalidSlot => None,
        };
        if group != last_group {
            if group_stamp == u32::MAX {
                group_seen.fill(0);
                group_stamp = 1;
            } else {
                group_stamp += 1;
            }
            last_group = group;
        }
        let limit = keys.max_live;
        let advance = |count: usize| {
            if passable { count.saturating_add(1) } else { limit.saturating_add(1) }
        };
        let mut visit = |block: u32, stack: &mut GuardedVec<'_, u32>| -> Result<(), LoopEntryError> {
            let b = index(block)?;
            // Saturated unkilled walks already disqualified every candidate
            // that can reach this block, even for later internal values.
            let count = read(&unkilled_count, b)?;
            if count > limit || !read(&cfg.region, b)? || read(&seen, b)? == stamp {
                return Ok(());
            }
            write(&mut seen, b, stamp)?;
            if let Some(def) = group {
                if block == def {
                    return Ok(());
                }
                let gc = if read(&group_seen, b)? == group_stamp {
                    read(&group_count, b)?
                } else {
                    0
                };
                if gc > limit {
                    return Ok(());
                }
                write(&mut group_seen, b, group_stamp)?;
                write(&mut group_count, b, advance(gc))?;
            } else {
                write(&mut unkilled_count, b, advance(count))?;
            }
            stack.push(block);
            Ok(())
        };
        for &seed in seeds {
            work.walk_steps += 1;
            visit(seed, &mut stack)?;
        }
        while let Some(block) = stack.pop() {
            work.walk_steps += 1;
            let b = index(block)?;
            keys.record(read(&cfg.header_idx, b)?, key, passable)?;
            for &pred in cfg.cfg.preds(block) {
                work.walk_steps += 1;
                visit(pred, &mut stack)?;
            }
        }
        Ok(work.walk_steps - start)
    };

    let mut dom_has_cand = guard_filled(view.blocks(), false, alloc);
    refresh_dom_cands(&cfg.cfg, &cfg.header_idx, &keys.counts, &mut dom_has_cand)?;
    let mut last_remaining = keys.remaining;
    let mut steps_since_refresh = 0u64;
    let refresh_cost = u64::try_from(view.blocks()).map_err(|_| LoopEntryError::TooLarge)?;
    if !uses.overflow.is_empty() {
        steps_since_refresh += walk(&uses.overflow, Source::InvalidSlot, LiveKey(0), false, keys)?;
    }
    // Key order is also insertion order in each header's output bucket.
    for vi in 0..view.len() {
        if keys.remaining == 0 {
            break;
        }
        let seeds = uses.values.row(vi)?;
        if seeds.is_empty() {
            continue;
        }
        // Eligibility only shrinks. Stale marks cost extra walks, so charge
        // each linear refresh to at least one block count of prior work.
        if keys.remaining < last_remaining && steps_since_refresh >= refresh_cost {
            refresh_dom_cands(&cfg.cfg, &cfg.header_idx, &keys.counts, &mut dom_has_cand)?;
            last_remaining = keys.remaining;
            steps_since_refresh = 0;
        }
        let def = read(inst_block, vi)?;
        let def_i = index(def)?;
        let is_param = view.op(vi) == Op::Param;
        let passable = is_passable_ty(Ty(read(view.tys, vi)?), view.head.ptr_bits);
        let key = LiveKey(number(vi)?);
        // A used parameter is live at its own entry. Every other live-in
        // header must be strictly dominated by the SSA definition.
        if is_param {
            keys.record(read(&cfg.header_idx, def_i)?, key, passable)?;
        }
        if !read(&dom_has_cand, def_i)? || (is_param && seeds == [def]) {
            continue;
        }
        let source = Source::Value { def, external: !read(&cfg.region, def_i)? };
        steps_since_refresh += walk(seeds, source, key, passable, keys)?;
    }
    let base = number(view.len())?;
    for si in 0..view.slots.len() {
        if keys.remaining == 0 {
            break;
        }
        let seeds = uses.slots.row(si)?;
        if !seeds.is_empty() {
            let key = base.checked_add(number(si)?).ok_or(LoopEntryError::TooLarge)?;
            if key == NONE {
                return Err(LoopEntryError::TooLarge);
            }
            walk(seeds, Source::Slot, LiveKey(key), true, keys)?;
        }
    }
    Ok(())
}

/// The variant of `view` entered at `header` with the words of `live` (the module's "The
/// convention"), every buffer in `alloc`. `view` must be verified (`crate::verify`).
pub fn entry_variant<A: Allocator + Copy>(
    view: View<'_>,
    header: Block,
    live: &[LiveKey],
    alloc: A,
) -> Result<Func<A>, LoopEntryError> {
    entry_variant_planted(view, header, live, Plant::None, alloc)
}

/// [`entry_variant`] with a planted bug, which only test builds act on.
pub fn entry_variant_planted<A: Allocator + Copy>(
    view: View<'_>,
    header: Block,
    live: &[LiveKey],
    plant: Plant,
    alloc: A,
) -> Result<Func<A>, LoopEntryError> {
    let scratch = Erased::new(alloc);
    let grant = scratch.handle();
    let plant = if cfg!(test) { plant } else { Plant::None };
    let blocks = view.blocks();
    let h = header.index();
    if h == 0 || h >= blocks {
        return Err(LoopEntryError::Header { header: header.0 });
    }
    let own = view.sigs.get(index(view.head.sig)?).ok_or(LoopEntryError::Header { header: header.0 })?;
    if own.bits & SigRec::VARIADIC != 0 {
        return Err(LoopEntryError::Variadic);
    }
    let Ok(params) = u16::try_from(live.len()) else { return Err(LoopEntryError::TooLarge) };
    let values = view.len();
    let limit = index(NONE)?;
    if values.checked_add(view.slots.len()).map_or(true, |it| it >= limit) {
        return Err(LoopEntryError::TooLarge);
    }
    let mut def_block = block_of(&view, grant)?;
    let region = reach(&view, header.0, grant)?;
    if read(&region, 0)? {
        return Err(LoopEntryError::EntryReached { header: header.0 });
    }
    let rows = rows(&view, live, grant)?;
    let word = Ty::int(view.head.ptr_bits).ok_or(LoopEntryError::TooLarge)?;
    let header_params = view.params(header);
    // Per value: listed, and whether its definition is copied (then it is demoted, unless it
    // is a parameter of the header, which the head's `jump` passes).
    let mut listed = guard_filled(values, false, grant);
    let mut demoted = guard_filled(values, false, grant);
    for row in rows.iter() {
        if let Row::Value(v) = *row {
            let at = index(v)?;
            write(&mut listed, at, true)?;
            let defined = index(read(&def_block, at)?)?;
            if read(&region, defined)? && !header_params.contains(&at) {
                write(&mut demoted, at, true)?;
            }
        }
    }
    // A verified normal return block has exactly one incoming edge. Its first
    // instruction can therefore spill the result without touching unwind or label paths.
    let mut normal_result = guard_filled(blocks, NONE, grant);
    for (b, _) in region.iter().enumerate().filter(|(_, reached)| **reached) {
        let at = view.terminator(Block(number(b)?));
        if let Some(normal) = normal_successor(&view, at) {
            if normal == header {
                // The variant's head would introduce a second predecessor.
                return Err(LoopEntryError::Header { header: header.0 });
            }
            if read(&demoted, at)? {
                write(&mut def_block, at, normal.0)?;
                write(&mut normal_result, normal.index(), number(at)?)?;
            }
        }
    }

    let mut func = view.to_func_in(alloc);
    func.ops.clear();
    func.flags.clear();
    func.tys.clear();
    func.data.clear();
    func.extra.clear();
    func.attrs.clear();
    func.locs.clear();
    func.block_starts.clear();
    func.block_kinds.clear();
    func.slots.clear();
    func.variables.clear();
    // The slots: the function's own but those the fast frame keeps (listed), then one a
    // demoted value.
    let mut kept = guard_filled(view.slots.len(), false, grant);
    for row in rows.iter() {
        if let Row::Slot(s) = *row {
            write(&mut kept, index(s)?, true)?;
        }
    }
    let mut slot_row = guard_filled(view.slots.len(), NONE, grant);
    for (slot, rec) in view.slots.iter().enumerate() {
        if !read(&kept, slot)? {
            write(&mut slot_row, slot, number(func.slots.len())?)?;
            func.slots.push(*rec);
        }
    }
    for var in view.variables {
        let row = read(&slot_row, index(var.slot)?)?;
        if row != NONE {
            let mut var = *var;
            var.slot = row;
            func.variables.push(var);
        }
    }
    // The signature: a word a row, the function's returns.
    let Ok(first) = u32::try_from(func.sig_params.len()) else { return Err(LoopEntryError::TooLarge) };
    let word_param = ParamRec { facts: 0, ty: word.0, ext: Ext::None.to_byte(), kind: ParamKind::Value.to_byte() };
    for _ in 0..rows.len() {
        func.sig_params.push(word_param);
    }
    let rets_at = index(own.first)?.checked_add(usize::from(own.params)).ok_or(LoopEntryError::TooLarge)?;
    let end = rets_at.checked_add(usize::from(own.rets)).ok_or(LoopEntryError::TooLarge)?;
    let returns = view.sig_params.get(rets_at..end).ok_or(LoopEntryError::TooLarge)?;
    func.sig_params.extend_from_slice(returns);
    number(func.sig_params.len())?;
    func.head.sig = number(func.sigs.len())?;
    func.sigs.push(SigRec { first, params, rets: own.rets, conv: own.conv, bits: 0, pad: [0; 2] });

    // Block 0 is the head; then the blocks reached from the header, in the function's order.
    let mut block_map = guard_filled(blocks, NONE, grant);
    let mut tail = 1u32;
    for (b, _) in region.iter().enumerate().filter(|(_, reached)| **reached) {
        write(&mut block_map, b, tail)?;
        tail = tail.checked_add(1).ok_or(LoopEntryError::TooLarge)?;
    }
    let mut e = Emit {
        view,
        plant,
        func,
        map: guard_filled(values, NONE, grant),
        block_map,
        slot_row,
        slot_ptr: guard_filled(view.slots.len(), NONE, grant),
        demoted,
        demote_addr: guard_filled(values, NONE, grant),
        def_block,
        current: NONE,
        fetched: guard_filled(values, NONE, grant),
        fetched_in: guard_filled(values, NONE, grant),
        fixups: scratch_vec(0, grant),
    };

    // ---- the head ----
    e.begin(BlockKind::Normal)?;
    let mut words = scratch_vec(rows.len(), grant);
    for _ in 0..rows.len() {
        words.push(e.raw(Op::Param, 0, word, 0, 0, 0)?);
    }
    if plant == Plant::RowsRotated && !words.is_empty() {
        words.rotate_right(1);
    }
    for (row, &w) in rows.iter().zip(words.iter()) {
        match *row {
            Row::Value(v) => {
                let at = index(v)?;
                let ty = Ty(read(view.tys, at)?);
                let made = e.from_word(w, word, ty, v)?;
                if read(&e.demoted, at)? {
                    let addr = e.demote_slot(ty, view.head.ptr_bits)?;
                    write(&mut e.demote_addr, at, addr)?;
                    e.store(made, addr, ty)?;
                } else {
                    write(&mut e.map, at, made)?;
                }
            }
            Row::Slot(s) => {
                let ptr = e.push(Op::FromExposed, Ty::PTR, &[w])?;
                write(&mut e.slot_ptr, index(s)?, ptr)?;
            }
        }
    }
    // The header's parameters: the head's value of each listed one, `uninit` for another.
    let mut args = scratch_vec(header_params.len(), grant);
    for at in header_params.start..header_params.end {
        let arg = match read(&listed, at)? {
            true => read(&e.map, at)?,
            false => e.push(Op::Uninit, Ty(read(view.tys, at)?), &[])?,
        };
        args.push(arg);
    }
    let start = number(e.func.extra.len())?;
    e.func.extra.push(read(&e.block_map, h)?);
    e.func.extra.push(number(args.len())?);
    e.func.extra.extend_from_slice(args.as_slice());
    e.raw(Op::Jump, 0, Ty::NONE, start, 0, 0)?;
    // The header's parameters are the header's own from here on.
    for at in header_params.start..header_params.end {
        write(&mut e.map, at, NONE)?;
    }

    // ---- the blocks reached from the header ----
    for (b, _) in region.iter().enumerate().filter(|(_, reached)| **reached) {
        let block = Block(number(b)?);
        e.begin(view.block_kind(block))?;
        e.current = number(b)?;
        let params = view.params(block);
        for at in params.start..params.end {
            let param = e.raw(Op::Param, read(view.flags, at)?, Ty(read(view.tys, at)?), 0, read(view.attrs, at)?, read(view.locs, at)?)?;
            write(&mut e.map, at, param)?;
        }
        for at in params.start..params.end {
            e.spill(at)?;
        }
        let result = read(&normal_result, b)?;
        if result != NONE {
            e.spill(index(result)?)?;
        }
        for at in params.end..view.block(block).end {
            e.inst(at)?;
        }
    }

    // Every value named in a copied operand becomes its value here.
    let Emit { mut func, map, fixups, .. } = e;
    for &(place, in_data) in fixups.iter() {
        let word = match in_data {
            true => func.data.get_mut(index(place)?),
            false => func.extra.get_mut(index(place)?),
        }.ok_or(LoopEntryError::TooLarge)?;
        // Header parameters are never demoted, so every use reaches this
        // fixup. Only an unused parameter can take the head's uninit.
        let value = index(*word)?;
        let to = read(&map, value)?;
        if to == NONE || (header_params.contains(&value) && !read(&listed, value)?) {
            return Err(LoopEntryError::NotInMap { value: *word });
        }
        *word = to;
    }
    if u32::try_from(func.ops.len()).is_err() || u32::try_from(func.extra.len()).is_err() {
        return Err(LoopEntryError::TooLarge);
    }
    // A missing outer-loop live-in can still have a mapped definition
    // on the next iteration. The new entry path bypasses that definition.
    verify::verify_in(func.view(), func.allocator()).map_err(LoopEntryError::Output)?;
    Ok(func)
}

/// A row of the loop map, read.
#[derive(Clone, Copy)]
enum Row {
    Value(u32),
    Slot(u32),
}

/// The keys read into rows: sorted, each once, each a value of a type with a word or a slot.
fn rows<'a>(view: &View<'_>, live: &[LiveKey], grant: Alloc<'a>) -> Result<GuardedVec<'a, Row>, LoopEntryError> {
    let values = view.len();
    let mut rows = scratch_vec(live.len(), grant);
    let mut last: Option<u32> = None;
    for &LiveKey(key) in live {
        if last.is_some_and(|it| it >= key) {
            return Err(LoopEntryError::Unsorted { key });
        }
        last = Some(key);
        let at = index(key)?;
        if at < values {
            let ty = Ty(read(view.tys, at)?);
            if !is_passable_ty(ty, view.head.ptr_bits) {
                return Err(LoopEntryError::Unpassable { value: key, ty: ty.0 });
            }
            rows.push(Row::Value(key));
        } else if at - values < view.slots.len() {
            rows.push(Row::Slot(number(at - values)?));
        } else {
            return Err(LoopEntryError::Key { key });
        }
    }
    Ok(rows)
}

/// How a value of `ty` is made from its word.
#[derive(Clone, Copy, PartialEq, Eq)]
enum WordForm {
    Same,
    Trunc,
    F64,
    F32,
    Ptr,
}

fn word_form(ty: Ty, ptr_bits: u32) -> Option<WordForm> {
    let word = Ty::int(ptr_bits)?;
    if ty == word {
        return Some(WordForm::Same);
    }
    if ty == Ty::PTR {
        return Some(WordForm::Ptr);
    }
    if ty == Ty::F64 && ptr_bits == 64 {
        return Some(WordForm::F64);
    }
    if ty == Ty::F32 {
        return Some(WordForm::F32);
    }
    if [Ty::I1, Ty::I8, Ty::I16, Ty::I32, Ty::I64].contains(&ty) && ty.bits(ptr_bits) < ptr_bits {
        return Some(WordForm::Trunc);
    }
    None
}

/// Per instruction, its block.
fn block_of<'a>(view: &View<'_>, grant: Alloc<'a>) -> Result<GuardedVec<'a, u32>, LoopEntryError> {
    let mut of = guard_filled(view.len(), NONE, grant);
    for b in 0..view.blocks() {
        for at in view.block(Block(number(b)?)) {
            write(&mut of, at, number(b)?)?;
        }
    }
    Ok(of)
}

/// Calls `f` with each block the terminator `at` names (every edge, unwind and label too).
fn successors(view: &View<'_>, at: usize, mut f: impl FnMut(u32) -> Result<(), LoopEntryError>) -> Result<(), LoopEntryError> {
    let inst = number(at)?;
    let op = view.checked_op(at).ok_or(LoopEntryError::Output(VerifyError {
        at: verify::At::Inst { inst, op: "?" },
        rule: "invalid terminator opcode",
    }))?;
    let Layout::Extra(fields) = op.info().layout else { return Ok(()) };
    let invalid = |rule: &'static str| LoopEntryError::Output(VerifyError {
        at: verify::At::Inst { inst, op: op.name() },
        rule,
    });
    let start = index(*view.data.get(at).ok_or_else(|| invalid("missing terminator data"))?)?;
    let words = view.extra.get(start..).ok_or_else(|| invalid("invalid terminator operand offset"))?;
    let ty = *view.tys.get(at).ok_or_else(|| invalid("missing terminator type"))?;
    let mut visit = |word: Word| {
        if let Word::Block(block) = word {
            if index(block)? >= view.blocks() {
                return Err(invalid("successor outside the block table"));
            }
            f(block)?;
        }
        Ok(())
    };
    walk(words, fields, Ty(ty), view.tys, &mut visit).map_err(|error| match error {
        WalkError::Short => invalid("truncated terminator operands"),
        WalkError::NoScrutinee => invalid("missing or invalid switch scrutinee"),
        WalkError::Visit(error) => error,
    })?;
    Ok(())
}

/// The blocks reached from `from`, itself included.
fn reach<'a>(view: &View<'_>, from: u32, grant: Alloc<'a>) -> Result<GuardedVec<'a, bool>, LoopEntryError> {
    let mut seen = guard_filled(view.blocks(), false, grant);
    let mut work = scratch_vec(0, grant);
    write(&mut seen, index(from)?, true)?;
    work.push(from);
    while let Some(b) = work.pop() {
        let block = Block(b);
        if view.block(block).is_empty() {
            continue;
        }
        successors(view, view.terminator(block), |to| {
            let reached = seen.get_mut(index(to)?).ok_or(LoopEntryError::Header { header: to })?;
            if !*reached {
                *reached = true;
                work.push(to);
            }
            Ok(())
        })?;
    }
    Ok(seen)
}

struct Emit<'v, 'a, A: Allocator + Copy> {
    view: View<'v>,
    plant: Plant,
    func: Func<A>,
    /// Per value of the function: its value here, [`NONE`] if nothing made it yet.
    map: GuardedVec<'a, u32>,
    /// Per block of the function: its block here, [`NONE`] if it is not copied.
    block_map: GuardedVec<'a, u32>,
    /// Per slot of the function: its row here, [`NONE`] for one the fast frame keeps.
    slot_row: GuardedVec<'a, u32>,
    /// Per slot of the function the fast frame keeps: the head's pointer to it.
    slot_ptr: GuardedVec<'a, u32>,
    demoted: GuardedVec<'a, bool>,
    /// Per demoted value: the head's address of its slot.
    demote_addr: GuardedVec<'a, u32>,
    /// Per demoted value: its defining block (a terminator's normal successor).
    def_block: GuardedVec<'a, u32>,
    /// The function's block being copied.
    current: u32,
    /// Per demoted value: its load in the block `fetched_in` names.
    fetched: GuardedVec<'a, u32>,
    fetched_in: GuardedVec<'a, u32>,
    /// The places that hold a value of the function, to be its value here once every block
    /// is copied: an index of `data` if the flag is set, else of `extra`.
    fixups: GuardedVec<'a, (u32, bool)>,
}

impl<A: Allocator + Copy> Emit<'_, '_, A> {
    fn begin(&mut self, kind: BlockKind) -> Result<(), LoopEntryError> {
        self.func.block_starts.push(number(self.func.ops.len())?);
        self.func.block_kinds.push(kind.to_byte());
        Ok(())
    }

    fn raw(&mut self, op: Op, flags: u8, ty: Ty, data: u32, attrs: u32, loc: u32) -> Result<u32, LoopEntryError> {
        let at = number(self.func.ops.len())?;
        self.func.ops.push(op.to_byte());
        self.func.flags.push(flags);
        self.func.tys.push(ty.0);
        self.func.data.push(data);
        self.func.attrs.push(attrs);
        self.func.locs.push(loc);
        Ok(at)
    }

    /// An instruction of the pass's own: no flags, no memory promise (an access of alignment
    /// 1), no location; its operands `words` as its layout has them.
    fn push(&mut self, op: Op, ty: Ty, words: &[u32]) -> Result<u32, LoopEntryError> {
        let data = match op.info().layout {
            Layout::None => 0,
            Layout::Data(_) => read(words, 0)?,
            Layout::Extra(_) => {
                let start = number(self.func.extra.len())?;
                self.func.extra.extend_from_slice(words);
                start
            }
        };
        self.raw(op, 0, ty, data, 0, 0)
    }

    /// The value `v` of type `ty` from its word `w` (the module's "The convention").
    fn from_word(&mut self, w: u32, word: Ty, ty: Ty, v: u32) -> Result<u32, LoopEntryError> {
        let form = word_form(ty, self.view.head.ptr_bits).ok_or(LoopEntryError::Unpassable { value: v, ty: ty.0 })?;
        Ok(match form {
            WordForm::Same => w,
            WordForm::Trunc => self.push(Op::Trunc, ty, &[w])?,
            WordForm::F64 => self.push(Op::Bitcast, Ty::F64, &[w])?,
            WordForm::F32 => {
                let low = match word == Ty::I32 {
                    true => w,
                    false => self.push(Op::Trunc, Ty::I32, &[w])?,
                };
                self.push(Op::Bitcast, Ty::F32, &[low])?
            }
            WordForm::Ptr => self.push(Op::FromExposed, Ty::PTR, &[w])?,
        })
    }

    /// A slot of the variant's own for a demoted value of `ty`; its address, made in the head
    /// (which dominates every block).
    fn demote_slot(&mut self, ty: Ty, ptr_bits: u32) -> Result<u32, LoopEntryError> {
        let bytes = match ty == Ty::I1 {
            true => 1,
            false => crate::arith::ceil_div_u32(ty.bits(ptr_bits), 8),
        };
        let Ok(row) = u32::try_from(self.func.slots.len()) else { return Err(LoopEntryError::TooLarge) };
        let Ok(align) = u8::try_from(bytes.trailing_zeros()) else { return Err(LoopEntryError::TooLarge) };
        self.func.slots.push(SlotRec { size: bytes, align, kind: SlotKind::Temp.to_byte(), pad: [0; 2] });
        self.push(Op::SlotAddr, Ty::PTR, &[row])
    }

    /// Stores `value` of `ty` at `addr`: an `i1` as a byte.
    fn store(&mut self, value: u32, addr: u32, ty: Ty) -> Result<(), LoopEntryError> {
        let stored = match ty == Ty::I1 {
            true => self.push(Op::Zext, Ty::I8, &[value])?,
            false => value,
        };
        self.push(Op::Store, Ty::NONE, &[stored, addr, 0])?;
        Ok(())
    }

    /// Stores the function's value `at`, made in this block, to its slot if it is demoted. It
    /// is named by a fixup: a normal return block may precede its defining terminator.
    fn spill(&mut self, at: usize) -> Result<(), LoopEntryError> {
        if !read(&self.demoted, at)? || self.plant == Plant::NoSpill {
            return Ok(());
        }
        let (addr, ty) = (read(&self.demote_addr, at)?, Ty(read(self.view.tys, at)?));
        let start = number(self.func.extra.len())?;
        if ty == Ty::I1 {
            let byte = self.raw(Op::Zext, 0, Ty::I8, number(at)?, 0, 0)?;
            self.fixups.push((byte, true));
            self.func.extra.push(byte);
        } else {
            self.fixups.push((start, false));
            self.func.extra.push(number(at)?);
        }
        self.func.extra.extend_from_slice(&[addr, 0]);
        self.raw(Op::Store, 0, Ty::NONE, start, 0, 0)?;
        Ok(())
    }

    /// Makes the demoted `value` usable in the current block: a load, once per block, in any
    /// block but its definition's.
    fn fetch(&mut self, value: u32) -> Result<(), LoopEntryError> {
        let at = index(value)?;
        if !read(&self.demoted, at)? || read(&self.def_block, at)? == self.current || read(&self.fetched_in, at)? == self.current {
            return Ok(());
        }
        let (ty, addr) = (Ty(read(self.view.tys, at)?), read(&self.demote_addr, at)?);
        let new = match ty == Ty::I1 {
            true => {
                let byte = self.push(Op::Load, Ty::I8, &[addr, 0])?;
                self.push(Op::Trunc, Ty::I1, &[byte])?
            }
            false => self.push(Op::Load, ty, &[addr, 0])?,
        };
        write(&mut self.fetched, at, new)?;
        write(&mut self.fetched_in, at, self.current)?;
        Ok(())
    }

    /// Appends the operands `fields` of instruction `inst` to `extra`, each value, block and
    /// slot as the variant names it.
    fn rewrite(&mut self, inst: usize, fields: &'static [Field]) -> Result<(), LoopEntryError> {
        let view = self.view;
        let offset = index(read(view.data, inst)?)?;
        let words = view.extra.get(offset..).ok_or(LoopEntryError::TooLarge)?;
        let ty = Ty(read(view.tys, inst)?);
        rewrite_fields(words, fields, ty, view.tys, &mut LoopRewrite { emit: self, inst })
    }

    /// Copies instruction `at`, its operands as the variant names them.
    fn copy(&mut self, at: usize) -> Result<u32, LoopEntryError> {
        let view = self.view;
        let op = view.op(at);
        let new = number(self.func.ops.len())?;
        let data = match op.info().layout {
            Layout::None => 0,
            Layout::Data(field) => {
                let word = read(view.data, at)?;
                match field {
                    Field::Value if read(&self.fetched_in, index(word)?)? == self.current => read(&self.fetched, index(word)?)?,
                    Field::Value => {
                        self.fixups.push((new, true));
                        word
                    }
                    Field::Slot => {
                        let row = read(&self.slot_row, index(word)?)?;
                        if row == NONE {
                            return Err(LoopEntryError::RowSlotOperand { inst: number(at)? });
                        }
                        row
                    }
                    Field::Block => read(&self.block_map, index(word)?)?,
                    Field::Imm | Field::Offset | Field::IntCond | Field::FloatCond | Field::Rmw
                    | Field::Ref | Field::Sig | Field::Intrinsic | Field::Asm | Field::Target
                    | Field::Values | Field::Blocks | Field::Mask | Field::Const | Field::Cases => word,
                }
            }
            Layout::Extra(fields) => {
                let start = number(self.func.extra.len())?;
                self.rewrite(at, fields)?;
                start
            }
        };
        self.raw(op, read(view.flags, at)?, Ty(read(view.tys, at)?), data, read(view.attrs, at)?, read(view.locs, at)?)
    }

    /// The function's instruction `at`, not a parameter, as the variant has it.
    fn inst(&mut self, at: usize) -> Result<(), LoopEntryError> {
        let view = self.view;
        let op = view.op(at);
        if let Op::SlotAddr | Op::SlotLive | Op::SlotDead = op {
            let slot = index(read(view.data, at)?)?;
            // Recreating an address-taken slot in this frame would lose its
            // contents and break aliases held by pointers from the fast frame.
            if op == Op::SlotAddr && read(&self.slot_row, slot)? != NONE {
                return Err(LoopEntryError::NotInMap { value: number(view.len().checked_add(slot).ok_or(LoopEntryError::TooLarge)?)? });
            }
            if read(&self.slot_row, slot)? == NONE {
                // A slot the fast frame keeps: its address is the head's pointer, its storage
                // the fast frame's.
                if op == Op::SlotAddr {
                    write(&mut self.map, at, read(&self.slot_ptr, slot)?)?;
                }
                return Ok(());
            }
        }
        let mut fetched = Ok(());
        view.try_each_value(at, |value| {
            if fetched.is_ok() {
                fetched = self.fetch(value);
            }
        }).ok_or(LoopEntryError::TooLarge)?;
        fetched?;
        let copied = self.copy(at)?;
        write(&mut self.map, at, copied)?;
        // A terminator's result is available only on its normal edge.
        if !op.is_terminator() {
            self.spill(at)?;
        }
        Ok(())
    }
}

struct LoopRewrite<'e, 'v, 'a, A: Allocator + Copy> {
    emit: &'e mut Emit<'v, 'a, A>,
    inst: usize,
}

impl<A: Allocator + Copy> RewriteSink for LoopRewrite<'_, '_, '_, A> {
    type Error = LoopEntryError;

    fn put_value(&mut self, value: u32) -> Result<(), Self::Error> {
        let e = &mut *self.emit;
        if read(&e.fetched_in, index(value)?)? == e.current {
            e.func.extra.push(read(&e.fetched, index(value)?)?);
        } else {
            e.fixups.push((number(e.func.extra.len())?, false));
            e.func.extra.push(value);
        }
        Ok(())
    }

    fn put_block(&mut self, block: u32) -> Result<(), Self::Error> {
        // Every block a copied block names is reached from the header, so it is copied.
        self.emit.func.extra.push(read(&self.emit.block_map, index(block)?)?);
        Ok(())
    }

    fn put_slot(&mut self, slot: u32) -> Result<(), LoopEntryError> {
        let row = read(&self.emit.slot_row, index(slot)?)?;
        if row == NONE {
            return Err(LoopEntryError::RowSlotOperand { inst: number(self.inst)? });
        }
        self.emit.func.extra.push(row);
        Ok(())
    }

    fn push_word(&mut self, word: u32) {
        self.emit.func.extra.push(word);
    }

    fn push_words(&mut self, words: &[u32]) {
        self.emit.func.extra.extend_from_slice(words);
    }
}

#[cfg(test)]
mod plan_tests {
    use blaze_own::{Erased, testing::TestHeap};

    use super::{LiveKey, LoopEntryError, OsrHeaderDesc, block_of, number, plan_osr_entries};
    use crate::{
        BlockKind, Builder, Flags, Full, IntCond, Op, Ty,
        builder::{Param, Variadic},
        func::{Conv, NONE, SlotKind},
        tests::must_ok_msg,
        verify::{At, VerifyError},
    };

    #[test]
    fn missing_entry_and_non_increasing_positions_are_rejected() -> Result<(), LoopEntryError> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let [entry, exit] = [(); 2].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        b.jump((exit, &[]));
        b.begin(exit);
        b.ret(&[]);

        let func = must_ok_msg(b.finish_checked(), "entry and exit verify");
        let view = func.view();
        let scratch = Erased::new(TestHeap);
        let alloc = scratch.handle();
        let defs = block_of(&view, alloc)?;
        let orders: [&[usize]; 2] = [&[], &[1]];
        for order in orders {
            assert_eq!(
                plan_osr_entries(&view, order, &[0, 1], &defs, 1, alloc).err(),
                Some(LoopEntryError::Output(VerifyError {
                    at: At::Block(0),
                    rule: "entry block missing from OSR block order",
                })),
            );
        }
        for positions in [[1, 0], [0, 0]] {
            assert_eq!(
                plan_osr_entries(&view, &[0, 1], &positions, &defs, 1, alloc).err(),
                Some(LoopEntryError::Output(VerifyError {
                    at: At::Block(1),
                    rule: "non-increasing OSR block position",
                })),
            );
        }
        Ok(())
    }

    #[test]
    fn duplicate_order_and_folded_exit_preserve_live_keys() -> Result<(), LoopEntryError> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, header, exit] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let n = b.param(Ty::I64);
        b.jump((header, &[]));
        b.begin(header);
        let again = b.iconst(Ty::I1, 1);
        b.br(Flags::NONE, again, (header, &[]), (exit, &[]));
        b.begin(exit);
        b.ret(&[n]);

        let func = must_ok_msg(b.finish_checked(), "loop with live exit value verifies");
        let view = func.view();
        let scratch = Erased::new(TestHeap);
        let alloc = scratch.handle();
        let defs = block_of(&view, alloc)?;
        let order = [0, 1, 1, 2, 2, usize::MAX];
        let plan = plan_osr_entries(&view, &order, &[0, 1, 3], &defs, 1, alloc)?;
        assert_eq!(plan.work().insts_scanned, 3); // iconst, br, ret
        let desc = OsrHeaderDesc { header, live_start: 0, live_len: 1 };
        assert_eq!(plan.headers(), &[desc]);
        assert_eq!(plan.all_live_keys(), &[LiveKey(n.0)]);

        // Selection folds the branch, but the variant still copies the only use of n.
        let folded = plan_osr_entries(&view, &[0, 1], &[0, 1, NONE], &defs, 1, alloc)?;
        assert_eq!(folded.headers(), &[desc]);
        assert_eq!(folded.live_keys(desc)?, &[LiveKey(n.0)]);
        let _variant = folded.entry_variant(view, desc, TestHeap)?;
        Ok(())
    }

    #[test]
    fn backward_unwind_edge_does_not_make_cleanup_an_osr_header() -> Result<(), LoopEntryError> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let callee = b.reference(crate::func::RefKind::Func, 0);
        let entry = b.create_block(BlockKind::Normal);
        let cleanup = b.create_block(BlockKind::Cleanup);
        let call = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);
        b.begin(entry);
        b.jump((call, &[]));
        b.begin(cleanup);
        let exception = b.param(Ty::PTR);
        b.resume(exception);
        b.begin(call);
        let result = b.invoke(Flags::NONE, callee, sig, &[], exit, cleanup);
        b.begin(exit);
        b.ret(&[result]);

        let func = must_ok_msg(b.finish_checked(), "backward unwind edge verifies");
        let view = func.view();
        let scratch = Erased::new(TestHeap);
        let alloc = scratch.handle();
        let defs = block_of(&view, alloc)?;
        let plan = plan_osr_entries(&view, &[0, 1, 2, 3], &[0, 1, 2, 3], &defs, 1, alloc)?;
        assert!(plan.headers().is_empty());
        Ok(())
    }

    #[test]
    fn empty_rows_share_an_offset_but_require_a_recorded_header() -> Result<(), LoopEntryError> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let [entry, first, second, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        b.jump((first, &[]));
        for (header, next) in [(first, second), (second, exit)] {
            b.begin(header);
            let again = b.iconst(Ty::I1, 0);
            b.br(Flags::NONE, again, (header, &[]), (next, &[]));
        }
        b.begin(exit);
        b.ret(&[]);

        let func = must_ok_msg(b.finish_checked(), "sequential loops without live inputs verify");
        let view = func.view();
        let scratch = Erased::new(TestHeap);
        let alloc = scratch.handle();
        let defs = block_of(&view, alloc)?;
        let plan = plan_osr_entries(&view, &[0, 1, 2, 3], &[0, 1, 2, 3], &defs, 1, alloc)?;
        let empty = |header| OsrHeaderDesc { header, live_start: 0, live_len: 0 };
        assert_eq!(plan.headers(), &[empty(first), empty(second)]);
        assert!(plan.live_keys(empty(second))?.is_empty());
        assert_eq!(plan.live_keys(empty(exit)), Err(LoopEntryError::Header { header: exit.0 }));
        Ok(())
    }

    #[test]
    fn sibling_definition_does_not_dominate_inner_header() -> Result<(), LoopEntryError> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, outer, left, use_left, inner, exit] = [(); 6].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let n = b.param(Ty::I64);
        b.jump((outer, &[]));
        b.begin(outer);
        let zero = b.iconst(Ty::I64, 0);
        let choose = b.icmp(IntCond::Eq, n, zero);
        b.br(Flags::NONE, choose, (left, &[]), (inner, &[]));
        b.begin(left);
        let sibling = b.iconst(Ty::I64, 1);
        b.jump((use_left, &[]));
        b.begin(use_left);
        let more = b.icmp(IntCond::Ult, n, sibling);
        b.br(Flags::NONE, more, (outer, &[]), (exit, &[]));
        b.begin(inner);
        let two = b.iconst(Ty::I64, 2);
        let repeat = b.icmp(IntCond::Ult, n, two);
        b.br(Flags::NONE, repeat, (inner, &[]), (outer, &[]));
        b.begin(exit);
        b.ret(&[n]);

        // The inner loop can reach use_left, but only through the definition
        // of sibling. Its earlier layout position does not make it live-in.
        let func = must_ok_msg(b.finish_checked(), "sibling branches verify");
        let view = func.view();
        let scratch = Erased::new(TestHeap);
        let alloc = scratch.handle();
        let defs = block_of(&view, alloc)?;
        let plan = plan_osr_entries(&view, &[0, 1, 2, 3, 4, 5], &[0, 1, 2, 3, 4, 5], &defs, 1, alloc)?;
        assert_eq!(plan.headers(), &[
            OsrHeaderDesc { header: outer, live_start: 0, live_len: 1 },
            OsrHeaderDesc { header: inner, live_start: 1, live_len: 1 },
        ]);
        assert_eq!(plan.all_live_keys(), &[LiveKey(n.0), LiveKey(n.0)]);
        // The inner header cannot borrow the outer header's in-bounds range.
        for live_start in [0, u32::MAX] {
            let invalid = OsrHeaderDesc { header: inner, live_start, live_len: 1 };
            assert_eq!(
                plan.entry_variant(view, invalid, TestHeap).err(),
                Some(LoopEntryError::Header { header: inner.0 }),
            );
        }
        for &desc in plan.headers() {
            let _variant = plan.entry_variant(view, desc, TestHeap)?;
        }
        Ok(())
    }

    #[test]
    fn loop_body_definitions_need_no_walk_to_the_header() -> Result<(), LoopEntryError> {
        const N: usize = 64;
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let [entry, header] = [(); 2].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        b.jump((header, &[]));
        b.begin(header);
        let values = [(); N].map(|_| {
            let body = b.create_block(BlockKind::Normal);
            b.jump((body, &[]));
            b.begin(body);
            b.iconst(Ty::I64, u128::from(body.0))
        });
        let [tail, exit] = [(); 2].map(|_| b.create_block(BlockKind::Normal));
        b.jump((tail, &[]));
        b.begin(tail);
        for value in values {
            let _sum = b.binary(Op::Add, Flags::NONE, value, value);
        }
        let again = b.iconst(Ty::I1, 0);
        b.br(Flags::NONE, again, (header, &[]), (exit, &[]));
        b.begin(exit);
        b.ret(&[]);

        let func = must_ok_msg(b.finish_checked(), "loop body chain verifies");
        let view = func.view();
        let scratch = Erased::new(TestHeap);
        let alloc = scratch.handle();
        let defs = block_of(&view, alloc)?;
        let order: [usize; N + 4] = core::array::from_fn(|i| i);
        let positions = order.map(|i| must_ok_msg(number(i), "chain position fits u32"));
        let plan = plan_osr_entries(&view, &order, &positions, &defs, 1, alloc)?;
        assert_eq!(plan.headers(), &[OsrHeaderDesc { header, live_start: 0, live_len: 0 }]);
        assert!(plan.all_live_keys().is_empty());
        assert_eq!(plan.work().walk_steps, 0);
        Ok(())
    }

    #[test]
    fn external_values_saturate_before_rewalking_the_chain() -> Result<(), LoopEntryError> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let [entry, first, middle, tail, second, exit] = [(); 6].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let mut next = 0u128;
        let values = [(); 200].map(|_| {
            next += 1;
            b.iconst(Ty::I64, next)
        });
        b.jump((first, &[]));
        b.begin(first);
        b.jump((middle, &[]));
        b.begin(middle);
        b.jump((tail, &[]));
        b.begin(tail);
        for value in values {
            let _sum = b.binary(Op::Add, Flags::NONE, value, value);
        }
        let again = b.iconst(Ty::I1, 0);
        b.br(Flags::NONE, again, (first, &[]), (second, &[]));
        b.begin(second);
        let repeat = b.iconst(Ty::I1, 0);
        b.br(Flags::NONE, repeat, (second, &[]), (exit, &[]));
        b.begin(exit);
        b.ret(&[]);

        let func = must_ok_msg(b.finish_checked(), "sequential loops with external values verify");
        let view = func.view();
        let scratch = Erased::new(TestHeap);
        let alloc = scratch.handle();
        let defs = block_of(&view, alloc)?;
        let order = [0, 1, 2, 3, 4, 5];
        let plan = plan_osr_entries(&view, &order, &[0, 1, 2, 3, 4, 5], &defs, 1, alloc)?;
        assert_eq!(plan.headers(), &[OsrHeaderDesc { header: second, live_start: 0, live_len: 0 }]);
        // One seed per value. Only two walks pop three blocks and probe
        // four predecessors (including the entry edge and back edge).
        assert_eq!(plan.work().walk_steps, 200 + 2 * (3 + 4));
        Ok(())
    }

    #[test]
    fn slot_saturation_stops_at_the_predecessor() -> Result<(), LoopEntryError> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let [local_a, local_b, shared] = [(); 3].map(|_| b.slot(8, 3, SlotKind::Temp));
        let [entry, first, second, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        b.jump((first, &[]));
        b.begin(first);
        for slot in [local_a, local_b, shared] {
            let _addr = b.slot_addr(slot);
        }
        let again = b.iconst(Ty::I1, 0);
        b.br(Flags::NONE, again, (first, &[]), (second, &[]));
        b.begin(second);
        let _addr = b.slot_addr(shared);
        let _alias = b.slot_addr(shared);
        let repeat = b.iconst(Ty::I1, 0);
        b.br(Flags::NONE, repeat, (second, &[]), (exit, &[]));
        b.begin(exit);
        b.ret(&[]);

        let func = must_ok_msg(b.finish_checked(), "sequential slot loops verify");
        let view = func.view();
        let scratch = Erased::new(TestHeap);
        let alloc = scratch.handle();
        let defs = block_of(&view, alloc)?;
        let plan = plan_osr_entries(&view, &[0, 1, 2, 3], &[0, 1, 2, 3], &defs, 1, alloc)?;
        let desc = OsrHeaderDesc { header: second, live_start: 0, live_len: 1 };
        assert_eq!(plan.headers(), &[desc]);
        assert_eq!(plan.live_keys(desc)?, &[LiveKey(number(view.len())? + shared.0)]);
        let _variant = plan.entry_variant(view, desc, TestHeap)?;
        Ok(())
    }

    #[test]
    fn header_definitions_die_before_the_live_limit_applies() -> Result<(), LoopEntryError> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let zero = b.iconst(Ty::I64, 0);
        b.jump((header, &[zero]));
        b.begin(header);
        let i = b.param(Ty::I64);
        let one = b.iconst(Ty::I64, 1);
        let two = b.iconst(Ty::I64, 2);
        let limit = b.iconst(Ty::I64, 32);
        b.jump((body, &[]));
        b.begin(body);
        let step = b.binary(Op::Add, Flags::NONE, one, two);
        let next = b.binary(Op::Add, Flags::NONE, i, step);
        let more = b.icmp(IntCond::Ult, next, limit);
        b.br(Flags::NONE, more, (header, &[next]), (exit, &[]));
        b.begin(exit);
        b.ret(&[next]);

        let func = must_ok_msg(b.finish_checked(), "cross-block temporaries verify");
        let view = func.view();
        let scratch = Erased::new(TestHeap);
        let alloc = scratch.handle();
        let defs = block_of(&view, alloc)?;
        let plan = plan_osr_entries(&view, &[0, 1, 2, 3], &[0, 1, 2, 3], &defs, 1, alloc)?;
        let desc = OsrHeaderDesc { header, live_start: 0, live_len: 1 };
        assert_eq!(plan.headers(), &[desc]);
        assert_eq!(plan.live_keys(desc)?, &[LiveKey(i.0)]);
        let _variant = plan.entry_variant(view, desc, TestHeap)?;
        Ok(())
    }
}
