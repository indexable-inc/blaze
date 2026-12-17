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

use blaze_own::Vec;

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
    /// The header is block 0 or no block of the function.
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
    usize::try_from(value).map_err(|_| LoopEntryError::TooLarge)
}

fn number(index: usize) -> Result<u32, LoopEntryError> {
    u32::try_from(index).map_err(|_| LoopEntryError::TooLarge)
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
    let params = u16::try_from(live.len()).map_err(|_| LoopEntryError::TooLarge)?;
    let values = view.len();
    let limit = index(NONE)?;
    if values.checked_add(view.slots.len()).map_or(true, |it| it >= limit) {
        return Err(LoopEntryError::TooLarge);
    }
    let mut def_block = block_of(&view, &alloc)?;
    let region = reach(&view, header.0, &alloc)?;
    if read(&region, 0)? {
        return Err(LoopEntryError::EntryReached { header: header.0 });
    }
    let rows = rows(&view, live, &alloc)?;
    let word = Ty::int(view.head.ptr_bits).ok_or(LoopEntryError::TooLarge)?;
    let header_params = view.params(header);
    // Per value: listed, and whether its definition is copied (then it is demoted, unless it
    // is a parameter of the header, which the head's `jump` passes).
    let mut listed = filled(values, false, &alloc);
    let mut demoted = filled(values, false, &alloc);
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
    let mut normal_result = filled(blocks, NONE, &alloc);
    for (b, _) in region.iter().enumerate().filter(|(_, reached)| **reached) {
        let at = view.terminator(Block(number(b)?));
        let op = view.op(at);
        if matches!(op, Op::Invoke | Op::InvokeIndirect | Op::AsmBr) {
            let mut operands = view.operands(at);
            operands.word(); // callee or asm row
            if op != Op::AsmBr {
                operands.sig();
            }
            let normal = operands.block();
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
    let mut kept = filled(view.slots.len(), false, &alloc);
    for row in rows.iter() {
        if let Row::Slot(s) = *row {
            write(&mut kept, index(s)?, true)?;
        }
    }
    let mut slot_row = filled(view.slots.len(), NONE, &alloc);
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
    let first = u32::try_from(func.sig_params.len()).map_err(|_| LoopEntryError::TooLarge)?;
    let word_param = ParamRec { facts: 0, ty: word.0, ext: Ext::None.to_byte(), kind: ParamKind::Value.to_byte() };
    for _ in 0..rows.len() {
        func.sig_params.push(word_param);
    }
    let rets_at = index(own.first)?.checked_add(usize::from(own.params)).ok_or(LoopEntryError::TooLarge)?;
    let end = rets_at.checked_add(usize::from(own.rets)).ok_or(LoopEntryError::TooLarge)?;
    let returns = view.sig_params.get(rets_at..end).ok_or(LoopEntryError::TooLarge)?;
    func.sig_params.extend_from_slice(returns);
    number(func.sig_params.len())?;
    func.head.sig = u32::try_from(func.sigs.len()).map_err(|_| LoopEntryError::TooLarge)?;
    func.sigs.push(SigRec { first, params, rets: own.rets, conv: own.conv, bits: 0, pad: [0; 2] });

    // Block 0 is the head; then the blocks reached from the header, in the function's order.
    let mut block_map = filled(blocks, NONE, &alloc);
    let mut tail = 1u32;
    for (b, _) in region.iter().enumerate().filter(|(_, reached)| **reached) {
        write(&mut block_map, b, tail)?;
        tail = tail.checked_add(1).ok_or(LoopEntryError::TooLarge)?;
    }
    let mut e = Emit {
        view,
        plant,
        func,
        map: filled(values, NONE, &alloc),
        block_map,
        slot_row,
        slot_ptr: filled(view.slots.len(), NONE, &alloc),
        demoted,
        demote_addr: filled(values, NONE, &alloc),
        def_block,
        current: NONE,
        fetched: filled(values, NONE, &alloc),
        fetched_in: filled(values, NONE, &alloc),
        fixups: Vec::new_in(alloc),
    };

    // ---- the head ----
    e.begin(BlockKind::Normal)?;
    let mut words = Vec::with_capacity_in(rows.len(), alloc);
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
    let mut args = Vec::with_capacity_in(header_params.len(), alloc);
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

fn filled<T: Clone, A: Allocator + Copy>(len: usize, item: T, alloc: &A) -> Vec<T, A> {
    Vec::from_elem_in(item, len, *alloc)
}

/// The keys read into rows: sorted, each once, each a value of a type with a word or a slot.
fn rows<A: Allocator + Copy>(view: &View<'_>, live: &[LiveKey], alloc: &A) -> Result<Vec<Row, A>, LoopEntryError> {
    let values = view.len();
    let mut rows = Vec::with_capacity_in(live.len(), *alloc);
    let mut last: Option<u32> = None;
    for &LiveKey(key) in live {
        if last.is_some_and(|it| it >= key) {
            return Err(LoopEntryError::Unsorted { key });
        }
        last = Some(key);
        let at = index(key)?;
        if at < values {
            let ty = Ty(read(view.tys, at)?);
            if word_form(ty, view.head.ptr_bits).is_none() {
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
fn block_of<A: Allocator + Copy>(view: &View<'_>, alloc: &A) -> Result<Vec<u32, A>, LoopEntryError> {
    let mut of = filled(view.len(), NONE, alloc);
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
fn reach<A: Allocator + Copy>(view: &View<'_>, from: u32, alloc: &A) -> Result<Vec<bool, A>, LoopEntryError> {
    let mut seen = filled(view.blocks(), false, alloc);
    let mut work = Vec::new_in(*alloc);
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

struct Emit<'v, A: Allocator + Copy> {
    view: View<'v>,
    plant: Plant,
    func: Func<A>,
    /// Per value of the function: its value here, [`NONE`] if nothing made it yet.
    map: Vec<u32, A>,
    /// Per block of the function: its block here, [`NONE`] if it is not copied.
    block_map: Vec<u32, A>,
    /// Per slot of the function: its row here, [`NONE`] for one the fast frame keeps.
    slot_row: Vec<u32, A>,
    /// Per slot of the function the fast frame keeps: the head's pointer to it.
    slot_ptr: Vec<u32, A>,
    demoted: Vec<bool, A>,
    /// Per demoted value: the head's address of its slot.
    demote_addr: Vec<u32, A>,
    /// Per demoted value: its defining block (a terminator's normal successor).
    def_block: Vec<u32, A>,
    /// The function's block being copied.
    current: u32,
    /// Per demoted value: its load in the block `fetched_in` names.
    fetched: Vec<u32, A>,
    fetched_in: Vec<u32, A>,
    /// The places that hold a value of the function, to be its value here once every block
    /// is copied: an index of `data` if the flag is set, else of `extra`.
    fixups: Vec<(u32, bool), A>,
}

impl<A: Allocator + Copy> Emit<'_, A> {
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
        let row = u32::try_from(self.func.slots.len()).map_err(|_| LoopEntryError::TooLarge)?;
        let align = u8::try_from(bytes.trailing_zeros()).map_err(|_| LoopEntryError::TooLarge)?;
        self.func.slots.push(SlotRec { size: bytes, align, kind: SlotKind::Temp as u8, pad: [0; 2] });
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

struct LoopRewrite<'e, 'v, A: Allocator + Copy> {
    emit: &'e mut Emit<'v, A>,
    inst: usize,
}

impl<A: Allocator + Copy> RewriteSink for LoopRewrite<'_, '_, A> {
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
