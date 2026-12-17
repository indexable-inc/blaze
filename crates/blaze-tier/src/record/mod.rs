//! What every tier emits: the ONE new code record (D100 point 11), in memory. Its on-disk form
//! (encode, read, seal, place) is the record-format piece's, written in this crate beside these
//! rows (record/form.rs); blaze-code's `bzcode01` and its paired sites are retired when the last
//! user has moved, and blaze-code keeps its leaf types (`Symbol`, `Space`, `Target`, `Word`,
//! `Pad`), its unwind rows (`unwind::{Frame, Row}`), segments and the image.
//!
//! New against `bzcode01`: sites at RELOCATION grain ([`Reloc`]: today's Load is two relocations
//! and Call three, so LLVM's code is read back whatever its scheduler did); the LOOP MAP
//! ([`LoopHeader`], [`Live`]: D98, homes fixed at each header); the POLLS ([`Poll`]: D100 point 3,
//! a Load-site pair through x16, no reserved register); the unwind rows of every tier (point
//! 10); the POSITION MAP with its inline frames ([`Position`], [`InlineFrame`]: point 10); the
//! READ LIST (blaze-code's [`Read`] rows: the simplifier's spliced bodies at Fast, exactly the
//! inlined set and the fact records of callees still called at Optimized, point 7).
//!
//! New in `bzcode03` (D106): the DECLARED INSTANCES ([`DeclaredRow`], declared.rs): for each
//! in-program target the data its record's key is made from without the body, so `blaze run`
//! follows a found record to what it calls. A producer fills them with [`declare`] before the
//! seal; the tiers' emitters leave them empty (their caller holds the names).
//!
//! New in `bzcode08` (the columns blaze-code's `bzcode07` has and this form lacked, so one form
//! serves the run path: D195): the TRAP ROWS (blaze-code `TrapRow`, with their held values and
//! subjects), each part's PLACEMENT ALIGNMENT (`code_align`, `relro_align`) and the
//! SOURCE-POSITION SLOTS (blaze-code `PositionRow`, filled at placement). The number skips
//! `04`..`07`, blaze-code's, so one number never names two layouts and a `bzcode07` record read
//! here is refused as an older form.
//!
//! Positions are item-relative (rule 71): code offsets from the record's first code byte, spans
//! as byte ranges in the item's text, values by LIR index. Sorted at the boundary (rule 25), as
//! each row's documentation says; the seal refuses an unsorted list by name.

use blaze_code::record::{InstanceKey, LEAST_CODE_ALIGN, LEAST_RELRO_ALIGN, Pad, PositionRow, Read, Space, Symbol, Target, TrapRow, Word};
use blaze_code::unwind::{Frame, Row};
use blaze_own::{Alloc, cap::{BTreeMap, Vec}};

use crate::Reg;

mod declared;
mod form;
mod place;
pub mod stencil;

fn text_bytes(text: &[u8], at: u32, len: u32) -> Option<&[u8]> {
    let (Ok(start), Ok(size)) = (usize::try_from(at), usize::try_from(len)) else {
        return None;
    };
    text.get(start..)?.get(..size)
}

// OWN_RELRO and OWN_CODE occupy the last two indices, even before deduplication.
pub(crate) fn checked_target_count(count: usize) -> Result<u32, FormError> {
    match u32::try_from(count) {
        Ok(n) if n <= blaze_code::record::OWN_RELRO => Ok(n),
        Ok(_) | Err(_) => Err(FormError::TooLarge { what: "targets" }),
    }
}

pub use declared::{Declare, Declared, DeclaredKind, DeclaredRow, Declares, declare};
pub use form::{
    AuthenticatedCode, FLAG_X86_64, FormError, MAGIC, RecordBytes, RecordSink, RecordView, Sealed,
    VerifiedRecordBytes, admit_record, encode, encoded, read, read_preverified, seal, seal_x86_64,
};
pub use place::{calls, page_offset, place, place_resolved, trap_at};
pub use stencil::{
    FunctionStencil, LOCAL_OWN_CODE, LOCAL_OWN_RELRO, RelocParam, RelocParams, RelocSlot,
    StencilDigest, extract_stencil, is_clean_zero_cow_reloc, is_clean_zero_cow_text,
    stencil_digest,
};

#[cfg(test)]
mod declared_tests;
#[cfg(test)]
mod form_tests;

/// Minimal [`Declares`] for standalone records (C atoms, synthetic stubs, start records, tests)
/// whose in-program targets carry no Rust `InstanceKey` metadata.
pub struct BasicDeclares;

impl Declares for BasicDeclares {
    fn declared(&self, t: Target) -> Option<Declare<'_>> {
        match t.space {
            Space::Func => Some(Declare { kind: DeclaredKind::Instance, item: 0, name: b"fn" }),
            Space::Static => Some(Declare { kind: DeclaredKind::Static, item: 0, name: &[] }),
            Space::Vtable => Some(Declare { kind: DeclaredKind::Vtable, item: 0, name: b"vt" }),
            Space::Tls => Some(Declare { kind: DeclaredKind::ThreadLocal, item: 0, name: &[] }),
            Space::Outside | Space::WeakOutside => None,
        }
    }
}

/// A relocation's kind: what instruction field or data word it completes.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum RelocKind {
    /// arm64 `adrp`: the target's 4 KiB page, pc-relative, 21 bits.
    Page21 = 0,
    /// arm64 low 12 bits of the target in an `add` (scale 0) or a load or store of `1 << scale`
    /// bytes.
    PageOff12 { scale: u8 } = 1,
    /// arm64 `b`/`bl`: 26-bit word displacement.
    Branch26 = 2,
    /// arm64 `adrp` of the target's import word (its GOT entry).
    GotPage21 = 3,
    /// arm64 `ldr` of the target's import word, low 12 bits scaled by 8.
    GotPageOff12 = 4,
    /// A 64-bit absolute address in relro.
    Abs64 = 5,
    /// x86-64 32-bit pc-relative (a `call`, `jmp` or `lea`).
    Pc32 = 6,
    /// x86-64 32-bit pc-relative to the target's import word.
    GotPc32 = 7,
}

/// One relocation: sorted by `at`, at most one a byte.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Reloc {
    /// The completed field's instruction (or relro word) offset.
    pub at: u32,
    /// In `code` or in `relro`.
    pub in_relro: bool,
    pub kind: RelocKind,
    /// An index into the record's targets, or blaze-code's `OWN_CODE` / `OWN_RELRO`.
    pub target: u32,
    pub addend: i64,
}

/// One loop header of the emitted code: sorted by `at`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct LoopHeader {
    /// The header's first code byte.
    pub at: u32,
    /// Its live values: `live[first..first + count]`, sorted by value. Nonempty
    /// slices have nondecreasing starts in header order.
    pub first: u32,
    pub count: u32,
}

impl LoopHeader {
    fn live_range(self, lives: usize) -> Option<core::ops::Range<usize>> {
        let (Ok(first), Ok(count)) = (usize::try_from(self.first), usize::try_from(self.count)) else {
            return None;
        };
        let end = first.checked_add(count)?;
        (end <= lives).then_some(first..end)
    }
}

/// Where a value lives for the whole loop: its fixed place at the header.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Place {
    /// Its 16-byte cell at `sp + sp_offset`.
    Cell { sp_offset: u32 },
    /// A register.
    Reg(Reg),
    /// A stack slot whose address is taken: it stays in the fast frame and reaches the
    /// loop-entry variant as a pointer (D100 point 2).
    Slot { sp_offset: u32 },
}

/// One value live into a loop header.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Live {
    /// The row's key: the value's LIR index; for [`Place::Slot`], the function's instruction
    /// count plus the slot's index (one key space, so a header lists each key once).
    pub value: u32,
    pub place: Place,
}

/// One poll on a loop's back edge: `adrp x16, poll@PAGE; ldr xzr, [x16, poll@PAGEOFF]`, whose two
/// relocations name the runtime's poll page. Sorted by `at`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Poll {
    /// The poll's first instruction.
    pub at: u32,
    /// Its loop: an index into [`Emitted::loops`].
    pub header: u32,
}

/// No parent inline frame: the function's own body.
pub const OUTERMOST: u32 = u32::MAX;

/// One inline frame the simplifier or LLVM made: a body spliced at a call site.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct InlineFrame {
    /// The frame it was spliced into: an index into the frames, or [`OUTERMOST`]. Parents come
    /// before children.
    pub parent: u32,
    pub instance: InstanceKey,
    /// The call site's span in the parent's item text.
    pub call_lo: u32,
    pub call_hi: u32,
}

/// One row of the position map: from `at` up to the next row's `at`, the code is of `frame`'s
/// body at that span. Sorted by `at`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Position {
    pub at: u32,
    /// An index into the inline frames, or [`OUTERMOST`].
    pub frame: u32,
    pub span_lo: u32,
    pub span_hi: u32,
}

/// One function as a tier emitted it: the new code record in memory.
/// Grow the public buffers with the allocator passed to [`Self::new_in`], which also frees them.
pub struct Emitted<'a> {
    alloc: Alloc<'a>,
    // The append API returns a target index. Keep its first failure until seal.
    append_too_large: Option<&'static str>,
    // Construction only. Public rows may change, so validate a hit against the row.
    name_index: BTreeMap<Symbol, usize>,
    pub code: Vec<u8>,
    pub relro: Vec<u8>,
    pub targets: Vec<Target>,
    pub relocs: Vec<Reloc>,
    pub words: Vec<Word>,
    pub pads: Vec<Pad>,
    /// Unwind rows (blaze-code unwind.rs), for every tier.
    pub unwind: Vec<Row>,
    pub loops: Vec<LoopHeader>,
    pub live: Vec<Live>,
    pub polls: Vec<Poll>,
    pub frames: Vec<InlineFrame>,
    pub positions: Vec<Position>,
    /// Sorted by `fact`, unique.
    pub reads: Vec<Read>,
    /// Each C name a target uses: its symbol and its text's range in `text`.
    pub names: Vec<(Symbol, u32, u32)>,
    /// Each in-program target's key data (declared.rs): its name's range in `text`. The seal
    /// sorts them by symbol and refuses any that disagree with the targets.
    pub declared: Vec<DeclaredRow>,
    pub text: Vec<u8>,
    /// Per `unreachable`'s `brk`, the construct it ends (blaze-code record.rs `TrapRow`: its
    /// item-relative site, where the switched value is held, the enum read): what the run's
    /// fault report names. In any order; the seal sorts them by offset.
    pub traps: Vec<TrapRow>,
    /// Each four-byte SOURCE-POSITION SLOT of the code's or relro part's own data (blaze-code
    /// record.rs `PositionRow`: `line!()`/`column!()` of an item-relative site, rule 71): zero
    /// in the record, filled by the placer with the run's answer (place.rs `place_resolved`),
    /// so no line or column is in a record's bytes or key. In any order; the seal sorts them by
    /// (part, offset).
    pub position_slots: Vec<PositionRow>,
    /// The frame's size in bytes below the frame record.
    pub frame: u32,
    /// The frame described by the unwind rows.
    pub unwind_frame: Option<Frame>,
    /// log2 of the alignment the code's first byte is placed at: the most the code's own data
    /// rows ask (each row's offset in `code` a multiple of its alignment), from
    /// [`LEAST_CODE_ALIGN`] to blaze-code's `MOST_PART_ALIGN`. The placer refuses an address
    /// that does not honour it (place.rs).
    pub code_align: u8,
    /// log2 of the alignment the relro part's first byte is placed at, as `code_align` for its
    /// rows; at least [`LEAST_RELRO_ALIGN`].
    pub relro_align: u8,
    /// Whether this record holds variable-length System V AMD64 (`x86_64`) machine code.
    /// When `true`, [`seal`] sets [`FLAG_X86_64`] automatically even for zero-reloc leaf records.
    pub is_x86_64: bool,
}

impl Drop for Emitted<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc {
            self.name_index.clear();
            self.code.clear_and_free();
            self.relro.clear_and_free();
            self.targets.clear_and_free();
            self.relocs.clear_and_free();
            self.words.clear_and_free();
            self.pads.clear_and_free();
            self.unwind.clear_and_free();
            self.loops.clear_and_free();
            self.live.clear_and_free();
            self.polls.clear_and_free();
            self.frames.clear_and_free();
            self.positions.clear_and_free();
            self.reads.clear_and_free();
            self.names.clear_and_free();
            self.declared.clear_and_free();
            self.text.clear_and_free();
            self.traps.clear_and_free();
            self.position_slots.clear_and_free();
        }
    }
}

impl<'a> Emitted<'a> {
    /// An empty record in `alloc`.
    pub fn new_in(alloc: Alloc<'a>) -> Emitted<'a> {
        Emitted {
            alloc,
            append_too_large: None,
            name_index: BTreeMap::new(),
            code: Vec::new(),
            relro: Vec::new(),
            targets: Vec::new(),
            relocs: Vec::new(),
            words: Vec::new(),
            pads: Vec::new(),
            unwind: Vec::new(),
            loops: Vec::new(),
            live: Vec::new(),
            polls: Vec::new(),
            frames: Vec::new(),
            positions: Vec::new(),
            reads: Vec::new(),
            names: Vec::new(),
            declared: Vec::new(),
            text: Vec::new(),
            traps: Vec::new(),
            position_slots: Vec::new(),
            frame: 0,
            unwind_frame: None,
            code_align: LEAST_CODE_ALIGN,
            relro_align: LEAST_RELRO_ALIGN,
            is_x86_64: false,
        }
    }

    /// Use this allocator when growing the record's buffers.
    pub fn allocator(&self) -> Alloc<'a> {
        self.alloc
    }

    fn finish_emission(&mut self) -> Result<(), FormError> {
        with alloc = self.alloc { self.name_index.clear(); }
        if let Some(what) = self.append_too_large {
            return Err(FormError::TooLarge { what });
        }
        checked_target_count(self.targets.len())?;
        Ok(())
    }

    /// Appends `target` and returns its index (equal targets are merged by [`seal`]).
    /// On overflow the index is unusable and [`seal`] returns [`FormError::TooLarge`].
    pub fn target(&mut self, target: Target) -> u32 {
        // A Vec<Target> cannot have usize::MAX elements.
        let idx = match checked_target_count(self.targets.len() + 1) {
            Ok(count) => count - 1,
            Err(_) => {
                self.append_too_large.get_or_insert("targets");
                return blaze_code::record::OWN_CODE;
            }
        };
        with alloc = self.alloc { self.targets.push(target); }
        idx
    }

    /// Appends a strong `Space::Outside` target for C symbol `name`, recording its text, and
    /// returns its target index.
    pub fn outside(&mut self, name: &str) -> u32 {
        self.outside_in_space(name, Space::Outside)
    }

    /// Appends a weak `Space::WeakOutside` target for C symbol `name`, recording its text, and
    /// returns its target index.
    pub fn weak_outside(&mut self, name: &str) -> u32 {
        self.outside_in_space(name, Space::WeakOutside)
    }

    fn outside_in_space(&mut self, name: &str, space: Space) -> u32 {
        let symbol = Symbol::of_name(name);
        // Seed from public rows and rebuild if a lookup exposes a moved or removed row.
        let existing = if self.names.len() < 8 {
            self.names.iter().position(|&(s, _, _)| s == symbol)
        } else {
            let moved = self.name_index.get(&symbol).is_some_and(|&i| self.names.get(i).map(|row| row.0) != Some(symbol));
            if self.name_index.is_empty() || moved {
                with alloc = self.alloc {
                    self.name_index.clear();
                    for (i, &(s, _, _)) in self.names.iter().enumerate() {
                        let _ = self.name_index.insert(s, i);
                    }
                }
            }
            self.name_index.get(&symbol).copied()
        };
        // Preserve a conflicting spelling for seal to reject, even on an index hit.
        let known = existing.and_then(|i| self.names.get(i))
            .and_then(|&(_, at, len)| text_bytes(&self.text, at, len)) == Some(name.as_bytes());
        if !known {
            let (at, len) = match declared::text_range(self.text.len(), name.len()) {
                Ok(range) => range,
                Err(_) => {
                    self.append_too_large.get_or_insert("names' text");
                    return self.target(Target { space, symbol });
                }
            };
            with alloc = self.alloc {
                if !self.name_index.is_empty() {
                    let _ = self.name_index.insert(symbol, self.names.len());
                }
                self.text.extend_from_slice(name.as_bytes());
                self.names.push((symbol, at, len));
            }
        }
        self.target(Target { space, symbol })
    }

    /// Header `header`'s live values; `None` when its range is past `live` (a malformed map,
    /// which the seal refuses by name).
    pub fn live_of(&self, header: LoopHeader) -> Option<&[Live]> {
        self.live.get(header.live_range(self.live.len())?)
    }
}
