//! The checked-body record's two properties over generated input (src/checked_record.rs, rule
//! 26), on `blaze_sim` with planted controls. Their home was blaze-ty's tests
//! (`export_import_round_trips`, `malformed_bytes_are_refused`) until its portable export was
//! deleted (98d92bad8a); the record a run keeps is this crate's.
//!
//! (a) `one_type_from_two_arenas_is_one_record`: a type built in two arenas, each after a
//!     different number of unrelated types and with its children made in another order (so
//!     every node has another id in each), exported into the record (`PortableTys::copy_from`,
//!     what the record's type table is made of) gives the same bytes; and the record decoded
//!     and encoded again is the same bytes. Control `LeakIds`: an export that copies the source
//!     arena's whole table in id order (the arena's ids leak into the record) is caught as
//!     `RecordBroken::ArenaIds`.
//! (b) `a_flipped_bit_is_refused_or_decodes`: any record with one bit flipped is refused by
//!     name or decodes, never panics; one that decodes encodes again and decodes to the same
//!     columns. Control `TrustsHeader`: a reader that slices the rows by the header's counts
//!     without checking them against the length panics, and is caught as
//!     `RecordBroken::Panicked`.
//!
//! Each record starts from the clean check of `fn c_projection(a: A) -> u32 { u32::pow(2, 3) }`
//! (the suite's `checked_record` body), its first expression's type the generated one.

use std::boxed::Box;
use std::format;
use std::string::String;
use std::vec::Vec;

use blaze_own::Alloc;
use blaze_sim::{Broken, Config, Tape, check, controls};

use super::prim_case;
use crate::checked_record::{COLS, CheckedRecordError, decode, encode};
use crate::columns::Checked;
use crate::error::CheckError;
use crate::ids::{Mutbl, UintTy};
use crate::portable::{PNode, PTy, PortableTys};

/// A type of the model.
#[derive(Clone, Debug)]
enum M {
    Bool,
    Char,
    U8,
    U32,
    Tuple(Vec<M>),
    Ref(bool, Box<M>),
    Ptr(Box<M>),
    Slice(Box<M>),
}

/// A type up to `depth` levels deep.
fn draw(tape: &Tape, depth: u32) -> M {
    let leaf = |tape: &Tape| match tape.index(4, "leaf") {
        0 => M::Bool,
        1 => M::Char,
        2 => M::U8,
        _ => M::U32,
    };
    if depth == 0 {
        return leaf(tape);
    }
    match tape.index(5, "node") {
        0 => leaf(tape),
        1 => {
            let n = tape.index(4, "tuple arity");
            M::Tuple((0..n).map(|_| draw(tape, depth - 1)).collect())
        }
        2 => M::Ref(tape.coin("mut"), Box::new(draw(tape, depth - 1))),
        3 => M::Ptr(Box::new(draw(tape, depth - 1))),
        _ => M::Slice(Box::new(draw(tape, depth - 1))),
    }
}

/// `m` interned in `tys`, a tuple's elements made right to left when `reversed`.
fn build(tys: &mut PortableTys<'_>, m: &M, reversed: bool) -> Result<PTy, CheckError> {
    let node = match m {
        M::Bool => PNode::Bool,
        M::Char => PNode::Char,
        M::U8 => PNode::Uint(UintTy::U8),
        M::U32 => PNode::Uint(UintTy::U32),
        M::Tuple(k) => {
            let mut kids = Vec::with_capacity(k.len());
            if reversed {
                for c in k.iter().rev() {
                    kids.push(build(tys, c, reversed)?);
                }
                kids.reverse();
            } else {
                for c in k {
                    kids.push(build(tys, c, reversed)?);
                }
            }
            PNode::Tuple(tys.intern_list(&kids)?)
        }
        M::Ref(m, k) => PNode::Ref(if *m { Mutbl::Mut } else { Mutbl::Not }, build(tys, k, reversed)?),
        M::Ptr(k) => PNode::Ptr(Mutbl::Not, build(tys, k, reversed)?),
        M::Slice(k) => PNode::Slice(build(tys, k, reversed)?),
    };
    tys.intern(node)
}

/// The invariants the record breaks.
#[derive(Debug)]
enum RecordBroken {
    /// One type exported from two arenas gave two records.
    ArenaIds { ty: String, lens: (usize, usize) },
    /// A decoded record encoded to other bytes.
    ReEncode { ty: String },
    /// Reading a record with one bit flipped panicked.
    Panicked { bit: usize },
    /// A flipped record that decoded was refused when encoded again.
    ReEncodeRefused { bit: usize, error: CheckedRecordError },
    /// A flipped record that decoded encoded to a record that decodes to other columns.
    Unstable { bit: usize },
}

impl core::fmt::Display for RecordBroken {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            RecordBroken::ArenaIds { ty, lens } => {
                write!(f, "`{ty}` from two arenas gave two records ({} and {} bytes)", lens.0, lens.1)
            }
            RecordBroken::ReEncode { ty } => write!(f, "the record of `{ty}` decoded re-encodes to other bytes"),
            RecordBroken::Panicked { bit } => write!(f, "reading the record with bit {bit} flipped panicked"),
            RecordBroken::ReEncodeRefused { bit, error } => {
                write!(f, "bit {bit} flipped decoded, but its columns encode as {error}")
            }
            RecordBroken::Unstable { bit } => {
                write!(f, "bit {bit} flipped decoded, and its re-encoding decodes to other columns")
            }
        }
    }
}

blaze_sim::plants! {
    /// The export bugs (a) must catch.
    enum ExportPlant breaks RecordBroken {
        /// The export as the record makes it: the type's own nodes, children first.
        None,
        /// The source arena's whole table is copied in id order before the type.
        LeakIds => RecordBroken::ArenaIds { .. },
    }
}

blaze_sim::plants! {
    /// The reader bugs (b) must catch.
    enum ReadPlant breaks RecordBroken {
        /// `decode` as it is.
        None,
        /// A reader that trusts the header's row counts, run before `decode`.
        TrustsHeader => RecordBroken::Panicked { .. },
    }
}

fn harness(doing: &str, e: impl core::fmt::Debug) -> Broken<RecordBroken> {
    Broken::Harness(format!("{doing}: {e:?}"))
}

/// The clean check every record here starts from.
fn template() -> Result<Checked<'static>, Broken<RecordBroken>> {
    let (_fx, _b, c) = prim_case(|b| {
        let f = b.path(&["u32", "pow"]);
        let x = b.int(None);
        let y = b.int(None);
        b.call(f, &[x, y])
    });
    if !c.diags.is_empty() || c.expr_ty.is_empty() {
        return Err(Broken::Harness(format!("the template body is not clean, or has no expression: {:?}", c.diags)));
    }
    Ok(c)
}

/// The record of the template with `root` of `src` exported into it as its first expression's
/// type.
fn record_with(
    c: &Checked<'_>,
    src: &PortableTys<'_>,
    root: PTy,
    plant: ExportPlant,
) -> Result<blaze_own::Vec<u8, Alloc<'static>>, Broken<RecordBroken>> {
    let alloc = blaze_own::testing::heap().alloc();
    let bytes = encode(c, alloc).map_err(|e| harness("the template's record", e))?;
    let mut d = decode(&bytes, alloc).map_err(|e| harness("the template's record decoded", e))?;
    if plant == ExportPlant::LeakIds {
        for i in 0..src.view().len() {
            let i = u32::try_from(i).map_err(|e| harness("a source id", e))?;
            d.types.copy_from(src.view(), PTy(i), None).map_err(|e| harness("copying the source table", e))?;
        }
    }
    let t = d.types.copy_from(src.view(), root, None).map_err(|e| harness("exporting the type", e))?;
    d.expr_ty[0] = t;
    encode(&d, alloc).map_err(|e| harness("the record with the type", e))
}

/// (a)'s case: one type, two arenas, two exports; then the re-encode.
fn arenas_case(tape: &Tape, plant: ExportPlant) -> Result<(), Broken<RecordBroken>> {
    let alloc = blaze_own::testing::heap().alloc();
    let c = template()?;
    let m = draw(tape, 3);
    let mut records = Vec::with_capacity(2);
    for side in 0..2 {
        let mut src = PortableTys::new_in(alloc);
        for _ in 0..tape.index(4, "unrelated types first") {
            let junk = draw(tape, 2);
            build(&mut src, &junk, false).map_err(|e| harness("an unrelated type", e))?;
        }
        let reversed = side == 1 && tape.coin("children right to left");
        let root = build(&mut src, &m, reversed).map_err(|e| harness("the type", e))?;
        records.push(record_with(&c, &src, root, plant)?);
    }
    let ty = format!("{m:?}");
    if records[0][..] != records[1][..] {
        return Err(Broken::Oracle(RecordBroken::ArenaIds { ty, lens: (records[0].len(), records[1].len()) }));
    }
    let d = decode(&records[0], alloc).map_err(|e| harness("the record decoded", e))?;
    let again = encode(&d, alloc).map_err(|e| harness("the decoded record encoded", e))?;
    if again[..] != records[0][..] {
        return Err(Broken::Oracle(RecordBroken::ReEncode { ty }));
    }
    Ok(())
}

/// One type exported from two arenas with other ids is one record, and a decoded record
/// re-encodes to its bytes.
///
/// Prints `blaze-sim: <this file>:<line>: 300 cases, <n> choices`.
#[test]
fn one_type_from_two_arenas_is_one_record() {
    check(Config::cases(300), |tape| arenas_case(tape, ExportPlant::None));
}

/// (a)'s control: the clean run passes, and `ExportPlant::LeakIds` is caught as
/// `RecordBroken::ArenaIds`.
#[test]
fn control_an_export_that_leaks_arena_ids_is_caught() {
    controls(Config::cases(300), |tape, plant: ExportPlant| arenas_case(tape, plant));
}

/// The planted reader: the header's row counts, believed, give the record's last byte.
fn trusting_read(bytes: &[u8]) {
    let magic = 8;
    let mut end = magic + 4 + 4 * COLS.len();
    for (i, col) in COLS.iter().enumerate() {
        let at = magic + 4 + 4 * i;
        let n = u32::from_le_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]]);
        end += blaze_own::blaze_int::idx(n) * col.width();
    }
    core::hint::black_box(bytes[end - 1]);
}

/// (b)'s case: a record of a generated type with one bit flipped.
fn flip_case(tape: &Tape, plant: ReadPlant) -> Result<(), Broken<RecordBroken>> {
    let alloc = blaze_own::testing::heap().alloc();
    let c = template()?;
    let mut src = PortableTys::new_in(alloc);
    let root = build(&mut src, &draw(tape, 3), false).map_err(|e| harness("the type", e))?;
    let mut flipped = record_with(&c, &src, root, ExportPlant::None)?[..].to_vec();
    let bit = tape.index(flipped.len() * 8, "bit");
    flipped[bit / 8] ^= 1 << (bit % 8);
    let read = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| -> Result<(), RecordBroken> {
        if plant == ReadPlant::TrustsHeader {
            trusting_read(&flipped);
        }
        // Refused by name (any `CheckedRecordError`) is a pass.
        let Ok(d) = decode(&flipped, alloc) else { return Ok(()) };
        let again = encode(&d, alloc).map_err(|error| RecordBroken::ReEncodeRefused { bit, error })?;
        match decode(&again, alloc) {
            Ok(back) if back.same_result(&d) => Ok(()),
            Ok(_) | Err(_) => Err(RecordBroken::Unstable { bit }),
        }
    }));
    match read {
        Ok(Ok(())) => Ok(()),
        Ok(Err(broken)) => Err(Broken::Oracle(broken)),
        Err(_) => Err(Broken::Oracle(RecordBroken::Panicked { bit })),
    }
}

/// A record with any one bit flipped is refused by name or decodes, never panics.
///
/// Prints `blaze-sim: <this file>:<line>: 500 cases, <n> choices`.
#[test]
fn a_flipped_bit_is_refused_or_decodes() {
    check(Config::cases(500), |tape| flip_case(tape, ReadPlant::None));
}

/// (b)'s control: the clean run passes, and `ReadPlant::TrustsHeader` (a reader slicing by
/// unchecked counts) is caught as `RecordBroken::Panicked`.
#[test]
fn control_a_reader_that_trusts_the_header_is_caught() {
    controls(Config::cases(500), |tape, plant: ReadPlant| flip_case(tape, plant));
}
