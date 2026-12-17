//! Shared placement types ([`Words`], [`At`], [`PlaceError`]) for placing a `bzcode10` code record
//! (`blaze_tier::record::place` / `place_resolved`) or datum ([`crate::datum::fill`]) into a
//! running process.

use core::fmt;

use crate::image::ImageError;
use crate::record::{Symbol, Target};

/// What the run's table answers for a record's targets. The control thread implements it over
/// its slot table; asking it a symbol first seen numbers a new slot whose word names its stub.
pub trait Words {
    /// The address of the 8-byte word a GOT/import site of `target` loads. `call` is true for a
    /// call/tail-jump (a function's slot word) and false for a value/address load (for a
    /// function, the word holding its entry thunk's address).
    fn word(&mut self, target: Target, call: bool) -> Result<u64, ImageError>;
    /// The value a relro word or direct address relocation naming `target` holds, before its
    /// addend: a function's entry thunk, a static's or vtable's address, a thread-local's index
    /// in the run's thread-local table, a C name's address.
    fn value(&mut self, target: Target) -> Result<u64, ImageError>;
}

/// Where the record goes: its code's first byte and its relro part's, in the run view (the
/// addresses the program runs and loads at).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct At {
    pub code: u64,
    pub relro: u64,
}

/// Why a record was not placed, naming the function.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PlaceError {
    /// The buffer for `what` is not the record's size.
    Size { symbol: Symbol, what: &'static str, want: usize, got: usize },
    /// `what` is not on the alignment its instructions or words need.
    Misaligned { symbol: Symbol, what: &'static str, at: u64, align: u64 },
    /// A parent's answers must give one little-endian u32 per sealed position row.
    PositionBytes { symbol: Symbol, rows: usize, bytes: usize },
    /// A site is not the instructions it says, cannot reach its word, or names nothing bound
    /// (record-offset positions).
    Site(ImageError),
}

impl fmt::Display for PlaceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            PlaceError::Size { symbol, what, want, got } => {
                write!(f, "function {symbol}: the {what} buffer is {got} bytes, the record's is {want}")
            }
            PlaceError::Misaligned { symbol, what, at, align } => {
                write!(f, "function {symbol}: {what} at {at:#x} is not {align}-aligned (run.md, \"Slot table\")")
            }
            PlaceError::PositionBytes { symbol, rows, bytes } => {
                write!(f, "function {symbol}: {rows} source position fields need one u32 each, received {bytes} bytes")
            }
            PlaceError::Site(error) => write!(f, "{error} (placing one record; offsets are the record's)"),
        }
    }
}

impl core::error::Error for PlaceError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        if let Self::Site(error) = self { Some(error) } else { None }
    }
}

impl From<ImageError> for PlaceError {
    fn from(error: ImageError) -> PlaceError {
        PlaceError::Site(error)
    }
}
