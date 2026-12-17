//! Placement and relocation failure errors ([`ImageError`]) shared across `blaze-tier::record::place`,
//! `blaze-code::datum`, `blaze-export`, and `blaze-launch-rt`.

use core::fmt;

use crate::record::{PositionRow, Symbol, Target};

/// Why a record relocation or datum placement failed: naming the function and offset it is about.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ImageError {
    /// The page size is not a power of two of at least 4 KiB.
    Page { page: u64 },
    /// The image's base is not on a page.
    Base { base: u64 },
    /// One function is placed twice in one segment.
    TwoHomes { symbol: Symbol },
    /// The function's code at offset `at` is not the instruction its relocation expects (`want`).
    NotInstruction { symbol: Symbol, at: u64, want: &'static str },
    /// The function's relocation at offset `at` cannot reach its target with `what`.
    OutOfReach { symbol: Symbol, at: u64, what: &'static str },
    /// A word or relocation names a target nothing defined or bound.
    Unbound { target: Target },
    /// A relro word names an outside symbol with an addend: `dlsym` binds a name, not a name
    /// plus an offset.
    OutsideAddend { symbol: Symbol },
    /// A function is given a home by `define`: only code placement places a function.
    DefinedFunction { symbol: Symbol },
    /// The placer has no current source position for an item-relative field.
    UnresolvedPosition { symbol: Symbol, row: PositionRow },
    /// Source lines and columns both start at one.
    ZeroPosition { symbol: Symbol, row: PositionRow },
    /// A placed instruction could not encode its target. Keep both addresses.
    A64Reach { symbol: Symbol, cause: crate::a64::OutOfReach },
}

impl fmt::Display for ImageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            ImageError::Page { page } => write!(f, "the page size {page} is not a power of two of at least 4096 (run.md, \"The segment\")"),
            ImageError::Base { base } => write!(f, "the image's base {base:#x} is not on a page"),
            ImageError::TwoHomes { symbol } => write!(f, "function {symbol} is placed twice in one segment"),
            ImageError::NotInstruction { symbol, at, want } => write!(f, "function {symbol}: the code at offset {at:#x} is not the {want} its site says"),
            ImageError::OutOfReach { symbol, at, what } => write!(f, "function {symbol}: the site at offset {at:#x} cannot reach its target with {what}"),
            ImageError::A64Reach { symbol, cause } => write!(f, "function {symbol}: {cause}"),
            ImageError::Unbound { target } => write!(f, "a word names {:?} {}, which nothing placed or defined", target.space, target.symbol),
            ImageError::OutsideAddend { symbol } => write!(f, "a relro word names the outside symbol {symbol} with an addend; a name is bound by `dlsym` alone"),
            ImageError::DefinedFunction { symbol } => write!(f, "function {symbol} was given a home by `define`; only code placement places a function"),
            ImageError::UnresolvedPosition { symbol, row } => write!(
                f, "function {symbol}: no source position for item {:#x} at byte {} ({:?} in {:?} at byte {})",
                row.item, row.site, row.field, row.part, row.at,
            ),
            ImageError::ZeroPosition { symbol, row } => write!(
                f, "function {symbol}: zero {:?} for item {:#x} at byte {} ({:?} at byte {}), source positions start at one",
                row.field, row.item, row.site, row.part, row.at,
            ),
        }
    }
}

impl core::error::Error for ImageError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        if let ImageError::A64Reach { cause, .. } = self {
            Some(cause)
        } else {
            None
        }
    }
}
