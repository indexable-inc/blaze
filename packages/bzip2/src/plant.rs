//! The bugs a control can plant in the decoder (D165, rule 78: a strategy is a type parameter at
//! one seam). [`PlantedDecoder`](crate::PlantedDecoder) is generic over `P: Planted<Bzip2Plant>`;
//! the name shipped code uses, [`Decoder`](crate::Decoder), is it with `NoPlant`, whose every
//! `has` is `false`, so each check compiles away. The tests' controls pass a value.

#![blaze::sans_io]

use blaze_own::planted::Plants;

/// A bug a control plants.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Bzip2Plant {
    /// The code as it is.
    None,
    /// A block's CRC is never compared with its bytes'.
    BlockCrcUnchecked,
    /// The output is never held to [`crate::Limits::most_out`]: a bomb gets through.
    OutputUnbounded,
    /// The move-to-front list is not updated for an index of 1 (the byte is taken, the list kept).
    MtfOneKept,
}

impl Plants for Bzip2Plant {}
