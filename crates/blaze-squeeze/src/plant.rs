//! Planted bugs for the oracles' controls (rule 53), taken through blaze-own's plant seam
//! (`blaze_own::planted`, D165): the planted forms of [`Encoder::squeeze`](crate::Encoder::squeeze)
//! and [`Decoder::unsqueeze`](crate::Decoder::unsqueeze) take a `Planted<Plant>`; the shipped
//! ones pass `NoPlant`, so every check is `false` and folds away.

use blaze_own::planted::Plants;

/// A bug a control plants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Plant {
    /// Nothing planted: the code as it is.
    #[cfg_attr(not(test), expect(dead_code, reason = "the clean value is a control's, in tests"))]
    None,
    /// The decoder grows its output to a frame's size without checking it against the limit.
    LimitIgnored,
    /// The decoder takes a frame with bytes after it.
    TrailingKept,
    /// The encoder names a dictionary one bit off the one it compressed with.
    NamesOtherDictionary,
}

impl Plants for Plant {}
