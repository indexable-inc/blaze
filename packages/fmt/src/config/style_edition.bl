// Follows `src/tools/rustfmt/src/config/style_edition.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use super::{StyleEdition, Version};

impl StyleEdition {
    /// The style and legacy version defaults changed together in 2024.
    pub(super) fn defaults(self) -> (Self, Version) {
        match self {
            Self::Edition2015 | Self::Edition2018 | Self::Edition2021 => {
                (Self::Edition2015, Version::One)
            }
            Self::Edition2024 | Self::Edition2027 => (Self::Edition2024, Version::Two),
        }
    }
}
