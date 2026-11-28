//! What is left of blaze-format's hex: the one form blaze-cas's plain store still calls
//! (`plain/driven.rs`, `plain/core.rs`). Hex is blaze-hex's (the one home); this module goes
//! when blaze-cas's plain store is ported to `blaze_hex::decode_array` (`tools/switches.txt`).

/// The `N` bytes `text` writes in hex of either case: `None` unless it is exactly `2 * N`
/// digits. Goes when blaze-cas's plain store is ported to [`blaze_hex::decode_array`].
pub fn decode<const N: usize>(text: impl AsRef<[u8]>) -> Option<[u8; N]> {
    blaze_hex::decode_array::<N>(text.as_ref()).ok()
}
