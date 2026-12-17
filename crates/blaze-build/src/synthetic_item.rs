//! Crate-less item keys carried by instance names. Their values are part of the name encoding.
//!
//! Comptime nominal keys are content fingerprints, with no reserved bit prefix.
//! Only the registering [`crate::ComptimeTypes`] can identify them. Treating
//! arbitrary fingerprints as crate-less here would hide ordinary user items.

use blaze_own::blaze_int::Cast;
use blaze_typeck::ItemKey;

/// Opaque thin pointee used during polymorphization.
pub const OPAQUE_THIN_FOREIGN_KEY: ItemKey = ItemKey(0xB1A2_E000_504F_4C59_0000_0000_0000_0001);
/// Principal for an auto-trait-only object.
pub const AUTO_ONLY_PRINCIPAL: ItemKey = ItemKey(0);
/// Principal for a witness carrying layout and value operations without dispatch slots.
pub const WITNESS_LAYOUT_PRINCIPAL: ItemKey = ItemKey(u128::from_be_bytes(*b"blaze-build vwl1"));
/// C ABI leaf named by the operation and enum tag layout.
pub const VWT_ENUM_TAG_ITEM: ItemKey = ItemKey(u128::from_be_bytes(*b"blaze-build vwe1"));
pub const REIFY_SHIM_ITEM: ItemKey = ItemKey(u128::from_be_bytes(*b"blaze-build rfy1"));
pub const VTABLE_SHIM_ITEM: ItemKey = ItemKey(u128::from_be_bytes(*b"blaze-build vts1"));
pub const TEST_REPORT_SHIM_ITEM: ItemKey = ItemKey(u128::from_be_bytes(*b"blaze-build trs1"));
pub const MONO_OUTLINE_ITEM: ItemKey = ItemKey(u128::from_be_bytes(*b"blaze-build mol1"));
pub const WITNESS_BODY_ITEM: ItemKey = ItemKey(u128::from_be_bytes(*b"blaze-build wtb2"));

/// All fixed crate-less keys that can appear in an instance name.
pub const FIXED_KEYS: &[ItemKey] = &[
    OPAQUE_THIN_FOREIGN_KEY,
    AUTO_ONLY_PRINCIPAL,
    WITNESS_LAYOUT_PRINCIPAL,
    VWT_ENUM_TAG_ITEM,
    REIFY_SHIM_ITEM,
    VTABLE_SHIM_ITEM,
    TEST_REPORT_SHIM_ITEM,
    MONO_OUTLINE_ITEM,
    WITNESS_BODY_ITEM,
];

/// Whether an instance-name key has no defining crate.
pub const fn is_synthetic_item_key(key: ItemKey) -> bool {
    let mut keys = FIXED_KEYS;
    while let [first, rest @ ..] = keys {
        if key.0 == first.0 {
            return true;
        }
        keys = rest;
    }
    witness_byval_param_index(key).is_some()
}

const WITNESS_BYVAL_PREFIX: u128 = 0xB1A2_E000_5754_4256_0000_0000_0000_0000;

/// The foreign type marker for an erased by-value witness parameter.
#[inline]
pub const fn witness_byval_foreign_key(param_index: u32) -> ItemKey {
    ItemKey(WITNESS_BYVAL_PREFIX | Cast::<u32, u128>::widen(param_index))
}

/// Decodes the parameter index from a by-value witness marker.
#[inline]
pub const fn witness_byval_param_index(key: ItemKey) -> Option<u32> {
    if key.0 & !Cast::<u32, u128>::widen(u32::MAX) == WITNESS_BYVAL_PREFIX {
        let [a, b, c, d, ..] = key.0.to_le_bytes();
        Some(u32::from_le_bytes([a, b, c, d]))
    } else {
        None
    }
}
