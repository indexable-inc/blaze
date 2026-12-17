//! Crate-less item keys carried by instance names. Their values are part of the name encoding.

use blaze_own::blaze_int::Cast;
use blaze_typeck::ItemKey;

macro_rules! fixed_keys {
    ($( $(#[$doc:meta])* $name:ident = $bits:expr; )*) => {
        $($(#[$doc])* pub const $name: ItemKey = ItemKey($bits);)*

        /// All fixed crate-less keys that can appear in an instance name.
        pub const FIXED_KEYS: &[ItemKey] = &[$($name),*];

        /// Whether an instance-name key has no defining crate.
        pub const fn is_synthetic_item_key(key: ItemKey) -> bool {
            matches!(key, $($name)|*) || witness_byval_param_index(key).is_some()
        }
    };
}

fixed_keys! {
    /// Opaque thin pointee used during polymorphization.
    OPAQUE_THIN_FOREIGN_KEY = 0xB1A2_E000_504F_4C59_0000_0000_0000_0001;
    /// Principal for an auto-trait-only object.
    AUTO_ONLY_PRINCIPAL = 0;
    /// Principal for a witness carrying layout and value operations without dispatch slots.
    WITNESS_LAYOUT_PRINCIPAL = u128::from_be_bytes(*b"blaze-build vwl1");
    /// C ABI leaf named by the operation and enum tag layout.
    VWT_ENUM_TAG_ITEM = u128::from_be_bytes(*b"blaze-build vwe1");
    REIFY_SHIM_ITEM = u128::from_be_bytes(*b"blaze-build rfy1");
    VTABLE_SHIM_ITEM = u128::from_be_bytes(*b"blaze-build vts1");
    TEST_REPORT_SHIM_ITEM = u128::from_be_bytes(*b"blaze-build trs1");
    MONO_OUTLINE_ITEM = u128::from_be_bytes(*b"blaze-build mol1");
    WITNESS_BODY_ITEM = u128::from_be_bytes(*b"blaze-build wtb2");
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
