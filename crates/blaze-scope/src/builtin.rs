//! The language's builtin types (rustc's `PrimTy`): the last lexical layer of the type
//! namespace, in scope everywhere (`#[no_implicit_prelude]` too), shadowed by any nearer
//! binding of the name (`core`'s `pub mod u8` included). `core/src/primitive.rs` imports them
//! by name (`pub use bool;`).

#![blaze::sans_io]

use blaze_id::{ContentId, ItemKey};
use blaze_surface::{Def, DefKind};

/// Their names, in the order of their text.
pub const BUILTIN_TYPES: [&str; 19] = [
    "bool", "char", "f128", "f16", "f32", "f64", "i128", "i16", "i32", "i64", "i8", "isize", "str",
    "u128", "u16", "u32", "u64", "u8", "usize",
];

/// The first eight bytes of a builtin type's key, where an item's key holds its crate's
/// prefix (a hash, never these bytes but by a 2^-64 chance).
pub const PREFIX: [u8; 8] = *b"builtin\0";

/// The definition `name` is as a builtin type: a key of its own, the same in every crate and
/// on every machine, so a record that names `u8` names one thing.
pub fn builtin_type(name: &str) -> Option<Def> {
    let at = BUILTIN_TYPES.binary_search(&name).ok()?;
    let mut bytes = [0u8; 32];
    bytes[..8].copy_from_slice(&PREFIX);
    bytes[8] = u8::try_from(at).ok()? + 1;
    Some(Def { key: ItemKey(ContentId(bytes)), kind: DefKind::Other })
}

/// Byte 8 of an integer of any width's key, `| 1` when signed: above every named type's index
/// (`1..=19`), so the two kinds of key never meet. Byte 9 is the width; the rest are zero.
const ARBITRARY_INT: u8 = 0x80;

/// Byte 8 of a quantized small-float key (`bf16`, `f8e4m3`, `f8e5m2`): disjoint from both the
/// standard builtins (`1..=19`) and `ARBITRARY_INT` (`0x80 | 0x81`). Byte 9 is the format index.
const SMALL_FLOAT: u8 = 0x82;

/// Opt-in quantized small floats (`f16` is already a standard builtin in [`BUILTIN_TYPES`]).
pub const SMALL_FLOAT_TYPES: [&str; 3] = ["bf16", "f8e4m3", "f8e5m2"];

/// The definition `name` is as a builtin type in a crate whose root says
/// `#![blaze::arbitrary_ints]` or not (`arbitrary_ints`): a named builtin, or with the
/// attribute an integer of any width (`u1`..`u127` and `i1`..`i127` except the standard widths,
/// docs/plan/design/arbitrary-ints.md) or a quantized small float (`bf16`, `f8e4m3`, `f8e5m2`).
/// A crate without the opt-in is unchanged and may define its own `u24` or `bf16`.
pub fn builtin_type_in(name: &str, arbitrary_ints: bool) -> Option<Def> {
    if let Some(def) = builtin_type(name) {
        return Some(def);
    }
    if !arbitrary_ints {
        return None;
    }
    if let Some((signed, bits)) = arbitrary_int(name) {
        return arbitrary_int_type(signed, bits);
    }
    let sf_idx = SMALL_FLOAT_TYPES.binary_search(&name).ok()?;
    let mut bytes = [0u8; 32];
    bytes[..8].copy_from_slice(&PREFIX);
    bytes[8] = SMALL_FLOAT;
    bytes[9] = u8::try_from(sf_idx).ok()? + 1;
    Some(Def { key: ItemKey(ContentId(bytes)), kind: DefKind::Other })
}

/// Whether `bits` is the width of an integer of any width: `1..=127`, not a named width.
fn arbitrary_width(bits: u8) -> bool {
    (1..=127).contains(&bits) && !matches!(bits, 8 | 16 | 32 | 64)
}

/// The same builtin as [`builtin_type_in`] for an already resolved arbitrary-width integer.
/// Standard widths have named keys and are not encoded here.
pub fn arbitrary_int_type(signed: bool, bits: u8) -> Option<Def> {
    if !arbitrary_width(bits) {
        return None;
    }
    let mut bytes = [0u8; 32];
    bytes[..8].copy_from_slice(&PREFIX);
    bytes[8] = ARBITRARY_INT | u8::from(signed);
    bytes[9] = bits;
    Some(Def { key: ItemKey(ContentId(bytes)), kind: DefKind::Other })
}

/// `u<N>` or `i<N>` as (signed, N): N in decimal with no leading zero.
fn arbitrary_int(name: &str) -> Option<(bool, u8)> {
    let (signed, digits) = match name.as_bytes().split_first()? {
        (b'u', digits) => (false, digits),
        (b'i', digits) => (true, digits),
        _ => return None,
    };
    if digits.is_empty() || digits.len() > 3 || digits[0] == b'0' || !digits.iter().all(u8::is_ascii_digit) {
        return None;
    }
    let mut bits = 0u16;
    for &d in digits {
        bits = bits * 10 + u16::from(d - b'0');
    }
    let bits = u8::try_from(bits).ok()?;
    Some((signed, bits))
}

/// A builtin type, as the front end takes it from its key.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Builtin {
    /// One of [`BUILTIN_TYPES`].
    Named(&'static str),
    /// `u<bits>` or `i<bits>` under `#![blaze::arbitrary_ints]`.
    Int { signed: bool, bits: u8 },
    /// Quantized small float (`bf16`, `f8e4m3`, `f8e5m2`) under `#![blaze::arbitrary_ints]`.
    SmallFloat(&'static str),
}

/// The builtin type `key` is the key of ([`builtin_type_in`]'s), or `None`.
pub fn builtin_of(key: ItemKey) -> Option<Builtin> {
    let b = &key.0.0;
    if b[..8] != PREFIX || b[10..].iter().any(|&x| x != 0) {
        return None;
    }
    match b[8] {
        0 => None,
        at if at & !1 == ARBITRARY_INT => arbitrary_width(b[9]).then_some(Builtin::Int { signed: at & 1 == 1, bits: b[9] }),
        SMALL_FLOAT if b[9] >= 1 => {
            SMALL_FLOAT_TYPES.get(usize::from(b[9] - 1)).map(|&name| Builtin::SmallFloat(name))
        }
        at if b[9] == 0 => BUILTIN_TYPES.get(usize::from(at - 1)).map(|&name| Builtin::Named(name)),
        _ => None,
    }
}

/// Whether `key` is a builtin type's.
pub fn is_builtin_type(key: ItemKey) -> bool {
    key.0.0[..8] == PREFIX
}

#[cfg(test)]
mod tests {
    use std::format;
    use std::vec::Vec;

    use blaze_id::ItemKey;

    use super::{BUILTIN_TYPES, Builtin, arbitrary_int_type, builtin_of, builtin_type, builtin_type_in};
    use crate::tests::{V, World, solve};
    use crate::{DefKind, Edition, Namespace};

    /// Rule (arbitrary-ints.md, "The opt-in"): `u1`..`u128` and `i1`..`i128` are integer types
    /// in a crate that says `#![blaze::arbitrary_ints]`, the standard widths keeping their own
    /// names, so every width has one spelling; `u8`, `i128` stay the named builtins, and `u0`,
    /// `i200`, `u08`, `u24x` are no type. Each key turns back into its type.
    #[test]
    fn arbitrary_widths_are_builtin_types_by_one_spelling() {
        for (name, signed, bits) in [("i80", true, 80), ("u24", false, 24), ("u1", false, 1), ("i127", true, 127)] {
            let key = builtin_type_in(name, true).map(|d| d.key);
            assert_eq!(key, arbitrary_int_type(signed, bits).map(|d| d.key));
            assert_eq!(key.and_then(builtin_of), Some(Builtin::Int { signed, bits }), "{name}");
            assert_eq!(builtin_type_in(name, false), None, "{name}");
        }
        for name in ["u8", "i128", "u128", "bool"] {
            assert_eq!(builtin_type_in(name, true), builtin_type(name), "{name}");
            let named = builtin_type(name).map(|d| d.key).and_then(builtin_of);
            assert_eq!(named, Some(Builtin::Named(name)), "{name}");
        }
        for bits in [0, 8, 16, 32, 64, 128, 255] {
            assert_eq!(arbitrary_int_type(true, bits), None);
            assert_eq!(arbitrary_int_type(false, bits), None);
        }
        for name in ["u0", "i200", "u08", "u24x", "u", "i", "x24", "u-1", "u256"] {
            assert_eq!(builtin_type_in(name, true), None, "{name}");
        }
        let mut keys: Vec<ItemKey> = BUILTIN_TYPES.iter().filter_map(|n| builtin_type(n)).map(|d| d.key).collect();
        for bits in 1..=127u16 {
            for sign in ["u", "i"] {
                let name = format!("{sign}{bits}");
                if builtin_type(&name).is_none() {
                    keys.extend(builtin_type_in(&name, true).map(|d| d.key));
                }
            }
        }
        let n = keys.len();
        keys.sort_unstable();
        keys.dedup();
        assert_eq!((n, keys.len()), (19 + 2 * 123, 19 + 2 * 123), "every builtin type has its own key");
    }

    /// Rule (arbitrary-ints.md: "They are real primitive types, shadowed like `u8`"; "a crate
    /// that doesn't say it is unchanged, including one that defines its own `struct u3`"):
    /// with the attribute `i80` names the builtin and a local `u24` shadows the builtin as a
    /// local `u8` does; without it `i80` names nothing and a local `u24` is the local item.
    /// Expected: "test blaze-scope: exit 0; 1 passed, 0 failed". Fails without names-G2-G3's
    /// `Cells::builtin` (`builtin_type_in` with the root's flag): `i80` NotFound.
    #[test]
    fn arbitrary_widths_resolve_only_under_the_attribute() {
        for arbitrary_ints in [true, false] {
            let mut w = World::new();
            let root = w.root(1, Edition::E2021);
            w.cr(root).head.arbitrary_ints = arbitrary_ints;
            let local = w.item(root, "u24", Namespace::Types, DefKind::Other, V::Priv);
            w.use_as(root, "u24", "mine", V::Priv);
            let p = w.module(root, "p", V::Pub);
            w.use_(p, "i80", V::Pub);
            w.use_(p, "u24", V::Pub);
            let s = match solve(&w, None) {
                Ok(s) => s,
                Err(e) => panic!("the driver failed: {e}"),
            };
            assert_eq!(s.def(root, Namespace::Types, "mine"), Some(local), "attribute: {arbitrary_ints}");
            let i80 = s.def(p, Namespace::Types, "i80");
            let u24 = s.def(p, Namespace::Types, "u24");
            if arbitrary_ints {
                assert!(s.errors(p).is_empty(), "{:?}", s.errors(p));
                assert_eq!(i80.and_then(builtin_of), Some(Builtin::Int { signed: true, bits: 80 }));
                assert_eq!(u24.and_then(builtin_of), Some(Builtin::Int { signed: false, bits: 24 }));
            } else {
                assert_eq!((i80, u24), (None, None));
            }
        }
    }

    /// PL-6 Rule 4 check: `bf16`, `f8e4m3`, `f8e5m2` (and `u1`/`u4`/`i4`/`u12`/`u24`) resolve
    /// cleanly in `Namespace::Types` under opt-in, shadowable by local type items, and NEVER
    /// collide with value-namespace bindings named `u4`, `f16`, `bf16`, `f8e4m3`, `f8e5m2`.
    #[test]
    fn quantized_small_floats_and_subbyte_ints_respect_namespaces_and_shadowing() {
        for name in ["bf16", "f8e4m3", "f8e5m2"] {
            let def = builtin_type_in(name, true);
            assert!(def.is_some(), "{name} must resolve when opted in");
            assert_eq!(def.and_then(|d| builtin_of(d.key)), Some(Builtin::SmallFloat(name)));
            assert_eq!(builtin_type_in(name, false), None, "{name} must not leak without opt-in");
        }
        assert_eq!(builtin_type_in("f16", false).and_then(|d| builtin_of(d.key)), Some(Builtin::Named("f16")));

        for arbitrary_ints in [true, false] {
            let mut w = World::new();
            let root = w.root(2, Edition::E2021);
            w.cr(root).head.arbitrary_ints = arbitrary_ints;
            // Local value items named `u4`, `f16`, `bf16` must ALWAYS resolve to the local value!
            let val_u4 = w.item(root, "u4", Namespace::Values, DefKind::Other, V::Pub);
            let val_f16 = w.item(root, "f16", Namespace::Values, DefKind::Other, V::Pub);
            let val_bf16 = w.item(root, "bf16", Namespace::Values, DefKind::Other, V::Pub);
            // Local type item shadowing `bf16` in root must shadow the builtin in root.
            let local_bf16_ty = w.item(root, "bf16", Namespace::Types, DefKind::Other, V::Priv);
            w.use_as(root, "bf16", "my_bf16", V::Priv);

            let sub = w.module(root, "sub", V::Pub);
            w.use_(sub, "u4", V::Pub);
            w.use_(sub, "i4", V::Pub);
            w.use_(sub, "bf16", V::Pub);
            w.use_(sub, "f8e4m3", V::Pub);
            w.use_(sub, "f8e5m2", V::Pub);

            let s = match solve(&w, None) {
                Ok(s) => s,
                Err(e) => panic!("the driver failed: {e}"),
            };
            assert_eq!(s.def(root, Namespace::Values, "u4"), Some(val_u4));
            assert_eq!(s.def(root, Namespace::Values, "f16"), Some(val_f16));
            assert_eq!(s.def(root, Namespace::Values, "bf16"), Some(val_bf16));
            assert_eq!(s.def(root, Namespace::Types, "my_bf16"), Some(local_bf16_ty));

            let u4_ty = s.def(sub, Namespace::Types, "u4");
            let i4_ty = s.def(sub, Namespace::Types, "i4");
            let bf16_ty = s.def(sub, Namespace::Types, "bf16");
            let f8e4m3_ty = s.def(sub, Namespace::Types, "f8e4m3");
            let f8e5m2_ty = s.def(sub, Namespace::Types, "f8e5m2");
            if arbitrary_ints {
                assert!(s.errors(sub).is_empty(), "{:?}", s.errors(sub));
                assert_eq!(u4_ty.and_then(builtin_of), Some(Builtin::Int { signed: false, bits: 4 }));
                assert_eq!(i4_ty.and_then(builtin_of), Some(Builtin::Int { signed: true, bits: 4 }));
                assert_eq!(bf16_ty.and_then(builtin_of), Some(Builtin::SmallFloat("bf16")));
                assert_eq!(f8e4m3_ty.and_then(builtin_of), Some(Builtin::SmallFloat("f8e4m3")));
                assert_eq!(f8e5m2_ty.and_then(builtin_of), Some(Builtin::SmallFloat("f8e5m2")));
            } else {
                assert_eq!((u4_ty, i4_ty, bf16_ty, f8e4m3_ty, f8e5m2_ty), (None, None, None, None, None));
            }
        }
    }

    #[test]
    fn plain_rust_2024_user_struct_u5_is_untouched() {
        let mut w = World::new();
        let root = w.root(3, Edition::E2024);
        w.cr(root).head.arbitrary_ints = false;
        let user_u5 = w.item(root, "u5", Namespace::Types, DefKind::Other, V::Pub);
        w.use_as(root, "u5", "alias_u5", V::Priv);
        let sub = w.module(root, "sub", V::Pub);
        w.use_(sub, "u5", V::Priv);
        let s = match solve(&w, None) {
            Ok(s) => s,
            Err(e) => panic!("the driver failed: {e}"),
        };
        assert!(s.errors(root).is_empty(), "{:?}", s.errors(root));
        assert_eq!(s.def(root, Namespace::Types, "alias_u5"), Some(user_u5));
        assert_eq!(s.def(sub, Namespace::Types, "u5"), None, "u5 must not resolve as a builtin in plain Rust 2024");
    }
}
