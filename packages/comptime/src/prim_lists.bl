//! Canonical compile-time primitive type lists for item-level `comptime for` loops
//! (`comptime for T in PRIM_TYPES { impl Marker for T {} }`) — single canonical home shared across
//! `blaze-comptime`, `blaze-zir`, and `blaze-ladder` (Rule 30).
//!
//! Every list has an exact deterministic order and content-addressed BLAKE3 key (Rule 21: zero
//! machine state, zero file paths, 100% cacheable across crates).

#![blaze::sans_io]

use blaze_blake3::Hasher;

use crate::types::PrimType;

/// Domain separator for [`PrimListKind::content_key`].
pub const PRIM_LIST_DOMAIN: &str = "blaze.comptime.prim_list.v1";

/// Unsigned integer primitive types (6 types): `u8`, `u16`, `u32`, `u64`, `u128`, `usize`.
pub const UINT_TYPES: &[PrimType] = &[
    PrimType::U8,
    PrimType::U16,
    PrimType::U32,
    PrimType::U64,
    PrimType::U128,
    PrimType::Usize,
];

/// Signed integer primitive types (6 types): `i8`, `i16`, `i32`, `i64`, `i128`, `isize`.
pub const SINT_TYPES: &[PrimType] = &[
    PrimType::I8,
    PrimType::I16,
    PrimType::I32,
    PrimType::I64,
    PrimType::I128,
    PrimType::Isize,
];

/// All integer primitive types (12 types): unsigned `u8..usize` followed by signed `i8..isize`.
pub const INT_TYPES: &[PrimType] = &[
    PrimType::U8,
    PrimType::U16,
    PrimType::U32,
    PrimType::U64,
    PrimType::U128,
    PrimType::Usize,
    PrimType::I8,
    PrimType::I16,
    PrimType::I32,
    PrimType::I64,
    PrimType::I128,
    PrimType::Isize,
];

/// IEEE-754 floating-point primitive types (2 types): `f32`, `f64`.
pub const FLOAT_TYPES: &[PrimType] = &[PrimType::F32, PrimType::F64];

/// All numeric primitive types (14 types): `INT_TYPES` followed by `FLOAT_TYPES`.
pub const NUMERIC_TYPES: &[PrimType] = &[
    PrimType::U8,
    PrimType::U16,
    PrimType::U32,
    PrimType::U64,
    PrimType::U128,
    PrimType::Usize,
    PrimType::I8,
    PrimType::I16,
    PrimType::I32,
    PrimType::I64,
    PrimType::I128,
    PrimType::Isize,
    PrimType::F32,
    PrimType::F64,
];

/// All 17 core scalar/unit primitive types: `()`, `bool`, `char`, `u8..usize`, `i8..isize`, `f32`, `f64`.
pub const PRIM_TYPES: &[PrimType] = &[
    PrimType::Unit,
    PrimType::Bool,
    PrimType::Char,
    PrimType::U8,
    PrimType::U16,
    PrimType::U32,
    PrimType::U64,
    PrimType::U128,
    PrimType::Usize,
    PrimType::I8,
    PrimType::I16,
    PrimType::I32,
    PrimType::I64,
    PrimType::I128,
    PrimType::Isize,
    PrimType::F32,
    PrimType::F64,
];

/// Canonical Rust spellings of [`UINT_TYPES`].
pub const UINT_TYPE_NAMES: &[&str] = &["u8", "u16", "u32", "u64", "u128", "usize"];

/// Canonical Rust spellings of [`SINT_TYPES`].
pub const SINT_TYPE_NAMES: &[&str] = &["i8", "i16", "i32", "i64", "i128", "isize"];

/// Canonical Rust spellings of [`INT_TYPES`].
pub const INT_TYPE_NAMES: &[&str] = &[
    "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize",
];

/// Canonical Rust spellings of [`FLOAT_TYPES`].
pub const FLOAT_TYPE_NAMES: &[&str] = &["f32", "f64"];

/// Canonical Rust spellings of [`NUMERIC_TYPES`].
pub const NUMERIC_TYPE_NAMES: &[&str] = &[
    "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "f32",
    "f64",
];

/// Canonical Rust spellings of [`PRIM_TYPES`] (all 17 primitives).
pub const PRIM_TYPE_NAMES: &[&str] = &[
    "()", "bool", "char", "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64",
    "i128", "isize", "f32", "f64",
];

/// Standard named compile-time primitive type-list constant recognized by item-level `comptime for`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum PrimListKind {
    UintTypes = 0,
    SintTypes = 1,
    IntTypes = 2,
    FloatTypes = 3,
    NumericTypes = 4,
    PrimTypes = 5,
}

impl PrimListKind {
    /// All standard primitive type lists in canonical order.
    pub const ALL: [Self; 6] = [
        Self::UintTypes,
        Self::SintTypes,
        Self::IntTypes,
        Self::FloatTypes,
        Self::NumericTypes,
        Self::PrimTypes,
    ];

    /// Canonical unqualified constant name (e.g. `"PRIM_TYPES"`).
    #[inline]
    pub const fn canonical_name(self) -> &'static str {
        match self {
            Self::UintTypes => "UINT_TYPES",
            Self::SintTypes => "SINT_TYPES",
            Self::IntTypes => "INT_TYPES",
            Self::FloatTypes => "FLOAT_TYPES",
            Self::NumericTypes => "NUMERIC_TYPES",
            Self::PrimTypes => "PRIM_TYPES",
        }
    }

    /// Ordered [`PrimType`] entries for this standard list.
    #[inline]
    pub const fn types(self) -> &'static [PrimType] {
        match self {
            Self::UintTypes => UINT_TYPES,
            Self::SintTypes => SINT_TYPES,
            Self::IntTypes => INT_TYPES,
            Self::FloatTypes => FLOAT_TYPES,
            Self::NumericTypes => NUMERIC_TYPES,
            Self::PrimTypes => PRIM_TYPES,
        }
    }

    /// Ordered canonical Rust type spellings for this standard list.
    #[inline]
    pub const fn type_names(self) -> &'static [&'static str] {
        match self {
            Self::UintTypes => UINT_TYPE_NAMES,
            Self::SintTypes => SINT_TYPE_NAMES,
            Self::IntTypes => INT_TYPE_NAMES,
            Self::FloatTypes => FLOAT_TYPE_NAMES,
            Self::NumericTypes => NUMERIC_TYPE_NAMES,
            Self::PrimTypes => PRIM_TYPE_NAMES,
        }
    }

    /// Resolves a bare or standard-qualified constant path (e.g. `"PRIM_TYPES"`,
    /// `"blaze_comptime::prim_lists::PRIM_TYPES"`, `"blaze_comptime::prim_lists::INT_TYPES"`) to its
    /// [`PrimListKind`]. Returns `None` for any unknown constant or non-standard module path.
    pub fn from_name(raw: &str) -> Option<Self> {
        let trimmed = raw.trim();
        let no_root = trimmed.strip_prefix("::").unwrap_or(trimmed).trim();
        let tail = match no_root.rsplit_once("::") {
            None => no_root,
            Some((prefix, ident)) => {
                if !is_standard_prim_list_prefix(prefix) {
                    return None;
                }
                ident.trim()
            }
        };
        match tail {
            "UINT_TYPES" => Some(Self::UintTypes),
            "SINT_TYPES" => Some(Self::SintTypes),
            "INT_TYPES" => Some(Self::IntTypes),
            "FLOAT_TYPES" => Some(Self::FloatTypes),
            "NUMERIC_TYPES" => Some(Self::NumericTypes),
            "PRIM_TYPES" => Some(Self::PrimTypes),
            _ => None,
        }
    }

    /// Deterministic 32-byte BLAKE3 content key for this standard primitive type list (Rule 21).
    pub fn content_key(self) -> [u8; 32] {
        let mut h = Hasher::new_derive_key(PRIM_LIST_DOMAIN);
        let name = self.canonical_name();
        let tag: u8 = match self {
            Self::UintTypes => 0,
            Self::SintTypes => 1,
            Self::IntTypes => 2,
            Self::FloatTypes => 3,
            Self::NumericTypes => 4,
            Self::PrimTypes => 5,
        };
        h.update(&[tag]);
        h.update(&u64::try_from(name.len()).unwrap_or(u64::MAX).to_le_bytes());
        h.update(name.as_bytes());
        let types = self.types();
        h.update(&u64::try_from(types.len()).unwrap_or(u64::MAX).to_le_bytes());
        for &ty in types {
            let s = ty.as_str();
            h.update(&u64::try_from(s.len()).unwrap_or(u64::MAX).to_le_bytes());
            h.update(s.as_bytes());
        }
        h.finalize()
    }
}

/// Checks whether a module path prefix names one of Blaze's standard comptime namespaces
/// (whitespace-tolerant around `::`, e.g. `blaze_comptime :: prim_lists`).
fn is_standard_prim_list_prefix(prefix: &str) -> bool {
    let mut segs = [""; 3];
    let mut len = 0usize;
    for part in prefix.split("::") {
        let seg = part.trim();
        if seg.is_empty() || len >= segs.len() {
            return false;
        }
        segs[len] = seg;
        len += 1;
    }
    match len {
        1 => matches!(segs[0], "comptime" | "prim_lists" | "blaze_comptime"),
        2 => matches!(
            (segs[0], segs[1]),
            ("std" | "core" | "blaze", "comptime")
                | ("blaze_comptime", "prim_lists")
                | ("comptime", "prim_lists")
        ),
        3 => matches!(
            (segs[0], segs[1], segs[2]),
            ("std" | "core" | "blaze", "comptime", "prim_lists")
        ),
        _ => false,
    }
}

/// Looks up a standard primitive type list by bare or standard-qualified constant name.
#[inline]
pub fn lookup_prim_list(name: &str) -> Option<&'static [PrimType]> {
    PrimListKind::from_name(name).map(PrimListKind::types)
}

/// Looks up the canonical Rust type spellings of a standard primitive type list by name.
#[inline]
pub fn lookup_prim_list_names(name: &str) -> Option<&'static [&'static str]> {
    PrimListKind::from_name(name).map(PrimListKind::type_names)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prim_list_counts_and_spellings_match_prim_type_enum() {
        assert_eq!(UINT_TYPES.len(), 6);
        assert_eq!(SINT_TYPES.len(), 6);
        assert_eq!(INT_TYPES.len(), 12);
        assert_eq!(FLOAT_TYPES.len(), 2);
        assert_eq!(NUMERIC_TYPES.len(), 14);
        assert_eq!(PRIM_TYPES.len(), 17);

        for kind in PrimListKind::ALL {
            let types = kind.types();
            let names = kind.type_names();
            assert_eq!(types.len(), names.len(), "{kind:?}");
            for (&ty, &name) in types.iter().zip(names.iter()) {
                assert_eq!(ty.as_str(), name, "{kind:?}");
            }
        }
    }

    #[test]
    fn lookup_accepts_bare_and_standard_qualified_names_and_rejects_unknowns() {
        assert_eq!(PrimListKind::from_name("PRIM_TYPES"), Some(PrimListKind::PrimTypes));
        assert_eq!(PrimListKind::from_name("UINT_TYPES"), Some(PrimListKind::UintTypes));
        assert_eq!(PrimListKind::from_name("SINT_TYPES"), Some(PrimListKind::SintTypes));
        assert_eq!(PrimListKind::from_name("INT_TYPES"), Some(PrimListKind::IntTypes));
        assert_eq!(PrimListKind::from_name("FLOAT_TYPES"), Some(PrimListKind::FloatTypes));
        assert_eq!(PrimListKind::from_name("NUMERIC_TYPES"), Some(PrimListKind::NumericTypes));
        assert_eq!(
            PrimListKind::from_name("blaze_comptime::prim_lists::PRIM_TYPES"),
            Some(PrimListKind::PrimTypes)
        );
        assert_eq!(
            PrimListKind::from_name("::blaze_comptime::prim_lists::INT_TYPES"),
            Some(PrimListKind::IntTypes)
        );
        assert_eq!(
            PrimListKind::from_name("blaze_comptime::prim_lists::FLOAT_TYPES"),
            Some(PrimListKind::FloatTypes)
        );

        assert_eq!(PrimListKind::from_name("UNKNOWN_TYPES"), None);
        assert_eq!(PrimListKind::from_name("other_crate::PRIM_TYPES"), None);
        assert_eq!(PrimListKind::from_name(""), None);
        assert_eq!(lookup_prim_list_names("PRIM_TYPES").map(<[&str]>::len), Some(17));
        assert_eq!(lookup_prim_list("BOGUS"), None);
    }

    #[test]
    fn content_keys_are_deterministic_and_distinct() {
        for (i, &a) in PrimListKind::ALL.iter().enumerate() {
            assert_eq!(a.content_key(), a.content_key());
            for &b in &PrimListKind::ALL[i + 1..] {
                assert_ne!(a.content_key(), b.content_key(), "{a:?} vs {b:?}");
            }
        }
    }
}
