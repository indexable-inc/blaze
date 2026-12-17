//! Zero-Cost 1-Byte Literal Singleton Unions (`blaze-ty::lit_union`).
//!
//! First-class compiler representation for finite unions of compile-time literal singletons such
//! as `"GET" | "POST" | "DELETE"`, `200 | 404 | 500`, or `true | false`:
//!
//! 1. **Order-independent canonical set ([`LiteralUnionSet`])**: atoms are sorted strictly
//!    ascending and deduplicated (`Bool < Int < Str`, then by value), so
//!    `("GET" | "POST") | "DELETE"` and `"DELETE" | "GET" | "POST"` are canonically identical.
//! 2. **Exact compact tag layout with guaranteed niche ([`LiteralUnionLayout`])**:
//!    - `0` atoms -> uninhabited (`!`, `size = 0`, `align = 1`)
//!    - `1` atom -> compile-time constant singleton ZST (`size = 0`, `align = 1`, `Option` is 1 byte)
//!    - `2..=256` atoms -> **exact 1-byte `u8` discriminant tag** (`size = 1`, `align = 1`),
//!      with guaranteed niche `N..=255` when `N < 256` so `Option<"GET" | "POST">` is STILL 1 byte!
//!    - `257..=65536` atoms -> exact 2-byte `u16` discriminant tag (`size = 2`, `align = 2`),
//!      with guaranteed niche `N..=65535` when `N < 65536`.
//! 3. **Exact set algebra**: `union`, `intersect`, `subtract` (powers flow-sensitive smartcast
//!    narrowing: `if method == "GET" { return; }` narrows `"GET" | "POST" | "DELETE"` to
//!    `"POST" | "DELETE"`), and `is_subset_of` / `check_widen` (powers zero-cost widening
//!    `"GET" <: "GET" | "POST"`).
//! 4. **Wire (`#[repr(wire)]`) & JSON codec helpers**: O(1) index lookup `tag_to_str` / `tag_to_int`
//!    and O(log N) binary-search `str_to_tag` / `int_to_tag` plus JSON atom encode/decode so
//!    literal unions serialize to `"GET"` / `200` on the wire while comparing as a single 1-byte
//!    integer in memory.

use core::fmt;

use blaze_own::{Alloc, cap::Vec};

use crate::guarded::{GuardedVec, guard};
use crate::union_ty::{NicheKind, UnionLayout};

/// Maximum number of distinct literal atoms representable in a [`LiteralUnionSet`] (`u16` tag).
pub const MAX_LITERAL_UNION_ATOMS: usize = 65_536;

/// Maximum number of distinct literal atoms fitting in a 1-byte `u8` discriminant tag.
pub const MAX_U8_LITERAL_UNION_ATOMS: usize = 256;

/// Primitive family of a [`LiteralAtom`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum LiteralAtomKind {
    Bool,
    Int,
    Str,
}

/// One compile-time singleton literal atom (`"GET"`, `200`, `true`).
///
/// Ordered deterministically by family (`Bool < Int < Str`) and then by value (`false < true`,
/// numeric ascending for `i128`, lexicographic UTF-8 byte order for `&str`), guaranteeing
/// order-independent canonicalization for [`LiteralUnionSet`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum LiteralAtom<'s> {
    Bool(bool),
    Int(i128),
    Str(&'s str),
}

impl<'s> LiteralAtom<'s> {
    /// Constructs a string literal atom (`"GET"`).
    #[inline]
    pub const fn str(value: &'s str) -> Self {
        Self::Str(value)
    }

    /// Constructs a signed/unsigned integer literal atom (`200`, `-1`).
    #[inline]
    pub const fn int(value: i128) -> Self {
        Self::Int(value)
    }

    /// Constructs a boolean literal atom (`true`, `false`).
    #[inline]
    pub const fn bool(value: bool) -> Self {
        Self::Bool(value)
    }

    /// Primitive family of this atom.
    #[inline]
    pub const fn kind(self) -> LiteralAtomKind {
        match self {
            Self::Bool(_) => LiteralAtomKind::Bool,
            Self::Int(_) => LiteralAtomKind::Int,
            Self::Str(_) => LiteralAtomKind::Str,
        }
    }

    /// Extracts the underlying string slice if this is [`LiteralAtom::Str`].
    #[inline]
    pub const fn as_str(self) -> Option<&'s str> {
        match self {
            Self::Str(s) => Some(s),
            Self::Bool(_) | Self::Int(_) => None,
        }
    }

    /// Extracts the underlying integer if this is [`LiteralAtom::Int`].
    #[inline]
    pub const fn as_int(self) -> Option<i128> {
        match self {
            Self::Int(v) => Some(v),
            Self::Bool(_) | Self::Str(_) => None,
        }
    }

    /// Extracts the underlying boolean if this is [`LiteralAtom::Bool`].
    #[inline]
    pub const fn as_bool(self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(b),
            Self::Int(_) | Self::Str(_) => None,
        }
    }
}

impl fmt::Display for LiteralAtom<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            LiteralAtom::Bool(b) => write!(f, "{b}"),
            LiteralAtom::Int(v) => write!(f, "{v}"),
            LiteralAtom::Str(s) => write_json_str(s, f),
        }
    }
}

/// Errors returned by [`LiteralUnionSet`] construction, widening, or wire/JSON codecs.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LiteralUnionError {
    /// Union exceeded [`MAX_LITERAL_UNION_ATOMS`] (`65_536`).
    TooManyMembers { count: usize },
    /// Queried atom is not a member of this literal union.
    UnknownAtom,
    /// Source literal union contains a member (at `missing_index` in source) absent from target.
    NotSubset { missing_index: usize },
    /// Wire/JSON value could not be decoded into any member of this literal union.
    InvalidWireValue,
    /// Decoded string bytes are not valid UTF-8.
    InvalidUtf8(core::str::Utf8Error),
    /// A syntactically valid JSON integer failed conversion to i128.
    InvalidInteger(core::num::ParseIntError),
    /// Tag value was out of range for this literal union's canonical member table.
    InvalidTag { tag: u16, count: usize },
    /// Output formatter failed while encoding a wire/JSON atom.
    FormatFailed,
}

impl fmt::Display for LiteralUnionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LiteralUnionError::InvalidUtf8(cause) => write!(f, "invalid literal string: {cause}"),
            LiteralUnionError::InvalidInteger(cause) => write!(f, "invalid literal integer: {cause}"),
            LiteralUnionError::TooManyMembers { count } => {
                write!(f, "literal union has {count} members, exceeding max {MAX_LITERAL_UNION_ATOMS}")
            }
            LiteralUnionError::UnknownAtom => {
                write!(f, "literal atom is not a member of this literal union")
            }
            LiteralUnionError::NotSubset { missing_index } => {
                write!(f, "source literal union member at index {missing_index} is not in target union")
            }
            LiteralUnionError::InvalidWireValue => {
                write!(f, "wire value does not match any member of this literal union")
            }
            LiteralUnionError::InvalidTag { tag, count } => {
                write!(f, "literal union tag {tag} out of bounds for {count} members")
            }
            LiteralUnionError::FormatFailed => {
                write!(f, "failed to format literal union atom")
            }
        }
    }
}

/// Compact runtime discriminant width of a [`LiteralUnionSet`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum LiteralUnionTagWidth {
    /// `0` or `1` atoms: zero runtime bytes (uninhabited `!` or compile-time singleton ZST).
    Zero,
    /// `2..=256` atoms: exact 1-byte `u8` discriminant tag (`0..N`), niche `N..=255`.
    U8,
    /// `257..=65536` atoms: exact 2-byte `u16` discriminant tag (`0..N`), niche `N..=65535`.
    U16,
}

impl LiteralUnionTagWidth {
    /// Width of the runtime tag in bytes (`0`, `1`, or `2`).
    #[inline]
    pub const fn bytes(self) -> u32 {
        match self {
            Self::Zero => 0,
            Self::U8 => 1,
            Self::U16 => 2,
        }
    }

    /// Required alignment of the runtime tag in bytes (`1` or `2`).
    #[inline]
    pub const fn align(self) -> u32 {
        match self {
            Self::Zero | Self::U8 => 1,
            Self::U16 => 2,
        }
    }
}

/// Computed physical layout and niche metadata for a [`LiteralUnionSet`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LiteralUnionLayout {
    /// Number of canonical literal atoms (`0..=65536`).
    pub variant_count: u32,
    /// Runtime discriminant storage width.
    pub tag_width: LiteralUnionTagWidth,
    /// Runtime size in bytes (`0` for `<= 1`, `1` for `2..=256`, `2` for `257..=65536`).
    pub size: u32,
    /// Runtime alignment in bytes (`1` for `<= 256`, `2` for `257..=65536`).
    pub align: u32,
    /// First invalid niche tag value (`Some(N)` when `2 <= N < 256` or `257 <= N < 65536`).
    pub niche_start: Option<u16>,
    /// Inclusive upper bound of the niche range (`Some(255)` for `u8`, `Some(65535)` for `u16`).
    pub niche_end: Option<u16>,
    /// Number of unused niche tag states available to enclosing enums (`Option<Self>`).
    pub niche_count: u32,
    /// Exact size in bytes of `Option<Self>`:
    /// - `0` for uninhabited `0`-variant set (`Option<!>` has 1 valid state: `None`)
    /// - `1` for `1..=255` variants (`Option<"GET" | "POST">` is STILL 1 byte via niche `N..=255`!)
    /// - `2` for `256` variants (no `u8` niche left) or `257..=65535` variants (`u16` niche!)
    /// - `4` for `65536` variants (no `u16` niche left; 2-byte aligned tag + 2-byte payload)
    pub option_size: u32,
}

impl LiteralUnionLayout {
    /// Computes the exact layout for `variant_count` canonical literal atoms (`<= 65_536`).
    #[inline]
    pub fn for_count(variant_count: usize) -> Result<Self, LiteralUnionError> {
        if variant_count > MAX_LITERAL_UNION_ATOMS {
            return Err(LiteralUnionError::TooManyMembers { count: variant_count });
        }
        let Ok(n) = u32::try_from(variant_count) else {
            return Err(LiteralUnionError::TooManyMembers { count: variant_count });
        };
        if n == 0 {
            return Ok(Self {
                variant_count: 0,
                tag_width: LiteralUnionTagWidth::Zero,
                size: 0,
                align: 1,
                niche_start: None,
                niche_end: None,
                niche_count: 0,
                option_size: 0,
            });
        }
        if n == 1 {
            return Ok(Self {
                variant_count: 1,
                tag_width: LiteralUnionTagWidth::Zero,
                size: 0,
                align: 1,
                niche_start: None,
                niche_end: None,
                niche_count: 0,
                option_size: 1,
            });
        }
        let (tag_width, max_tag) = if n <= 256 {
            (LiteralUnionTagWidth::U8, u16::from(u8::MAX))
        } else {
            (LiteralUnionTagWidth::U16, u16::MAX)
        };
        let size = tag_width.bytes();
        let niche_count = u32::from(max_tag) + 1 - n;
        let (niche_start, niche_end, option_size) = if niche_count == 0 {
            (None, None, size * 2)
        } else {
            let Ok(start) = u16::try_from(n) else {
                return Err(LiteralUnionError::TooManyMembers { count: variant_count });
            };
            (Some(start), Some(max_tag), size)
        };
        Ok(Self {
            variant_count: n,
            tag_width,
            size,
            align: tag_width.align(),
            niche_start,
            niche_end,
            niche_count,
            option_size,
        })
    }

    /// Converts this layout's niche into [`crate::union_ty::NicheKind`] so enclosing structural
    /// unions and `Option<T>` reuse the niche automatically.
    #[inline]
    pub const fn niche_kind(self) -> NicheKind {
        if self.niche_count == 0 {
            NicheKind::None
        } else {
            NicheKind::Range { offset: 0, invalid_values: self.niche_count }
        }
    }

    /// Converts this literal union layout into the shared [`UnionLayout`] descriptor.
    #[inline]
    pub const fn to_union_layout(self) -> UnionLayout {
        let tag_bytes = self.tag_width.bytes();
        UnionLayout {
            tag_bytes,
            payload_offset: tag_bytes,
            payload_size: 0,
            size: self.size,
            align: self.align,
            niche_reused: false,
            niche_member: None,
        }
    }
}

/// Compile-time coercion plan for widening a source [`LiteralUnionSet`] into a superset target.
#[derive(Debug, PartialEq, Eq)]
pub enum LiteralWidenPlan<'a> {
    /// Source and target sets are canonically identical: zero runtime cost.
    Identity,
    /// Source is a 1-atom singleton ZST widened to a constant tag in target (zero memory read).
    ConstantTag(u16),
    /// Source is a 2+ atom subset widened via `remap[src_tag] = dst_tag`.
    RemapTags(GuardedVec<'a, u16>),
    /// Source is uninhabited (`0` atoms): unreachable coercion.
    Uninhabited,
}

/// Canonical, sorted, deduplicated set of compile-time literal singleton atoms
/// (`"GET" | "POST" | "DELETE"`, `200 | 404 | 500`, `true | false`).
pub struct LiteralUnionSet<'a, 's> {
    /// Strictly ascending canonical atoms. Index `i` is the runtime discriminant tag `i`.
    atoms: Vec<LiteralAtom<'s>>,
    alloc: Alloc<'a>,
}

impl Drop for LiteralUnionSet<'_, '_> {
    fn drop(&mut self) {
        with alloc = self.alloc { self.atoms.clear_and_free(); }
    }
}

impl<'a, 's> LiteralUnionSet<'a, 's> {
    /// Constructs an empty (uninhabited `!`) literal union set.
    #[inline]
    pub fn empty(alloc: Alloc<'a>) -> Self {
        Self { atoms: Vec::new(), alloc }
    }

    /// Constructs a 1-atom literal singleton set (`"GET"`, `200`, `true`).
    #[inline]
    pub fn singleton(atom: LiteralAtom<'s>, alloc: Alloc<'a>) -> Self {
        Self { atoms: with alloc = alloc { Vec::from_slice(&[atom]) }, alloc }
    }

    /// Canonicalizes an unordered slice of literal atoms into a sorted, deduplicated
    /// [`LiteralUnionSet`].
    pub fn from_atoms(raw: &[LiteralAtom<'s>], alloc: Alloc<'a>) -> Result<Self, LiteralUnionError> {
        let atoms = with alloc = alloc { Vec::from_slice(raw) };
        Self { atoms, alloc }.canonicalize()
    }

    /// Convenience constructor for string literal unions (`"GET" | "POST"`).
    pub fn from_strs(raw: &[&'s str], alloc: Alloc<'a>) -> Result<Self, LiteralUnionError> {
        let mut set = Self::empty(alloc);
        with alloc = alloc {
            set.atoms.reserve_exact(raw.len());
            for &s in raw {
                set.atoms.push(LiteralAtom::Str(s));
            }
        }
        set.canonicalize()
    }

    /// Convenience constructor for integer literal unions (`200 | 404 | 500`).
    pub fn from_ints(raw: &[i128], alloc: Alloc<'a>) -> Result<Self, LiteralUnionError> {
        let mut set = Self::empty(alloc);
        with alloc = alloc {
            set.atoms.reserve_exact(raw.len());
            for &v in raw {
                set.atoms.push(LiteralAtom::Int(v));
            }
        }
        set.canonicalize()
    }

    fn canonicalize(mut self) -> Result<Self, LiteralUnionError> {
        self.atoms.sort_unstable();
        self.atoms.dedup();
        if self.len() > MAX_LITERAL_UNION_ATOMS {
            return Err(LiteralUnionError::TooManyMembers { count: self.len() });
        }
        Ok(self)
    }

    /// Clones this set into allocator `alloc`.
    pub fn clone_in<'b>(&self, alloc: Alloc<'b>) -> LiteralUnionSet<'b, 's> {
        let atoms = with alloc = alloc { Vec::from_slice(self.atoms.as_slice()) };
        LiteralUnionSet { atoms, alloc }
    }

    /// Canonical sorted slice of literal atoms.
    #[inline]
    pub fn atoms(&self) -> &[LiteralAtom<'s>] {
        self.atoms.as_slice()
    }

    /// Number of distinct canonical atoms in this set.
    #[inline]
    pub fn len(&self) -> usize {
        self.atoms.len()
    }

    /// Returns `true` iff this set is empty (uninhabited `!`).
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.atoms.is_empty()
    }

    /// If this set contains exactly one atom, returns it; otherwise `None`.
    #[inline]
    pub fn sole_atom(&self) -> Option<LiteralAtom<'s>> {
        if self.atoms.len() == 1 { self.atoms.first().copied() } else { None }
    }

    /// Returns `true` iff `self` and `other` have identical canonical atom lists.
    #[inline]
    pub fn eq_canonical(&self, other: &LiteralUnionSet<'_, 's>) -> bool {
        self.atoms.as_slice() == other.atoms.as_slice()
    }

    /// O(log N) membership test.
    #[inline]
    pub fn contains(&self, atom: LiteralAtom<'s>) -> bool {
        self.atoms.binary_search(&atom).is_ok()
    }

    /// O(log N) lookup of an atom's canonical `u16` discriminant tag.
    #[inline]
    pub fn tag_of(&self, atom: LiteralAtom<'s>) -> Option<u16> {
        let idx = self.atoms.binary_search(&atom).ok()?;
        u16::try_from(idx).ok()
    }

    /// O(log N) lookup of an atom's canonical 1-byte `u8` discriminant tag (returns `None` if
    /// absent or if its tag exceeds `u8::MAX`).
    #[inline]
    pub fn tag_u8_of(&self, atom: LiteralAtom<'s>) -> Option<u8> {
        let idx = self.atoms.binary_search(&atom).ok()?;
        u8::try_from(idx).ok()
    }

    /// Computes the exact compact runtime layout and niche metadata for this set.
    #[inline]
    pub fn layout(&self) -> LiteralUnionLayout {
        // Constructor guarantees `self.atoms.len() <= MAX_LITERAL_UNION_ATOMS`.
        let Ok(layout) = LiteralUnionLayout::for_count(self.atoms.len()) else {
            unreachable!("literal union exceeded its canonical atom limit");
        };
        layout
    }

    // ---------------------------------------------------------------------------------------------
    // Canonical O(N + M) Set Algebra
    // ---------------------------------------------------------------------------------------------

    /// Computes the canonical union `self ∪ other` in O(N + M) sorted merge.
    ///
    /// Example: `("GET" | "POST") | "DELETE" == "DELETE" | "GET" | "POST"`.
    pub fn union<'b>(
        &self,
        other: &LiteralUnionSet<'_, 's>,
        alloc: Alloc<'b>,
    ) -> Result<LiteralUnionSet<'b, 's>, LiteralUnionError> {
        let a = self.atoms.as_slice();
        let b = other.atoms.as_slice();
        let mut set = LiteralUnionSet::empty(alloc);
        let out = &mut set.atoms;
        with alloc = alloc { out.reserve_exact(a.len().saturating_add(b.len())); }
        let (mut i, mut j) = (0usize, 0usize);
        while i < a.len() && j < b.len() {
            match a[i].cmp(&b[j]) {
                core::cmp::Ordering::Less => {
                    with alloc = alloc { out.push(a[i]); }
                    i += 1;
                }
                core::cmp::Ordering::Greater => {
                    with alloc = alloc { out.push(b[j]); }
                    j += 1;
                }
                core::cmp::Ordering::Equal => {
                    with alloc = alloc { out.push(a[i]); }
                    i += 1;
                    j += 1;
                }
            }
        }
        if let Some(rest) = a.get(i..) {
            with alloc = alloc { out.extend_from_slice(rest); }
        }
        if let Some(rest) = b.get(j..) {
            with alloc = alloc { out.extend_from_slice(rest); }
        }
        if out.len() > MAX_LITERAL_UNION_ATOMS {
            return Err(LiteralUnionError::TooManyMembers { count: out.len() });
        }
        Ok(set)
    }

    /// Computes the canonical intersection `self ∩ other` in O(N + M) sorted merge.
    pub fn intersect<'b>(
        &self,
        other: &LiteralUnionSet<'_, 's>,
        alloc: Alloc<'b>,
    ) -> LiteralUnionSet<'b, 's> {
        let a = self.atoms.as_slice();
        let b = other.atoms.as_slice();
        let mut set = LiteralUnionSet::empty(alloc);
        with alloc = alloc { set.atoms.reserve_exact(a.len().min(b.len())); }
        let (mut i, mut j) = (0usize, 0usize);
        while i < a.len() && j < b.len() {
            match a[i].cmp(&b[j]) {
                core::cmp::Ordering::Less => i += 1,
                core::cmp::Ordering::Greater => j += 1,
                core::cmp::Ordering::Equal => {
                    with alloc = alloc { set.atoms.push(a[i]); }
                    i += 1;
                    j += 1;
                }
            }
        }
        set
    }

    /// Computes the canonical set difference `self \ other` in O(N + M) sorted merge.
    ///
    /// Powers smartcast narrowing: `("GET" | "POST" | "DELETE") \ {"GET"} == "POST" | "DELETE"`.
    pub fn subtract<'b>(
        &self,
        other: &LiteralUnionSet<'_, 's>,
        alloc: Alloc<'b>,
    ) -> LiteralUnionSet<'b, 's> {
        let a = self.atoms.as_slice();
        let b = other.atoms.as_slice();
        let mut set = LiteralUnionSet::empty(alloc);
        with alloc = alloc { set.atoms.reserve_exact(a.len()); }
        let (mut i, mut j) = (0usize, 0usize);
        while i < a.len() && j < b.len() {
            match a[i].cmp(&b[j]) {
                core::cmp::Ordering::Less => {
                    with alloc = alloc { set.atoms.push(a[i]); }
                    i += 1;
                }
                core::cmp::Ordering::Greater => {
                    j += 1;
                }
                core::cmp::Ordering::Equal => {
                    i += 1;
                    j += 1;
                }
            }
        }
        if let Some(rest) = a.get(i..) {
            with alloc = alloc { set.atoms.extend_from_slice(rest); }
        }
        set
    }

    /// Convenience for subtracting a single literal atom (`self \ {atom}`).
    pub fn subtract_atom(&self, atom: LiteralAtom<'s>, alloc: Alloc<'a>) -> Self {
        let a = self.atoms.as_slice();
        match a.binary_search(&atom) {
            Err(_) => self.clone_in(alloc),
            Ok(pos) => {
                let mut set = Self::empty(alloc);
                with alloc = alloc {
                    set.atoms.reserve_exact(a.len().saturating_sub(1));
                    if let Some(head) = a.get(..pos) {
                        set.atoms.extend_from_slice(head);
                    }
                    if let Some(tail) = a.get(pos + 1..) {
                        set.atoms.extend_from_slice(tail);
                    }
                }
                set
            }
        }
    }

    /// Returns `true` iff every atom in `self` is also in `superset` (`self ⊆ superset`),
    /// computed in O(N + M) sorted scan.
    ///
    /// Powers zero-cost widening coercion: `"GET" <: "GET" | "POST"`.
    pub fn is_subset_of(&self, superset: &LiteralUnionSet<'_, 's>) -> bool {
        let sub = self.atoms.as_slice();
        let sup = superset.atoms.as_slice();
        if sub.len() > sup.len() {
            return false;
        }
        let (mut i, mut j) = (0usize, 0usize);
        while i < sub.len() && j < sup.len() {
            match sub[i].cmp(&sup[j]) {
                core::cmp::Ordering::Less => return false,
                core::cmp::Ordering::Greater => j += 1,
                core::cmp::Ordering::Equal => {
                    i += 1;
                    j += 1;
                }
            }
        }
        i == sub.len()
    }

    /// Computes the exact compile-time widening coercion plan from `self` into `target`.
    ///
    /// Returns [`LiteralUnionError::NotSubset`] if any atom of `self` is absent from `target`.
    pub fn check_widen(
        &self,
        target: &LiteralUnionSet<'_, 's>,
        alloc: Alloc<'a>,
    ) -> Result<LiteralWidenPlan<'a>, LiteralUnionError> {
        let sub = self.atoms.as_slice();
        let sup = target.atoms.as_slice();
        if sub.is_empty() {
            return Ok(LiteralWidenPlan::Uninhabited);
        }
        if sub == sup {
            return Ok(LiteralWidenPlan::Identity);
        }
        if sub.len() == 1 {
            let Some(dst_tag) = target.tag_of(sub[0]) else {
                return Err(LiteralUnionError::NotSubset { missing_index: 0 });
            };
            return Ok(LiteralWidenPlan::ConstantTag(dst_tag));
        }
        let mut remap = GuardedVec::with_capacity_in(sub.len(), alloc);
        let (mut i, mut j) = (0usize, 0usize);
        while i < sub.len() && j < sup.len() {
            match sub[i].cmp(&sup[j]) {
                core::cmp::Ordering::Less => {
                    return Err(LiteralUnionError::NotSubset { missing_index: i });
                }
                core::cmp::Ordering::Greater => j += 1,
                core::cmp::Ordering::Equal => {
                    let Ok(dst_tag) = u16::try_from(j) else {
                        return Err(LiteralUnionError::TooManyMembers { count: sup.len() });
                    };
                    remap.push(dst_tag);
                    i += 1;
                    j += 1;
                }
            }
        }
        if i < sub.len() {
            return Err(LiteralUnionError::NotSubset { missing_index: i });
        }
        Ok(LiteralWidenPlan::RemapTags(remap))
    }

    // ---------------------------------------------------------------------------------------------
    // Wire (`#[repr(wire)]`) & JSON Codec Helpers
    // ---------------------------------------------------------------------------------------------

    /// O(1) lookup of the literal atom at canonical `u16` discriminant `tag`.
    #[inline]
    pub fn tag_to_atom(&self, tag: u16) -> Option<LiteralAtom<'s>> {
        self.atoms.get(usize::from(tag)).copied()
    }

    /// O(1) wire/JSON decode of a 1-byte `u8` tag into its `&str` representation.
    #[inline]
    pub fn tag_to_str(&self, tag: u8) -> Option<&'s str> {
        self.atoms.get(usize::from(tag)).and_then(|a| a.as_str())
    }

    /// O(1) wire/JSON decode of a 2-byte `u16` tag into its `&str` representation.
    #[inline]
    pub fn tag_u16_to_str(&self, tag: u16) -> Option<&'s str> {
        self.atoms.get(usize::from(tag)).and_then(|a| a.as_str())
    }

    /// O(log N) binary-search wire/JSON encode of a `&str` into its 1-byte `u8` tag.
    #[inline]
    pub fn str_to_tag(&self, value: &str) -> Option<u8> {
        let idx = self.atoms.binary_search_by(|atom| match *atom {
            LiteralAtom::Bool(_) | LiteralAtom::Int(_) => core::cmp::Ordering::Less,
            LiteralAtom::Str(s) => s.cmp(value),
        }).ok()?;
        u8::try_from(idx).ok()
    }

    /// O(log N) binary-search wire/JSON encode of a `&str` into its `u16` tag.
    #[inline]
    pub fn str_to_tag_u16(&self, value: &str) -> Option<u16> {
        let idx = self.atoms.binary_search_by(|atom| match *atom {
            LiteralAtom::Bool(_) | LiteralAtom::Int(_) => core::cmp::Ordering::Less,
            LiteralAtom::Str(s) => s.cmp(value),
        }).ok()?;
        u16::try_from(idx).ok()
    }

    /// O(1) wire/JSON decode of a 1-byte `u8` tag into its `i128` integer value.
    #[inline]
    pub fn tag_to_int(&self, tag: u8) -> Option<i128> {
        self.atoms.get(usize::from(tag)).and_then(|a| a.as_int())
    }

    /// O(1) wire/JSON decode of a 2-byte `u16` tag into its `i128` integer value.
    #[inline]
    pub fn tag_u16_to_int(&self, tag: u16) -> Option<i128> {
        self.atoms.get(usize::from(tag)).and_then(|a| a.as_int())
    }

    /// O(log N) binary-search wire/JSON encode of an `i128` into its 1-byte `u8` tag.
    #[inline]
    pub fn int_to_tag(&self, value: i128) -> Option<u8> {
        self.tag_u8_of(LiteralAtom::Int(value))
    }

    /// O(log N) binary-search wire/JSON encode of an `i128` into its `u16` tag.
    #[inline]
    pub fn int_to_tag_u16(&self, value: i128) -> Option<u16> {
        self.tag_of(LiteralAtom::Int(value))
    }

    /// O(1) wire/JSON decode of a 1-byte `u8` tag into its `bool` value.
    #[inline]
    pub fn tag_to_bool(&self, tag: u8) -> Option<bool> {
        self.atoms.get(usize::from(tag)).and_then(|a| a.as_bool())
    }

    /// O(log N) wire/JSON encode of a `bool` into its 1-byte `u8` tag.
    #[inline]
    pub fn bool_to_tag(&self, value: bool) -> Option<u8> {
        self.tag_u8_of(LiteralAtom::Bool(value))
    }

    /// Encodes `tag` as a JSON literal (`"GET"`, `200`, or `true`) directly into `out`.
    pub fn encode_json_atom(
        &self,
        tag: u16,
        out: &mut impl fmt::Write,
    ) -> Result<(), LiteralUnionError> {
        let Some(atom) = self.tag_to_atom(tag) else {
            return Err(LiteralUnionError::InvalidTag { tag, count: self.atoms.len() });
        };
        write!(out, "{atom}").map_err(|fmt::Error| LiteralUnionError::FormatFailed)
    }

    /// Decodes a trimmed JSON literal (`"POST"`, `404`, `true`) into its canonical tag.
    pub fn decode_json_atom(&self, raw: &str) -> Result<u16, LiteralUnionError> {
        let trimmed = raw.trim_matches(|c| matches!(c, ' ' | '\n' | '\r' | '\t'));
        if trimmed == "true" {
            return self
                .tag_of(LiteralAtom::Bool(true))
                .ok_or(LiteralUnionError::InvalidWireValue);
        }
        if trimmed == "false" {
            return self
                .tag_of(LiteralAtom::Bool(false))
                .ok_or(LiteralUnionError::InvalidWireValue);
        }
        if let Some(rest) = trimmed.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
            if rest.bytes().any(|b| b < 0x20) {
                return Err(LiteralUnionError::InvalidWireValue);
            }
            if !rest.contains('\\') {
                if rest.contains('"') {
                    return Err(LiteralUnionError::InvalidWireValue);
                }
                return self
                    .str_to_tag_u16(rest)
                    .ok_or(LiteralUnionError::InvalidWireValue);
            }
            let mut decoded = guard(with alloc = self.alloc { Vec::with_capacity(rest.len()) }, self.alloc);
            return self.escaped_tag(rest.as_bytes(), &mut decoded.0);
        }
        if !is_rfc8259_json_int(trimmed) {
            return Err(LiteralUnionError::InvalidWireValue);
        }
        let parsed = trimmed.parse::<i128>().map_err(LiteralUnionError::InvalidInteger)?;
        self.int_to_tag_u16(parsed)
            .ok_or(LiteralUnionError::InvalidWireValue)
    }

    fn escaped_tag(&self, bytes: &[u8], decoded: &mut Vec<u8>) -> Result<u16, LiteralUnionError> {
        // Each escape produces at most as many bytes as it consumes.
        with alloc = self.alloc {
            let mut i = 0usize;
            while i < bytes.len() {
                if bytes[i] == b'"' {
                    return Err(LiteralUnionError::InvalidWireValue);
                }
                if bytes[i] == b'\\' {
                    i += 1;
                    let Some(&esc) = bytes.get(i) else {
                        return Err(LiteralUnionError::InvalidWireValue);
                    };
                    match esc {
                        b'"' => decoded.push(b'"'),
                        b'\\' => decoded.push(b'\\'),
                        b'/' => decoded.push(b'/'),
                        b'b' => decoded.push(0x08),
                        b'f' => decoded.push(0x0C),
                        b'n' => decoded.push(b'\n'),
                        b'r' => decoded.push(b'\r'),
                        b't' => decoded.push(b'\t'),
                        b'u' => {
                            let first = json_hex_unit(&bytes[i + 1..])?;
                            i += 4;
                            let scalar = if (0xd800..=0xdbff).contains(&first) {
                                let pair = bytes[i + 1..].strip_prefix(b"\\u")
                                    .ok_or(LiteralUnionError::InvalidWireValue)?;
                                let second = json_hex_unit(pair)?;
                                if !(0xdc00..=0xdfff).contains(&second) {
                                    return Err(LiteralUnionError::InvalidWireValue);
                                }
                                i += 6;
                                0x10000 + ((first - 0xd800) << 10) + (second - 0xdc00)
                            } else {
                                first
                            };
                            let ch = char::from_u32(scalar).ok_or(LiteralUnionError::InvalidWireValue)?;
                            decoded.extend_from_slice(ch.encode_utf8(&mut [0; 4]).as_bytes());
                        }
                        _ => return Err(LiteralUnionError::InvalidWireValue),
                    }
                } else {
                    decoded.push(bytes[i]);
                }
                i += 1;
            }
            let s = core::str::from_utf8(decoded.as_slice()).map_err(LiteralUnionError::InvalidUtf8)?;
            self.str_to_tag_u16(s).ok_or(LiteralUnionError::InvalidWireValue)
        }
    }
}

impl<'a, 's> Clone for LiteralUnionSet<'a, 's> {
    #[inline]
    fn clone(&self) -> Self {
        self.clone_in(self.alloc)
    }
}

impl<'a, 'b, 's> PartialEq<LiteralUnionSet<'b, 's>> for LiteralUnionSet<'a, 's> {
    #[inline]
    fn eq(&self, other: &LiteralUnionSet<'b, 's>) -> bool {
        self.eq_canonical(other)
    }
}

impl Eq for LiteralUnionSet<'_, '_> {}

impl fmt::Debug for LiteralUnionSet<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.atoms.iter()).finish()
    }
}

impl fmt::Display for LiteralUnionSet<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.atoms.is_empty() {
            return f.write_str("!");
        }
        for (idx, atom) in self.atoms.iter().enumerate() {
            if idx > 0 {
                f.write_str(" | ")?;
            }
            write!(f, "{atom}")?;
        }
        Ok(())
    }
}

fn json_hex_unit(bytes: &[u8]) -> Result<u32, LiteralUnionError> {
    let digits = bytes.get(..4).ok_or(LiteralUnionError::InvalidWireValue)?;
    let mut unit = 0;
    for &byte in digits {
        let digit = char::from(byte).to_digit(16).ok_or(LiteralUnionError::InvalidWireValue)?;
        unit = (unit << 4) | digit;
    }
    Ok(unit)
}

fn is_rfc8259_json_int(s: &str) -> bool {
    let digits = s.strip_prefix('-').unwrap_or(s);
    let bytes = digits.as_bytes();
    if bytes.is_empty() {
        return false;
    }
    if bytes.len() > 1 && bytes[0] == b'0' {
        return false;
    }
    bytes.iter().all(u8::is_ascii_digit)
}

fn write_json_str(s: &str, out: &mut impl fmt::Write) -> fmt::Result {
    out.write_char('"')?;
    for ch in s.chars() {
        match ch {
            '"' => out.write_str("\\\"")?,
            '\\' => out.write_str("\\\\")?,
            '\x08' => out.write_str("\\b")?,
            '\x0C' => out.write_str("\\f")?,
            '\n' => out.write_str("\\n")?,
            '\r' => out.write_str("\\r")?,
            '\t' => out.write_str("\\t")?,
            c if u32::from(c) < 0x20 => write!(out, "\\u{:04x}", u32::from(c))?,
            other => out.write_char(other)?,
        }
    }
    out.write_char('"')
}

#[cfg(test)]
mod tests {
    use super::{
        LiteralAtom, LiteralUnionError, LiteralUnionLayout, LiteralUnionSet, LiteralUnionTagWidth, LiteralWidenPlan,
        NicheKind,
    };
    use std::string::String;

    #[test]
    fn full_u16_tag_space_has_no_niche() -> Result<(), LiteralUnionError> {
        let last = LiteralUnionLayout::for_count(65_535)?;
        assert_eq!((last.niche_start, last.niche_count), (Some(u16::MAX), 1));
        let full = LiteralUnionLayout::for_count(65_536)?;
        assert_eq!((full.niche_start, full.niche_count, full.option_size), (None, 0, 4));
        assert_eq!(LiteralUnionLayout::for_count(65_537), Err(LiteralUnionError::TooManyMembers { count: 65_537 }));
        Ok(())
    }

    #[test]
    fn wire_errors_preserve_conversion_causes() {
        let alloc = blaze_own::testing::heap().alloc();
        let set = LiteralUnionSet::singleton(LiteralAtom::Int(0), alloc);
        assert!(matches!(
            set.decode_json_atom("170141183460469231731687303715884105728"),
            Err(LiteralUnionError::InvalidInteger(cause))
                if cause.kind() == &core::num::IntErrorKind::PosOverflow
        ));
        // The public decoder takes &str, so inject malformed bytes at the escape decoder.
        let mut decoded = super::guard(super::Vec::new(), alloc);
        assert!(matches!(
            set.escaped_tag(b"a\xff", &mut decoded.0),
            Err(LiteralUnionError::InvalidUtf8(cause))
                if cause.valid_up_to() == 1 && cause.error_len() == Some(1)
        ));
    }

    #[test]
    fn json_control_and_surrogate_escapes_preserve_tags() {
        let counting = blaze_own::testing::Counting::new(blaze_own::testing::heap().alloc());
        let erased = blaze_own::Erased::new(&counting);
        let alloc = erased.handle();
        let set = LiteralUnionSet::singleton(LiteralAtom::Str("\0\u{10000}"), alloc);
        let mut json = String::new();
        assert_eq!(set.encode_json_atom(0, &mut json), Ok(()));
        assert_eq!(set.decode_json_atom(&json), Ok(0));
        assert_eq!(set.decode_json_atom(r#""\u0000\ud800\udc00""#), Ok(0));
        for invalid in ["\"\0\u{10000}\"", r#""\ud800""#, r#""\udc00""#, r#""\u000""#] {
            assert_eq!(set.decode_json_atom(invalid), Err(LiteralUnionError::InvalidWireValue));
        }
        drop(set);
        counting.assert_empty();
        let number = LiteralUnionSet::singleton(LiteralAtom::Int(1), alloc);
        assert_eq!(number.decode_json_atom("\u{a0}1"), Err(LiteralUnionError::InvalidWireValue));
    }

    #[test]
    fn order_independent_canonicalization_and_dedup() {
        let alloc = blaze_own::testing::heap().alloc();
        let Ok(a) = LiteralUnionSet::from_strs(&["GET", "POST", "DELETE"], alloc) else {
            panic!("failed to build a");
        };
        let Ok(b) = LiteralUnionSet::from_strs(&["DELETE", "POST", "GET", "POST"], alloc) else {
            panic!("failed to build b");
        };
        assert_eq!(a, b);
        assert_eq!(
            a.atoms(),
            &[
                LiteralAtom::Str("DELETE"),
                LiteralAtom::Str("GET"),
                LiteralAtom::Str("POST"),
            ]
        );

        // ("GET" | "POST") | "DELETE" == "DELETE" | "GET" | "POST"
        let Ok(gp) = LiteralUnionSet::from_strs(&["GET", "POST"], alloc) else {
            panic!("failed to build gp");
        };
        let del = LiteralUnionSet::singleton(LiteralAtom::Str("DELETE"), alloc);
        let Ok(merged) = gp.union(&del, alloc) else {
            panic!("union failed");
        };
        assert_eq!(merged, a);
    }

    #[test]
    fn layout_is_one_byte_u8_tag_with_niche_for_option() {
        let alloc = blaze_own::testing::heap().alloc();
        let Ok(methods) = LiteralUnionSet::from_strs(&["GET", "POST", "DELETE"], alloc) else {
            panic!("failed to build methods");
        };
        let layout = methods.layout();
        assert_eq!(layout.variant_count, 3);
        assert_eq!(layout.tag_width, LiteralUnionTagWidth::U8);
        assert_eq!(layout.size, 1);
        assert_eq!(layout.align, 1);
        assert_eq!(layout.niche_start, Some(3));
        assert_eq!(layout.niche_end, Some(255));
        assert_eq!(layout.niche_count, 253);
        assert_eq!(layout.option_size, 1);
        assert_eq!(
            layout.niche_kind(),
            NicheKind::Range { offset: 0, invalid_values: 253 }
        );

        // Boundary checks: 1 (singleton ZST), 255 (still 1-byte Option), 256 (no u8 niche), 257 (u16 tag).
        let Ok(l1) = LiteralUnionLayout::for_count(1) else { panic!("l1") };
        assert_eq!(l1.size, 0);
        assert_eq!(l1.option_size, 1);

        let Ok(l255) = LiteralUnionLayout::for_count(255) else { panic!("l255") };
        assert_eq!(l255.size, 1);
        assert_eq!(l255.niche_count, 1);
        assert_eq!(l255.option_size, 1);

        let Ok(l256) = LiteralUnionLayout::for_count(256) else { panic!("l256") };
        assert_eq!(l256.size, 1);
        assert_eq!(l256.niche_count, 0);
        assert_eq!(l256.option_size, 2);

        let Ok(l257) = LiteralUnionLayout::for_count(257) else { panic!("l257") };
        assert_eq!(l257.tag_width, LiteralUnionTagWidth::U16);
        assert_eq!(l257.size, 2);
        assert_eq!(l257.align, 2);
        assert_eq!(l257.niche_start, Some(257));
        assert_eq!(l257.niche_end, Some(u16::MAX));
        assert_eq!(l257.option_size, 2);
    }

    #[test]
    fn widening_subset_and_rejection_causal_proofs() {
        let alloc = blaze_own::testing::heap().alloc();
        let get = LiteralUnionSet::singleton(LiteralAtom::Str("GET"), alloc);
        let patch = LiteralUnionSet::singleton(LiteralAtom::Str("PATCH"), alloc);
        let Ok(get_post) = LiteralUnionSet::from_strs(&["GET", "POST"], alloc) else {
            panic!("get_post");
        };
        let Ok(all) = LiteralUnionSet::from_strs(&["GET", "POST", "DELETE"], alloc) else {
            panic!("all");
        };

        assert!(get.is_subset_of(&get_post));
        assert!(!patch.is_subset_of(&get_post));

        let Ok(plan_singleton) = get.check_widen(&get_post, alloc) else {
            panic!("singleton widen should pass");
        };
        assert_eq!(plan_singleton, LiteralWidenPlan::ConstantTag(0));

        assert_eq!(
            patch.check_widen(&get_post, alloc),
            Err(LiteralUnionError::NotSubset { missing_index: 0 })
        );

        let Ok(plan_subset) = get_post.check_widen(&all, alloc) else {
            panic!("subset widen should pass");
        };
        match plan_subset {
            LiteralWidenPlan::RemapTags(remap) => {
                // In `get_post`: 0="GET", 1="POST". In `all`: 0="DELETE", 1="GET", 2="POST".
                assert_eq!(remap.as_slice(), &[1, 2]);
            }
            LiteralWidenPlan::Identity
            | LiteralWidenPlan::ConstantTag(_)
            | LiteralWidenPlan::Uninhabited => panic!("expected RemapTags"),
        }
    }

    #[test]
    fn subtract_narrows_literal_union_step_by_step() {
        let alloc = blaze_own::testing::heap().alloc();
        let Ok(get_post) = LiteralUnionSet::from_strs(&["GET", "POST"], alloc) else {
            panic!("get_post");
        };
        let get = LiteralUnionSet::singleton(LiteralAtom::Str("GET"), alloc);
        let narrowed = get_post.subtract(&get, alloc);
        assert_eq!(narrowed.len(), 1);
        assert_eq!(narrowed.sole_atom(), Some(LiteralAtom::Str("POST")));

        let empty = narrowed.subtract_atom(LiteralAtom::Str("POST"), alloc);
        assert!(empty.is_empty());
    }

    #[test]
    fn wire_and_json_round_trip_strings_and_ints() {
        let alloc = blaze_own::testing::heap().alloc();
        let Ok(methods) = LiteralUnionSet::from_strs(&["GET", "POST", "DELETE"], alloc) else {
            panic!("methods");
        };
        let Some(post_tag) = methods.str_to_tag("POST") else {
            panic!("POST must have a tag");
        };
        assert_eq!(methods.tag_to_str(post_tag), Some("POST"));
        assert_eq!(methods.str_to_tag("PATCH"), None);

        let mut json = String::new();
        assert_eq!(methods.encode_json_atom(u16::from(post_tag), &mut json), Ok(()));
        assert_eq!(json, "\"POST\"");
        assert_eq!(methods.decode_json_atom(&json), Ok(u16::from(post_tag)));
        assert_eq!(
            methods.decode_json_atom("\"PATCH\""),
            Err(LiteralUnionError::InvalidWireValue)
        );

        let Ok(status) = LiteralUnionSet::from_ints(&[200, 404, 500], alloc) else {
            panic!("status");
        };
        let Some(tag_404) = status.int_to_tag(404) else {
            panic!("404 must have a tag");
        };
        assert_eq!(status.tag_to_int(tag_404), Some(404));
        assert_eq!(status.int_to_tag(418), None);

        let mut int_json = String::new();
        assert_eq!(status.encode_json_atom(u16::from(tag_404), &mut int_json), Ok(()));
        assert_eq!(int_json, "404");
        assert_eq!(status.decode_json_atom(" 404 "), Ok(u16::from(tag_404)));
    }
}
