//! Single-slab columns for plain structs with a verified [`SoaRow`] layout.
//! Dense columns reserve exactly one element per logical row of capacity.
//! Only boolean columns round up to whole words, with one bit per row.
//! Only the optional reflection plan owns a descriptor buffer.

#![cfg_attr(not(test), no_std)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(custom_inner_attributes, register_tool)]
#![register_tool(blaze)]

#![deny(unsafe_code)]
#![blaze::sans_io]

#[cfg(blaze)]
mod extended;
mod schema;
#[expect(unsafe_code, reason = "SoaRow describes field moves and typed borrows over the raw SoaSlab")]
mod slab;

#[cfg(blaze)]
pub use extended::{for_each_reflected_field, reflect_fields, soa_column_plan, verify_soa_row_schema};
pub use schema::{SOA_BIT_BLOCK, SoaFieldMeta, SoaLayout, SoaSchema};
pub use slab::SoaRow;

use core::alloc::Layout;
use core::any::TypeId;
use core::fmt;
use core::marker::PhantomData;
use core::mem::{align_of, size_of};

use blaze_own::cap::{SoaSlab, Vec as CapVec};
use blaze_own::soa::{Field, bit_words_for};
use blaze_own::{Alloc, AllocFailure, Arena, Bump, DropWith};

use blaze_logical_table::{RowId, RowIdIter, TablePushError};
use blaze_reflect::{FieldDesc, TypeTag, type_schema_hash};

/// Error returned by [`Soa::try_push`] preserving ownership of the row.
pub type SoaPushError<T> = TablePushError<T>;

/// Owns the fields of exactly `len` rows. The slab stores the pointer,
/// logical row count and capacity in 16 bytes on 64-bit targets.
///
/// Keep the original allocator alive and use it for all growth and release.
/// Tear down explicitly with [`Soa::free`] or [`DropWith`]. In a bump allocator,
/// [`Soa::drop_in_bump`] drops the rows and leaves slab reclamation to the bump.
///
/// [`RowId`] identifies a position. Swap removal moves the last row into the
/// removed position, and later pushes can reuse positions vacated by shrinking.
#[blaze::linear]
#[must_use]
pub struct Soa<T: SoaRow> {
    slab: SoaSlab,
    _row: PhantomData<T>,
}

/// Physical column storage strategy derived from a reflected [`FieldDesc`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SoaColumnStorage {
    /// Zero-sized field (`size == 0`): occupies 0 bytes in the columnar slab.
    ZeroSized,
    /// `bool` field: bit-packed at 1 bit per row (`BitCol`, 8x denser than `Vec<bool>`).
    BitPacked1,
    /// Contiguous aligned column of `elem_size`-byte elements with natural alignment `elem_align`.
    Dense { elem_size: usize, elem_align: usize },
}

impl SoaColumnStorage {
    const fn classify(size: usize, align: usize, tag: TypeTag) -> Self {
        if size == 0 {
            Self::ZeroSized
        } else if matches!(tag, TypeTag::Bool) && size == 1 && align == 1 {
            Self::BitPacked1
        } else {
            Self::Dense { elem_size: size, elem_align: align }
        }
    }

    const fn slab_field(self, source_align: usize) -> Field {
        match self {
            Self::ZeroSized => Field::new(0, source_align),
            Self::BitPacked1 => Field::bit_packed1(),
            Self::Dense { elem_size, elem_align } => Field::new(elem_size, elem_align),
        }
    }
}

/// One planned physical column inside a comptime-reflected [`Soa<T>`] slab.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SoaColumnDesc {
    /// Declared field name on the plain source `struct T`.
    pub field_name: &'static str,
    /// Zero-based declaration index of the field on `T`.
    pub field_index: usize,
    /// Physical storage strategy chosen for this column.
    pub storage: SoaColumnStorage,
    /// Slab alignment, including the original alignment for a zero-sized field.
    pub align: usize,
}

/// Alignment-sorted single-slab column plan synthesized from any plain `struct T`'s reflected
/// [`FieldDesc`] list (`fields_of::<T>()` under `cfg(blaze)` or explicit `&[FieldDesc]`).
pub struct SoaColumnPlan {
    columns: CapVec<SoaColumnDesc>,
    dense_row_bytes: usize,
    bit_columns: usize,
    max_align: usize,
    layout_valid: bool,
}

impl SoaColumnPlan {
    /// Planned columns sorted descending by alignment (then ascending by declaration index) for
    /// zero-padding single-slab allocation.
    #[blaze::max_complexity(O(1))]
    #[inline]
    #[must_use]
    pub fn columns(&self) -> &[SoaColumnDesc] {
        self.columns.as_slice()
    }

    /// Total bytes per row across all dense (non-bit-packed) columns.
    #[blaze::max_complexity(O(1))]
    #[inline]
    #[must_use]
    pub const fn dense_row_bytes(&self) -> usize {
        self.dense_row_bytes
    }

    /// Number of `bool` columns promoted to 1-bit-per-row [`SoaColumnStorage::BitPacked1`].
    #[blaze::max_complexity(O(1))]
    #[inline]
    #[must_use]
    pub const fn bit_columns(&self) -> usize {
        self.bit_columns
    }

    /// Maximum column alignment required by the single backing slab.
    #[blaze::max_complexity(O(1))]
    #[inline]
    #[must_use]
    pub const fn max_align(&self) -> usize {
        self.max_align
    }

    /// Allocation size at a logical capacity. Only packed columns round up to words.
    #[blaze::max_complexity(O(1))]
    pub fn slab_bytes_for(&self, cap: usize) -> Option<usize> {
        if !self.layout_valid { return None }
        let dense = self.dense_row_bytes.checked_mul(cap)?;
        let packed = self.bit_columns.checked_mul(size_of::<u64>())?.checked_mul(bit_words_for(cap))?;
        let bytes = dense.checked_add(packed)?;
        match Layout::from_size_align(bytes, self.max_align) {
            Ok(layout) => Some(layout.size()),
            Err(_) => None,
        }
    }

    /// Byte offset by declaration index. The plan is already in slab order.
    pub fn column_offset_in_slab(&self, field_index: usize, cap: usize) -> Option<usize> {
        self.slab_bytes_for(cap)?;
        let mut prefix = 0usize;
        for col in self.columns() {
            if col.field_index == field_index {
                return Some(prefix);
            }
            let field = col.storage.slab_field(col.align);
            prefix = prefix.checked_add(field.size.checked_mul(field.units_for(cap))?)?;
        }
        None
    }

    /// Deallocates the column plan's backing buffer through `using alloc`.
    #[inline]
    pub fn free(self) using alloc: Alloc<'_> {
        self.columns.free();
    }

    /// Drops the column plan without deallocating in a bump arena.
    #[inline]
    pub fn drop_in_bump(self) {
        self.columns.drop_in_bump();
    }
}

impl<'a> DropWith<Alloc<'a>> for SoaColumnPlan {
    #[inline]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.columns.drop_with(alloc);
    }
}

impl<'a> DropWith<Bump<'a>> for SoaColumnPlan {
    #[inline]
    fn drop_with(self, bump: Bump<'a>) {
        self.columns.drop_with(bump);
    }
}

impl<'a> DropWith<Arena<'a>> for SoaColumnPlan {
    #[inline]
    fn drop_with(self, arena: Arena<'a>) {
        self.columns.drop_with(arena);
    }
}

const fn type_tag_matches_layout(tag: TypeTag, size: usize, align: usize) -> bool {
    match tag {
        TypeTag::Bool => size == size_of::<bool>() && align == align_of::<bool>(),
        TypeTag::I8 => size == size_of::<i8>() && align == align_of::<i8>(),
        TypeTag::I16 => size == size_of::<i16>() && align == align_of::<i16>(),
        TypeTag::I32 => size == size_of::<i32>() && align == align_of::<i32>(),
        TypeTag::I64 => size == size_of::<i64>() && align == align_of::<i64>(),
        TypeTag::I128 => size == size_of::<i128>() && align == align_of::<i128>(),
        TypeTag::Isize => size == size_of::<isize>() && align == align_of::<isize>(),
        TypeTag::U8 => size == size_of::<u8>() && align == align_of::<u8>(),
        TypeTag::U16 => size == size_of::<u16>() && align == align_of::<u16>(),
        TypeTag::U32 => size == size_of::<u32>() && align == align_of::<u32>(),
        TypeTag::U64 => size == size_of::<u64>() && align == align_of::<u64>(),
        TypeTag::U128 => size == size_of::<u128>() && align == align_of::<u128>(),
        TypeTag::Usize => size == size_of::<usize>() && align == align_of::<usize>(),
        TypeTag::F16 => size == 2 && align == 2,
        TypeTag::F32 => size == size_of::<f32>() && align == align_of::<f32>(),
        TypeTag::F64 => size == size_of::<f64>() && align == align_of::<f64>(),
        TypeTag::F128 => size == 16 && align == 16,
        TypeTag::Char => size == size_of::<char>() && align == align_of::<char>(),
        TypeTag::Never => size == 0 && align == 1,
        TypeTag::Ref | TypeTag::Ptr => {
            (size == size_of::<*const ()>() && align == align_of::<*const ()>())
                || (size == size_of::<*const [()]>() && align == align_of::<*const [()]>())
        }
        // Compiler reflection emits `TypeTag::Str` for `&str` fields.
        TypeTag::Str => size == size_of::<&str>() && align == align_of::<&str>(),
        TypeTag::Slice => false,
        TypeTag::Fn => size == size_of::<fn()>() && align == align_of::<fn()>(),
        TypeTag::Array
        | TypeTag::Tuple
        | TypeTag::Struct
        | TypeTag::Enum
        | TypeTag::Union
        | TypeTag::Record
        | TypeTag::Opaque => true,
    }
}

/// Computes a deterministic, alignment-sorted single-slab [`SoaColumnPlan`] from any plain
/// struct's reflected [`FieldDesc`] slice (promoting `TypeTag::Bool` to 1-bit bit-packed columns).
#[blaze::max_complexity(O(N log N))]
pub fn plan_soa_columns(
    fields: &[FieldDesc],
) -> Result<SoaColumnPlan, AllocFailure> using alloc: Alloc<'_> {
    let mut columns = CapVec::try_with_capacity(fields.len())?;
    let mut dense_row_bytes = 0usize;
    let mut bit_columns = 0usize;
    let mut max_align = 1usize;
    let mut max_end = 0usize;
    let mut layout_valid = true;

    for (i, f) in fields.iter().enumerate() {
        // Packed source offsets need not satisfy the slab column's natural alignment.
        layout_valid &= f.index == i
            && Field::new(f.size, f.align).is_valid()
            && type_tag_matches_layout(f.type_tag, f.size, f.align);
        if let Some(end) = f.offset.checked_add(f.size) {
            max_end = max_end.max(end);
        } else {
            layout_valid = false;
        }
        let storage = SoaColumnStorage::classify(f.size, f.align, f.type_tag);
        let field = storage.slab_field(f.align);
        let align = field.align;
        if field.is_bit_packed() {
            bit_columns += 1;
        } else if let Some(total) = dense_row_bytes.checked_add(field.size) {
            dense_row_bytes = total;
        } else {
            dense_row_bytes = usize::MAX;
            layout_valid = false;
        }
        if align > max_align {
            max_align = align;
        }
        if let Err(refused) = columns.try_push(SoaColumnDesc {
            field_name: f.name,
            field_index: f.index,
            storage,
            align,
        }) {
            columns.free();
            return Err(refused.why);
        }
    }

    layout_valid &= Layout::from_size_align(max_end, 1).is_ok();
    layout_valid &= bit_columns
        .checked_mul(size_of::<u64>())
        .and_then(|packed| dense_row_bytes.checked_add(packed))
        .is_some();

    // Reuse the plan buffer to check source spans in offset order without another allocation.
    if layout_valid {
        columns
            .as_mut_slice()
            .sort_unstable_by_key(|col| fields.get(col.field_index).map(|f| f.offset));
        let mut previous_end = 0;
        layout_valid = columns.as_slice().iter().all(|col| {
            let Some(f) = fields.get(col.field_index) else { return false };
            let Some(end) = f.offset.checked_add(f.size) else { return false };
            if f.size == 0 { return true }
            if f.offset < previous_end { return false }
            previous_end = end;
            true
        });
    }

    // Alignment-descending order packs the single slab with zero inter-column alignment padding.
    columns
        .as_mut_slice()
        .sort_unstable_by(|a, b| b.align.cmp(&a.align).then_with(|| a.field_index.cmp(&b.field_index)));

    Ok(SoaColumnPlan { columns, dense_row_bytes, bit_columns, max_align, layout_valid })
}

// Invariance prevents subtyping from changing the row or value type after
// the TypeId check. A witness stores no row or field value.
fn field_index<T: SoaRow>(name: &str) -> Option<usize> {
    T::LAYOUT.fields().iter().position(|meta| meta.name == name)
}

/// Proof that a column holds a contiguous sequence of `V` values.
pub struct SoaField<T: SoaRow, V: 'static> {
    index: usize,
    _types: PhantomData<fn(T, V) -> (T, V)>,
}

impl<T: SoaRow, V: 'static> SoaField<T, V> {
    pub fn by_name(name: &str) -> Option<Self> {
        Self::by_index(field_index::<T>(name)?)
    }

    pub fn by_index(index: usize) -> Option<Self> {
        let meta = T::LAYOUT.fields().get(index)?;
        (meta.storage() != SoaColumnStorage::BitPacked1
            && meta.type_id() == TypeId::of::<V>()
            && meta.size == size_of::<V>()
            && meta.align == align_of::<V>())
            .then_some(Self { index, _types: PhantomData })
    }
}

/// Proof that a column holds bit-packed booleans.
pub struct SoaBitField<T: SoaRow> {
    index: usize,
    _row: PhantomData<fn(T) -> T>,
}

impl<T: SoaRow> SoaBitField<T> {
    pub fn by_name(name: &str) -> Option<Self> {
        Self::by_index(field_index::<T>(name)?)
    }

    pub fn by_index(index: usize) -> Option<Self> {
        let meta = T::LAYOUT.fields().get(index)?;
        (meta.storage() == SoaColumnStorage::BitPacked1 && meta.type_id() == TypeId::of::<bool>())
            .then_some(Self { index, _row: PhantomData })
    }
}

impl<T: SoaRow, V: 'static> Copy for SoaField<T, V> {}
impl<T: SoaRow, V: 'static> Clone for SoaField<T, V> {
    fn clone(&self) -> Self { *self }
}
impl<T: SoaRow, V: 'static> PartialEq for SoaField<T, V> {
    fn eq(&self, other: &Self) -> bool { self.index == other.index }
}
impl<T: SoaRow, V: 'static> Eq for SoaField<T, V> {}
impl<T: SoaRow, V: 'static> fmt::Debug for SoaField<T, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("SoaField").field(&self.index).finish()
    }
}

impl<T: SoaRow> Copy for SoaBitField<T> {}
impl<T: SoaRow> Clone for SoaBitField<T> {
    fn clone(&self) -> Self { *self }
}
impl<T: SoaRow> PartialEq for SoaBitField<T> {
    fn eq(&self, other: &Self) -> bool { self.index == other.index }
}
impl<T: SoaRow> Eq for SoaBitField<T> {}
impl<T: SoaRow> fmt::Debug for SoaBitField<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("SoaBitField").field(&self.index).finish()
    }
}

fn read_bit(word: u64, row: usize) -> bool {
    word & (1u64 << (row % SOA_BIT_BLOCK)) != 0
}

fn write_bit(word: &mut u64, row: usize, value: bool) {
    let mask = 1u64 << (row % SOA_BIT_BLOCK);
    *word = if value { *word | mask } else { *word & !mask };
}

/// A shared view of one packed boolean column.
#[derive(Clone, Copy, Debug)]
pub struct SoaBitCol<'a> {
    words: &'a [u64],
    len: usize,
}

impl<'a> SoaBitCol<'a> {
    pub fn len(&self) -> usize { self.len }
    pub fn is_empty(&self) -> bool { self.len == 0 }

    /// Least significant bit first. Bits beyond the live rows are unspecified.
    pub fn words(&self) -> &'a [u64] { self.words }

    pub fn get(&self, row: usize) -> Option<bool> {
        if row >= self.len { return None }
        Some(read_bit(*self.words.get(row / SOA_BIT_BLOCK)?, row))
    }

    pub fn count_ones(&self) -> usize {
        let Some((&last, full)) = self.words.split_last() else { return 0 };
        let tail = self.len % SOA_BIT_BLOCK;
        let mask = if tail == 0 { u64::MAX } else { (1u64 << tail) - 1 };
        full.iter().map(|word| blaze_int::idx(word.count_ones())).sum::<usize>()
            + blaze_int::idx((last & mask).count_ones())
    }

    pub fn iter(&self) -> impl Iterator<Item = bool> + 'a {
        self.words.iter()
            .flat_map(|&word| (0..SOA_BIT_BLOCK).map(move |bit| read_bit(word, bit)))
            .take(self.len)
    }
}

/// An exclusive view of one packed boolean column.
#[derive(Debug)]
pub struct SoaBitColMut<'a> {
    words: &'a mut [u64],
    len: usize,
}

impl SoaBitColMut<'_> {
    fn shared(&self) -> SoaBitCol<'_> {
        SoaBitCol { words: self.words, len: self.len }
    }

    pub fn len(&self) -> usize { self.len }
    pub fn is_empty(&self) -> bool { self.len == 0 }
    pub fn words(&self) -> &[u64] { self.words }
    pub fn get(&self, row: usize) -> Option<bool> { self.shared().get(row) }
    pub fn count_ones(&self) -> usize { self.shared().count_ones() }

    /// Returns false without changing the column if the row is out of bounds.
    pub fn set(&mut self, row: usize, value: bool) -> bool {
        if row >= self.len { return false }
        let Some(word) = self.words.get_mut(row / SOA_BIT_BLOCK) else { return false };
        write_bit(word, row, value);
        true
    }
}

#[cfg(test)]
mod column_tests;

#[cfg(test)]
#[expect(unsafe_code, reason = "Test rows attest exact field types and offsets to SoaRow")]
mod tests {
    use core::mem::{align_of, offset_of, size_of, size_of_val};
    use core::sync::atomic::{AtomicUsize, Ordering::Relaxed};

    use blaze_own::cap::SoaSlab;
    use blaze_own::soa::bit_words_for;
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::{DropWith as _, Erased, Inline, LinearGuard};

    use super::{
        Soa, SoaBitField, SoaColumnStorage, SoaField, SoaFieldMeta, SoaLayout, SoaPushError,
        SoaRow, SoaSchema, plan_soa_columns,
    };
    use blaze_reflect::{FieldDesc, TypeTag};

    #[derive(Clone, Copy, Debug, PartialEq)]
    struct Particle {
        x: f32,
        y: f32,
        active: bool,
    }

    // SAFETY: exact declaration order, offsets and types, with only active packed.
    unsafe impl SoaRow for Particle {
        const LAYOUT: SoaSchema = {
            const LAYOUT: SoaLayout<3> = SoaLayout::new::<Particle>([
                SoaFieldMeta::of::<f32>("x", 0, offset_of!(Particle, x), TypeTag::F32),
                SoaFieldMeta::of::<f32>("y", 1, offset_of!(Particle, y), TypeTag::F32),
                SoaFieldMeta::of::<bool>("active", 2, offset_of!(Particle, active), TypeTag::Bool),
            ]);
            LAYOUT.as_schema()
        };
    }

    #[cfg(target_pointer_width = "64")]
    const _: () = {
        assert!(size_of::<Soa<Particle>>() == 2 * size_of::<usize>());
        assert!(size_of::<Option<Soa<Particle>>>() == 2 * size_of::<usize>());
    };

    #[test]
    fn contiguous_columns_survive_growth_across_bit_blocks() -> Result<(), &'static str> {
        #[cfg(target_pointer_width = "64")]
        assert_eq!(size_of::<Soa<Particle>>(), 2 * size_of::<usize>());
        assert_eq!(size_of::<Soa<Particle>>(), size_of::<SoaSlab>());
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let handle = erased.handle();
        let mut rows = LinearGuard::new(
            with alloc = handle { Soa::<Particle>::try_with_capacity(1) }
                .map_err(|_| "initial block")?,
            |rows| rows.drop_with(handle),
        );
        assert_eq!(rows.capacity(), 1);
        assert_eq!(rows.slab_bytes(), 16);
        assert_eq!(counting.live_bytes(), 16);
        for i in 0u16..130 {
            let row = Particle { x: f32::from(i), y: -f32::from(i), active: i % 3 == 0 };
            let id = with alloc = handle { rows.try_push(row) }.map_err(|_| "growth")?;
            assert_eq!(rows.get_row_copy(id), Some(row));
        }
        // Only two bits in the third word are live during relocation.
        let old_base = rows.slab.base();
        let old_cap = rows.capacity();
        let additional = old_cap - rows.len() + 1;
        with alloc = handle { rows.try_reserve(additional) }.map_err(|_| "partial block growth")?;
        assert_ne!(rows.slab.base(), old_base);
        assert!(rows.capacity() > old_cap);
        let reserved = (rows.slab.base(), rows.capacity(), counting.allocations());
        let overflow = with alloc = handle { rows.try_reserve(usize::MAX) };
        assert!(matches!(overflow, Err(blaze_own::AllocFailure::CapacityOverflow { .. })));
        assert_eq!((rows.slab.base(), rows.capacity(), counting.allocations()), reserved);
        assert_eq!(rows.len(), 130);
        assert_eq!(counting.live(), 1);
        assert_eq!(counting.live_bytes(), rows.slab_bytes());
        assert_eq!(rows.slab.len(), 130);
        let base = rows.slab.base().as_ptr().cast_const();
        let cap = rows.capacity();
        let bit_bytes = bit_words_for(cap) * size_of::<u64>();
        assert_eq!(rows.slab_bytes(), bit_bytes + 2 * cap * size_of::<f32>());
        let xs = rows.try_col_slice::<f32>("x").ok_or("x")?;
        let ys = rows.try_col_slice::<f32>("y").ok_or("y")?;
        let flags = rows.try_bit_col("active").ok_or("active")?;
        let float_bytes = cap * size_of::<f32>();
        let (x_offset, flag_offset) = if align_of::<u64>() > align_of::<f32>() {
            (bit_bytes, 0)
        } else {
            (0, 2 * float_bytes)
        };
        for (index, ptr, align, expected) in [
            (0, xs.as_ptr().cast::<u8>(), align_of::<f32>(), x_offset),
            (1, ys.as_ptr().cast::<u8>(), align_of::<f32>(), x_offset + float_bytes),
            (2, flags.words().as_ptr().cast::<u8>(), align_of::<u64>(), flag_offset),
        ] {
            assert_eq!(expected % align, 0);
            assert_eq!(ptr, base.wrapping_add(expected));
            assert_eq!(Particle::LAYOUT.column_offset(index, cap), Some(expected));
        }
        let [first, second, ..] = xs else { return Err("missing x samples") };
        assert!(core::ptr::eq(
            core::ptr::from_ref(first).wrapping_add(1),
            core::ptr::from_ref(second),
        ));
        assert_ne!(size_of::<f32>(), size_of::<Particle>());
        assert!(xs.iter().copied().eq((0u16..130).map(f32::from)));
        assert!(ys.iter().copied().eq((0u16..130).map(|i| -f32::from(i))));
        assert_eq!(flags.words().len(), 3);
        assert_eq!(size_of_val(flags.words()), 24);
        assert!(flags.iter().eq((0..130).map(|i| i % 3 == 0)));
        assert_eq!(flags.count_ones(), 44);
        assert_eq!(flags.get(130), None);
        assert!(rows.try_col_slice::<bool>("active").is_none());
        assert!(rows.try_col_slice::<u32>("x").is_none());
        assert!(rows.try_bit_col("x").is_none());
        assert!(SoaBitField::<Particle>::by_index(3).is_none());

        let mut bits = rows.try_bit_col_mut("active").ok_or("active")?;
        assert!(bits.set(64, true));
        assert!(!bits.set(130, true));
        assert_eq!(bits.get(64), Some(true));
        assert_eq!(bits.count_ones(), 45);
        assert_eq!(rows.pop(), Some(Particle { x: 129.0, y: -129.0, active: true }));
        // Relocation must mask the retired true bit at row 129.
        assert_eq!(rows.try_bit_col("active").ok_or("active")?.count_ones(), 44);
        let old_base = rows.slab.base();
        let additional = rows.capacity() - rows.len() + 1;
        with alloc = handle { rows.try_reserve(additional) }.map_err(|_| "mask retired bit")?;
        assert_ne!(rows.slab.base(), old_base);
        assert_eq!(rows.try_bit_col("active").ok_or("active")?.words().last(), Some(&0));
        assert_eq!(rows.remove_swap(64), Some(Particle { x: 64.0, y: -64.0, active: true }));
        assert_eq!(rows.get_copy(64), Some(Particle { x: 128.0, y: -128.0, active: false }));
        assert_eq!(rows.slab.len(), 128);
        assert_eq!(rows.try_bit_col("active").ok_or("active")?.words().len(), 2);
        let next = Particle { x: 9.0, y: 7.0, active: false };
        // Leave a set bit above the first slot of the word we will re-enter.
        for active in [false, true] {
            let id = with alloc = handle { rows.try_push(Particle { active, ..next }) }
                .map_err(|_| "seed retired word")?;
            assert_eq!(rows.get_row_copy(id).map(|row| row.active), Some(active));
        }
        rows.truncate(128);
        let id = with alloc = handle { rows.try_push(next) }.map_err(|_| "reuse block")?;
        assert_eq!(rows.try_bit_col("active").ok_or("active")?.words().last(), Some(&0));
        assert_eq!(rows.remove_swap_row(id), Some(next));

        let x = SoaField::<Particle, f32>::by_name("x").ok_or("x")?;
        let y = SoaField::<Particle, f32>::by_index(1).ok_or("y")?;
        assert!(rows.disjoint_col_slices_mut(x, x).is_none());
        let (xs, ys) = rows.disjoint_col_slices_mut(x, y).ok_or("distinct columns")?;
        xs.fill(7.0);
        ys.fill(8.0);
        assert_eq!(rows.get_copy(64), Some(Particle { x: 7.0, y: 8.0, active: false }));
        LinearGuard::dismiss(rows).drop_with(handle);
        counting.assert_empty();
        Ok(())
    }

    #[repr(C, packed)]
    #[derive(Clone, Copy)]
    struct PackedRow {
        flag: bool,
        word: u32,
        byte: u8,
    }

    // SAFETY: each field has its exact type and packed source offset, in declaration order.
    unsafe impl SoaRow for PackedRow {
        const LAYOUT: SoaSchema = {
            const LAYOUT: SoaLayout<3> = SoaLayout::new::<PackedRow>([
                SoaFieldMeta::of::<bool>("flag", 0, offset_of!(PackedRow, flag), TypeTag::Bool),
                SoaFieldMeta::of::<u32>("word", 1, offset_of!(PackedRow, word), TypeTag::U32),
                SoaFieldMeta::of::<u8>("byte", 2, offset_of!(PackedRow, byte), TypeTag::U8),
            ]);
            LAYOUT.as_schema()
        };
    }

    #[test]
    fn fold_where_visits_only_live_matches_in_row_order() -> Result<(), &'static str> {
        let inline = Inline::<4096>::new();
        let erased = Erased::new(&inline);
        let handle = erased.handle();
        let mut rows = LinearGuard::new(
            with alloc = handle { Soa::<PackedRow>::try_with_capacity(256) }
                .map_err(|_| "reserve packed rows")?,
            |rows| rows.drop_with(handle),
        );
        let flag = SoaBitField::<PackedRow>::by_name("flag").ok_or("flag")?;
        let field = SoaField::<PackedRow, u32>::by_name("word").ok_or("word")?;
        let step = |acc: u32, &value: &u32| acc.rotate_left(3) ^ value;
        assert_eq!(rows.fold_where(flag, field, 7, step), 7);
        for word in 0..256 {
            let selected = word == 0 || word == 63 || word >= 128;
            let row = PackedRow { flag: selected, word, byte: 0 };
            let _id = with alloc = handle { rows.try_push(row) }.map_err(|_| "push packed row")?;
        }
        for len in [256, 195, 192, 128, 64, 63, 1, 0] {
            rows.truncate(len);
            let expected = rows.bit_col(flag).iter().zip(rows.col_slice(field))
                .filter_map(|(selected, value)| selected.then_some(value))
                .fold(7, step);
            assert_eq!(rows.fold_where(flag, field, 7, step), expected);
        }
        LinearGuard::dismiss(rows).drop_with(handle);
        Ok(())
    }

    #[test]
    fn packed_rows_round_trip_through_aligned_columns() -> Result<(), &'static str> {
        assert_eq!(offset_of!(PackedRow, word), 1);
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let handle = erased.handle();
        let mut rows = LinearGuard::new(Soa::<PackedRow>::new(), |rows| rows.drop_with(handle));
        let expected = [(true, 0x1234_5678, 7), (false, 0x89ab_cdef, 9)];
        for (flag, word, byte) in expected {
            let row = PackedRow { flag, word, byte };
            let id = with alloc = handle { rows.try_push(row) }.map_err(|_| "push packed row")?;
            let got = rows.get_row_copy(id).ok_or("packed row")?;
            assert_eq!((got.flag, got.word, got.byte), (flag, word, byte));
        }
        let words = rows.try_col_slice::<u32>("word").ok_or("word")?;
        assert_eq!(words.as_ptr().cast::<u8>().align_offset(align_of::<u32>()), 0);
        assert_eq!(words, &[0x1234_5678, 0x89ab_cdef]);
        assert_eq!(rows.try_col_slice::<u8>("byte").ok_or("byte")?, &[7, 9]);
        assert!(rows.try_bit_col("flag").ok_or("flag")?.iter().eq([true, false]));
        for fields in expected.into_iter().rev() {
            let got = rows.pop().ok_or("pop packed row")?;
            assert_eq!((got.flag, got.word, got.byte), fields);
        }
        LinearGuard::dismiss(rows).drop_with(handle);
        counting.assert_empty();
        Ok(())
    }

    struct Mixed {
        byte: u8,
        wide: u64,
        half: u16,
        flag: bool,
        word: u32,
        marker: (),
    }

    // SAFETY: every field, including the zero-sized marker, appears once at its own offset.
    unsafe impl SoaRow for Mixed {
        const LAYOUT: SoaSchema = {
            const LAYOUT: SoaLayout<6> = SoaLayout::new::<Mixed>([
                SoaFieldMeta::of::<u8>("byte", 0, offset_of!(Mixed, byte), TypeTag::U8),
                SoaFieldMeta::of::<u64>("wide", 1, offset_of!(Mixed, wide), TypeTag::U64),
                SoaFieldMeta::of::<u16>("half", 2, offset_of!(Mixed, half), TypeTag::U16),
                SoaFieldMeta::of::<bool>("flag", 3, offset_of!(Mixed, flag), TypeTag::Bool),
                SoaFieldMeta::of::<u32>("word", 4, offset_of!(Mixed, word), TypeTag::U32),
                SoaFieldMeta::of::<()>("marker", 5, offset_of!(Mixed, marker), TypeTag::Tuple),
            ]);
            LAYOUT.as_schema()
        };
    }

    #[test]
    fn exact_offsets_in_alignment_order() -> Result<(), &'static str> {
        let inline = Inline::<4096>::new();
        let erased = Erased::new(&inline);
        let handle = erased.handle();
        let mut rows = LinearGuard::new(
            with alloc = handle { Soa::<Mixed>::try_with_capacity(65) }
                .map_err(|_| "reserve 65 rows")?,
            |rows| rows.drop_with(handle),
        );
        let row = Mixed { byte: 1, wide: 2, half: 3, flag: true, word: 4, marker: () };
        let pushed = with alloc = handle { rows.try_push(row) };
        assert!(pushed.is_ok());
        assert_eq!(rows.capacity(), 65);
        assert_eq!(rows.slab_bytes(), 65 * 15 + 16);
        assert_eq!(Mixed::LAYOUT.slab_bytes_for(65), Some(rows.slab_bytes()));
        let base = rows.slab.base().as_ptr().cast_const();
        let wide = rows.try_col_slice::<u64>("wide").ok_or("wide")?;
        let flags = rows.try_bit_col("flag").ok_or("flag")?;
        let word = rows.try_col_slice::<u32>("word").ok_or("word")?;
        let half = rows.try_col_slice::<u16>("half").ok_or("half")?;
        let byte = rows.try_col_slice::<u8>("byte").ok_or("byte")?;
        let marker = rows.try_col_slice::<()>("marker").ok_or("marker")?;
        assert_eq!(marker, &[()]);
        assert_eq!(size_of_val(marker), 0);
        for (index, ptr, align, expected) in [
            (1, wide.as_ptr().cast::<u8>(), align_of::<u64>(), 0),
            (3, flags.words().as_ptr().cast::<u8>(), align_of::<u64>(), 520),
            (4, word.as_ptr().cast::<u8>(), align_of::<u32>(), 536),
            (2, half.as_ptr().cast::<u8>(), align_of::<u16>(), 796),
            (0, byte.as_ptr(), align_of::<u8>(), 926),
        ] {
            assert_eq!(expected % align, 0);
            assert_eq!(ptr, base.wrapping_add(expected));
            assert_eq!(Mixed::LAYOUT.column_offset(index, 65), Some(expected));
        }
        with alloc = handle { LinearGuard::dismiss(rows).free() };
        Ok(())
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct Flags {
        a: bool,
        b: bool,
    }

    // SAFETY: the two bool fields are listed once each at their actual offsets.
    unsafe impl SoaRow for Flags {
        const LAYOUT: SoaSchema = {
            const FLAGS: SoaLayout<2> = SoaLayout::new::<Flags>([
                SoaFieldMeta::of::<bool>("a", 0, offset_of!(Flags, a), TypeTag::Bool),
                SoaFieldMeta::of::<bool>("b", 1, offset_of!(Flags, b), TypeTag::Bool),
            ]);
            FLAGS.as_schema()
        };
    }

    #[test]
    fn bit_packed_only_rows_grow_swap_remove_and_free_cleanly() -> Result<(), &'static str> {
        #[cfg(target_pointer_width = "64")]
        assert_eq!(size_of::<Soa<Flags>>(), 2 * size_of::<usize>());
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let handle = erased.handle();
        let empty = Soa::<Flags>::new();
        assert_eq!(empty.capacity(), 0);
        assert_eq!(empty.slab_bytes(), 0);
        assert_eq!(counting.allocations(), 0);
        empty.drop_with(handle);

        let mut rows = LinearGuard::new(
            with alloc = handle { Soa::<Flags>::try_with_capacity(1) }
                .map_err(|_| "reserve flags")?,
            |rows| rows.drop_with(handle),
        );
        assert_eq!(rows.capacity(), 1);
        assert_eq!(rows.slab_bytes(), 16);
        assert_eq!(counting.live_bytes(), 16);
        for i in 0..130 {
            let row = Flags { a: i % 2 == 0, b: i % 3 == 0 };
            let id = with alloc = handle { rows.try_push(row) }.map_err(|_| "push flags")?;
            assert_eq!(rows.get_row_copy(id), Some(row));
        }
        let old_base = rows.slab.base();
        let additional = rows.capacity() - rows.len() + 1;
        with alloc = handle { rows.try_reserve(additional) }.map_err(|_| "relocate flags")?;
        assert_ne!(rows.slab.base(), old_base);
        assert_eq!(rows.slab.len(), 130);
        assert_eq!(rows.slab_bytes(), bit_words_for(rows.capacity()) * 2 * size_of::<u64>());
        assert_eq!(counting.live_bytes(), rows.slab_bytes());
        let a = rows.try_bit_col("a").ok_or("a")?;
        let b = rows.try_bit_col("b").ok_or("b")?;
        assert_eq!((a.words().len(), b.words().len()), (3, 3));
        assert!(a.iter().eq((0..130).map(|i| i % 2 == 0)));
        assert!(b.iter().eq((0..130).map(|i| i % 3 == 0)));
        assert_eq!((a.count_ones(), b.count_ones()), (65, 44));
        assert_eq!(rows.pop(), Some(Flags { a: false, b: true }));
        assert_eq!(rows.remove_swap(63), Some(Flags { a: false, b: true }));
        assert_eq!(rows.get_copy(63), Some(Flags { a: true, b: false }));
        assert_eq!(rows.len(), 128);
        rows.truncate(65);
        assert_eq!(rows.len(), 65);
        assert_eq!(rows.try_bit_col("a").ok_or("a")?.count_ones(), 34);
        assert_eq!(rows.try_bit_col("b").ok_or("b")?.count_ones(), 21);
        rows.clear();
        assert!(rows.is_empty());
        assert!(rows.try_bit_col("b").ok_or("b")?.words().is_empty());
        let next = Flags { a: false, b: true };
        let id = with alloc = handle { rows.try_push(next) }.map_err(|_| "reuse flags")?;
        assert_eq!(rows.get_row_copy(id), Some(next));
        assert_eq!(rows.try_bit_col("a").ok_or("a")?.words(), &[0]);
        assert_eq!(rows.try_bit_col("b").ok_or("b")?.words(), &[1]);
        LinearGuard::dismiss(rows).drop_with(handle);
        counting.assert_empty();
        Ok(())
    }

    static ZST_DROPS: AtomicUsize = AtomicUsize::new(0);

    struct Marker {
        unit: (),
    }

    impl Drop for Marker {
        fn drop(&mut self) { ZST_DROPS.fetch_add(1, Relaxed); }
    }

    // SAFETY: the sole field is exactly the unit value at this offset.
    unsafe impl SoaRow for Marker {
        const LAYOUT: SoaSchema = {
            const LAYOUT: SoaLayout<1> = SoaLayout::new::<Marker>([
                SoaFieldMeta::of::<()>("unit", 0, offset_of!(Marker, unit), TypeTag::Tuple),
            ]);
            LAYOUT.as_schema()
        };
    }

    #[test]
    fn zero_sized_rows_own_drops_without_allocating() -> Result<(), &'static str> {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let handle = erased.handle();
        let mut rows = LinearGuard::new(Soa::new(), |rows| rows.drop_with(handle));
        for _ in 0..130 {
            let result = with alloc = handle { rows.try_push(Marker { unit: () }) };
            assert!(result.is_ok());
        }
        assert_eq!(rows.try_col_slice::<()>("unit").ok_or("unit")?.len(), 130);
        assert_eq!(rows.slab_bytes(), 0);
        rows.truncate(3);
        assert_eq!(ZST_DROPS.load(Relaxed), 127);
        LinearGuard::dismiss(rows).drop_with(handle);
        assert_eq!(ZST_DROPS.load(Relaxed), 130);
        assert_eq!(counting.allocations(), 0);
        counting.assert_empty();
        Ok(())
    }

    static DROPPED: AtomicUsize = AtomicUsize::new(0);

    struct Tracked {
        id: u8,
    }

    impl Drop for Tracked {
        fn drop(&mut self) {
            let bit = 1usize << self.id;
            assert_eq!(DROPPED.fetch_or(bit, Relaxed) & bit, 0, "duplicate drop");
            assert_ne!(self.id, 12, "planted row panic");
        }
    }

    // SAFETY: id is the entire row and is stored as u8.
    unsafe impl SoaRow for Tracked {
        const LAYOUT: SoaSchema = {
            const LAYOUT: SoaLayout<1> = SoaLayout::new::<Tracked>([
                SoaFieldMeta::of::<u8>("id", 0, offset_of!(Tracked, id), TypeTag::U8),
            ]);
            LAYOUT.as_schema()
        };
    }

    #[test]
    fn moves_drop_exactly_once_and_cleanup_survives_unwind() -> Result<(), &'static str> {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let handle = erased.handle();
        let mut rows = LinearGuard::new(
            with alloc = handle { Soa::<Tracked>::try_with_capacity(7) }
                .map_err(|_| "reserve ids")?,
            |rows| rows.drop_with(handle),
        );
        assert_eq!(rows.capacity(), 7);
        for id in 0..7 {
            let result = with alloc = handle { rows.try_push(Tracked { id }) };
            assert!(result.is_ok());
        }
        assert_eq!(rows.slab.len(), 7);
        let popped = rows.pop().ok_or("pop")?;
        let removed = rows.remove_swap(1).ok_or("swap")?;
        let replaced = rows.replace(1, Tracked { id: 7 }).map_err(|_| "replace")?;
        assert_eq!((popped.id, removed.id, replaced.id), (6, 1, 5));
        assert_eq!(DROPPED.load(Relaxed), 0);
        drop((popped, removed, replaced));
        assert_eq!(DROPPED.load(Relaxed), 0b0110_0010);
        rows.truncate(2);
        assert_eq!(DROPPED.load(Relaxed), 0b0111_1110);
        rows.clear();
        assert_eq!(DROPPED.load(Relaxed), 0xff);
        let result = with alloc = handle { rows.try_push(Tracked { id: 8 }) };
        assert!(result.is_ok());
        LinearGuard::dismiss(rows).drop_with(handle);
        assert_eq!(DROPPED.load(Relaxed), 0x1ff);
        counting.assert_empty();

        let inline = Inline::<128>::new();
        let bump = Erased::new(&inline);
        let mut rows = Soa::new();
        for id in 9..11 {
            let result = with alloc = bump.handle() { rows.try_push(Tracked { id }) };
            assert!(result.is_ok());
        }
        rows.drop_with(bump.bump());
        assert_eq!(DROPPED.load(Relaxed), 0x7ff);
        assert!(inline.used() > 0);

        #[cfg(panic = "unwind")]
        {
            let mut rows = Soa::new();
            for id in 11..14 {
                let result = with alloc = handle { rows.try_push(Tracked { id }) };
                assert!(result.is_ok());
            }
            let result = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
                rows.drop_with(handle);
            }));
            assert!(result.is_err());
            assert_eq!(DROPPED.load(Relaxed), 0x3fff);
            counting.assert_empty();
        }
        Ok(())
    }

    #[test]
    fn refused_growth_returns_row_and_preserves_previous_block() -> Result<(), &'static str> {
        // One 520-byte block plus alignment slack, with no room for another.
        let inline = Inline::<528>::new();
        let counting = Counting::new(&inline);
        let erased = Erased::new(&counting);
        let handle = erased.handle();
        let mut rows = LinearGuard::new(
            with alloc = handle { Soa::<Particle>::try_with_capacity(64) }
                .map_err(|_| "first block")?,
            |rows| rows.drop_with(handle),
        );
        let first = Particle { x: 5.0, y: 6.0, active: true };
        for _ in 0..64 {
            let result = with alloc = handle { rows.try_push(first) };
            assert!(result.is_ok());
        }
        let rejected = Particle { x: 7.0, y: 8.0, active: false };
        let result = with alloc = handle { rows.try_push(rejected) };
        let Err(SoaPushError::Alloc { value, .. }) = result else { return Err("expected OOM") };
        assert_eq!(value, rejected);
        assert_eq!((rows.len(), rows.capacity()), (64, 64));
        assert!(rows.ids().all(|id| rows.get_row_copy(id) == Some(first)));
        LinearGuard::dismiss(rows).drop_with(handle);
        counting.assert_empty();
        Ok(())
    }

    #[test]
    fn soa_column_plan_rejects_invalid_source_fields_even_at_zero_capacity() -> Result<(), &'static str> {
        let scratch = Inline::<4096>::new();
        let erased = Erased::new(&scratch);
        let handle = erased.handle();
        for invalid in [
            FieldDesc::new("flag", 1, 4, 0, 1, "bool", TypeTag::Bool),
            FieldDesc::new("flag", 1, 4, 2, 1, "bool", TypeTag::Bool),
            FieldDesc::new("flag", 0, 4, 1, 1, "bool", TypeTag::Bool),
            FieldDesc::new("flag", 2, 4, 1, 1, "bool", TypeTag::Bool),
            FieldDesc::new("flag", 1, 3, 1, 1, "bool", TypeTag::Bool),
            FieldDesc::new("x", 1, 4, 0, 1, "u32", TypeTag::U32),
            FieldDesc::new("x", 1, 4, 8, 4, "u32", TypeTag::U32),
            FieldDesc::new("x", 1, 4, 4, 1, "u32", TypeTag::U32),
            FieldDesc::new("x", 1, 4, 4, 0, "f32", TypeTag::F32),
            FieldDesc::new("q", 1, 16, 16, 8, "f128", TypeTag::F128),
            FieldDesc::new("r", 1, 8, 0, 1, "&u8", TypeTag::Ref),
            FieldDesc::new("p", 1, 8, 1, 1, "*const u8", TypeTag::Ptr),
            FieldDesc::new("s", 1, 4, 0, 1, "str", TypeTag::Str),
            FieldDesc::new("sl", 1, 4, 0, 1, "[u8]", TypeTag::Slice),
            FieldDesc::new("f", 1, 4, 3, 1, "fn()", TypeTag::Fn),
            FieldDesc::new("flag", 1, usize::MAX, 1, 1, "bool", TypeTag::Bool),
            FieldDesc::new("flag", 1, usize::MAX - 1, 1, 1, "bool", TypeTag::Bool),
            FieldDesc::new("marker", 1, usize::MAX, 0, 1, "()", TypeTag::Tuple),
            FieldDesc::new("flag", 1, usize::MAX / 2, 1, 1, "bool", TypeTag::Bool),
        ] {
            let fields = [FieldDesc::new("id", 0, 0, 4, 4, "u32", TypeTag::U32), invalid];
            let plan = LinearGuard::new(
                with alloc = handle { plan_soa_columns(&fields) }.map_err(|_| "plan")?,
                |plan| plan.drop_with(handle),
            );
            for cap in [0, 1] {
                assert_eq!(plan.slab_bytes_for(cap), None);
                assert_eq!(plan.column_offset_in_slab(0, cap), None);
            }
            LinearGuard::dismiss(plan).drop_with(handle);
        }
        Ok(())
    }

    #[test]
    fn soa_column_plan_aligns_columns_for_packed_sources() -> Result<(), &'static str> {
        let scratch = Inline::<4096>::new();
        let erased = Erased::new(&scratch);
        let handle = erased.handle();
        // Also exercise a source ending exactly at isize::MAX without trailing padding.
        for byte_offset in [5, usize::MAX / 2 - 1] {
            let fields = [
                FieldDesc::new("flag", 0, 0, 1, 1, "bool", TypeTag::Bool),
                FieldDesc::new("word", 1, 1, 4, 4, "u32", TypeTag::U32),
                FieldDesc::new("byte", 2, byte_offset, 1, 1, "u8", TypeTag::U8),
            ];
            let plan = LinearGuard::new(
                with alloc = handle { plan_soa_columns(&fields) }.map_err(|_| "plan")?,
                |plan| plan.drop_with(handle),
            );
            let [flag, word, byte] = plan.columns() else { return Err("wrong column count") };
            assert_eq!((flag.field_index, flag.align), (0, align_of::<u64>()));
            assert_eq!(flag.storage, SoaColumnStorage::BitPacked1);
            assert_eq!((word.field_index, word.align), (1, align_of::<u32>()));
            assert_eq!(word.storage, SoaColumnStorage::Dense { elem_size: 4, elem_align: 4 });
            assert_eq!((byte.field_index, byte.align), (2, align_of::<u8>()));
            assert_eq!(byte.storage, SoaColumnStorage::Dense { elem_size: 1, elem_align: 1 });
            let cap = 65;
            assert_eq!(plan.slab_bytes_for(cap), Some(341));
            assert_eq!(plan.column_offset_in_slab(0, cap), Some(0));
            assert_eq!(plan.column_offset_in_slab(1, cap), Some(16));
            assert_eq!(plan.column_offset_in_slab(2, cap), Some(276));
            LinearGuard::dismiss(plan).drop_with(handle);
        }
        Ok(())
    }

    #[test]
    fn soa_column_plan_accepts_reflected_str_after_packed_flag() -> Result<(), &'static str> {
        let label_align = align_of::<&str>();
        let fields = [
            FieldDesc::new("flag", 0, 0, 1, 1, "bool", TypeTag::Bool),
            FieldDesc::new("label", 1, label_align, size_of::<&str>(), label_align, "&str", TypeTag::Str),
        ];
        let scratch = Inline::<4096>::new();
        let erased = Erased::new(&scratch);
        let handle = erased.handle();
        let plan = LinearGuard::new(
            with alloc = handle { plan_soa_columns(&fields) }.map_err(|_| "plan")?,
            |plan| plan.drop_with(handle),
        );
        let cap = 65;
        assert_eq!(plan.slab_bytes_for(cap), Some(16 + cap * size_of::<&str>()));
        assert_eq!(plan.column_offset_in_slab(0, cap), Some(0));
        assert_eq!(plan.column_offset_in_slab(1, cap), Some(16));
        LinearGuard::dismiss(plan).drop_with(handle);
        Ok(())
    }

    #[test]
    fn soa_column_plan_sorts_by_alignment_and_bitpacks_bools() -> Result<(), &'static str> {
        let fields = [
            FieldDesc::new("flag", 0, 0, 1, 1, "bool", TypeTag::Bool),
            FieldDesc::new("id", 1, 8, 8, align_of::<u64>(), "u64", TypeTag::U64),
            FieldDesc::new("x", 2, 16, 4, 4, "f32", TypeTag::F32),
            FieldDesc::new("marker", 3, 20, 0, 1, "()", TypeTag::Tuple),
        ];
        let scratch = Inline::<4096>::new();
        let erased = Erased::new(&scratch);
        let handle = erased.handle();
        let plan = LinearGuard::new(
            with alloc = handle { plan_soa_columns(&fields) }.map_err(|_| "plan")?,
            |plan| plan.drop_with(handle),
        );
        assert_eq!(plan.bit_columns(), 1);
        assert_eq!(plan.dense_row_bytes(), 12);
        assert_eq!(plan.max_align(), align_of::<u64>());
        let [flag, id, x, marker] = plan.columns() else { return Err("wrong column count") };
        assert_eq!(flag.field_name, "flag");
        assert_eq!(flag.storage, SoaColumnStorage::BitPacked1);
        assert_eq!(id.field_name, "id");
        assert_eq!(x.field_name, "x");
        assert_eq!(marker.storage, SoaColumnStorage::ZeroSized);
        assert_eq!(plan.slab_bytes_for(130), Some(24 + 130 * 12));
        assert_eq!(plan.column_offset_in_slab(1, 130), Some(24));
        assert_eq!(plan.column_offset_in_slab(2, 130), Some(24 + 130 * 8));
        LinearGuard::dismiss(plan).drop_with(handle);
        Ok(())
    }
}
