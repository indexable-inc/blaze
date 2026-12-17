//! Declaration-order source metadata and its compile-time physical layout.

use core::any::TypeId;
use core::fmt;
use core::mem::{align_of, size_of};

use blaze_own::soa::{Field, checked_slab_bytes, col_offset, slab_bytes};

use super::SoaColumnStorage;
use crate::reflect::TypeTag;

/// Rows represented by one word of each packed boolean column.
pub const SOA_BIT_BLOCK: usize = blaze_own::soa::BIT_PACK_WORD_BITS;

/// One field of the source row with a deferred type identity.
#[derive(Clone, Copy)]
pub struct SoaFieldMeta {
    pub name: &'static str,
    pub index: usize,
    pub src_offset: usize,
    pub size: usize,
    pub align: usize,
    pub type_tag: TypeTag,
    type_id: fn() -> TypeId,
}

impl SoaFieldMeta {
    pub const fn of<F: 'static>(
        name: &'static str,
        index: usize,
        src_offset: usize,
        type_tag: TypeTag,
    ) -> Self {
        Self {
            name,
            index,
            src_offset,
            size: size_of::<F>(),
            align: align_of::<F>(),
            type_tag,
            type_id: TypeId::of::<F>,
        }
    }

    pub fn type_id(&self) -> TypeId {
        (self.type_id)()
    }

    pub const fn storage(&self) -> SoaColumnStorage {
        SoaColumnStorage::classify(self.size, self.align, self.type_tag)
    }

    pub const fn physical_align(&self) -> usize {
        self.storage().slab_field(self.align).align
    }
}

// Function addresses can differ across codegen units for the same type.
impl PartialEq for SoaFieldMeta {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
            && self.index == other.index
            && self.src_offset == other.src_offset
            && self.size == other.size
            && self.align == other.align
            && self.type_tag == other.type_tag
            && self.type_id() == other.type_id()
    }
}

impl Eq for SoaFieldMeta {}

impl fmt::Debug for SoaFieldMeta {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SoaFieldMeta")
            .field("name", &self.name)
            .field("index", &self.index)
            .field("src_offset", &self.src_offset)
            .field("size", &self.size)
            .field("align", &self.align)
            .field("type_tag", &self.type_tag.as_str())
            .field("type_id", &self.type_id())
            .finish()
    }
}

/// Static backing for a schema. The source and slab descriptors always share an index.
pub struct SoaLayout<const N: usize> {
    fields: [SoaFieldMeta; N],
    slab_fields: [Field; N],
    has_bit_columns: bool,
}

impl<const N: usize> SoaLayout<N> {
    /// Validates the byte ranges and derives slab fields. The row implementation
    /// must additionally attest to the actual field types and completeness.
    pub const fn new<T>(fields: [SoaFieldMeta; N]) -> Self {
        let mut has_bit_columns = false;
        let mut slab_fields = [Field::new(0, 1); N];
        let mut i = 0;
        while i < N {
            let f = fields[i];
            assert!(f.index == i);
            assert!(f.align.is_power_of_two());
            assert!(f.size % f.align == 0);
            let Some(end) = f.src_offset.checked_add(f.size) else {
                panic!("SoA field end overflow");
            };
            assert!(end <= size_of::<T>());
            if f.size != 0 {
                let mut j = 0;
                while j < i {
                    let prev = fields[j];
                    // Earlier fields have already passed the checked end calculation.
                    assert!(
                        prev.size == 0
                            || prev.src_offset + prev.size <= f.src_offset
                            || end <= prev.src_offset,
                        "overlapping SoA fields"
                    );
                    j += 1;
                }
            }
            if matches!(f.type_tag, TypeTag::Bool) {
                assert!(f.size == 1 && f.align == 1);
                has_bit_columns = true;
            }
            slab_fields[i] = f.storage().slab_field(f.align);
            i += 1;
        }
        assert!(checked_slab_bytes(&slab_fields, 1).is_some());
        Self { fields, slab_fields, has_bit_columns }
    }

    pub const fn has_bit_columns(&self) -> bool {
        self.has_bit_columns
    }

    pub const fn as_schema(&'static self) -> SoaSchema {
        SoaSchema {
            fields: &self.fields,
            slab_fields: &self.slab_fields,
            has_bit_columns: self.has_bit_columns(),
        }
    }
}

/// A validated layout with the number of fields erased from its type.
#[derive(Clone, Copy, Debug)]
pub struct SoaSchema {
    fields: &'static [SoaFieldMeta],
    slab_fields: &'static [Field],
    has_bit_columns: bool,
}

impl SoaSchema {
    pub const fn fields(self) -> &'static [SoaFieldMeta] {
        self.fields
    }

    pub const fn slab_fields(self) -> &'static [Field] {
        self.slab_fields
    }

    pub const fn has_bit_columns(self) -> bool {
        self.has_bit_columns
    }

    /// Zero for empty or all-ZST slabs, `None` for an unrepresentable layout.
    pub const fn slab_bytes_for(self, row_cap: usize) -> Option<usize> {
        slab_bytes(self.slab_fields, row_cap)
    }

    /// Physical byte offset for a declaration index and logical row capacity.
    pub const fn column_offset(self, field_index: usize, row_cap: usize) -> Option<usize> {
        col_offset(self.slab_fields, row_cap, field_index)
    }
}
