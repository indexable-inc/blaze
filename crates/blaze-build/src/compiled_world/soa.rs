//! A directory of LE u32 row counts followed by packed columns in directory order.
//! Byte offsets are relative to the payload column. Edge spans count rows, not bytes.
//! Names and heads are item-indexed prefixes. AIR is a function-indexed prefix of
//! checked bodies. This also represents a world stopped at any earlier stage.

use core::alloc::Allocator;
use core::marker::PhantomData;

use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, DropWith, Erased, LinearGuard, replace_linear};
use blaze_typeck::ItemKey;

use super::{
    FRAME_LEN, LocalItemIdx, ShardPhase, WorldAdtId, WorldConstId, WorldFnId, WorldFormatError,
    WorldItemId, WorldOpaqueId, WorldResult, key_hash, open_frame, seal_frame, split_field,
};
use WorldFormatError::{Invalid, Overflow};
use crate::guarded::scratch;
use crate::u32_to_usize;

const TAG: [u8; 8] = *b"BZWRLD01";
const EMPTY: u32 = u32::MAX;

/// A borrowed fixed-stride column. Only the requested row is decoded.
#[derive(Clone, Copy, Debug)]
pub struct TableView<'a, T> {
    bytes: &'a [u8],
    marker: PhantomData<T>,
}

#[doc(hidden)]
pub mod wire {
    pub trait Wire: Copy {
        const NAME: &'static str;
        const WIDTH: usize;
        fn read(bytes: &[u8]) -> Option<Self>;
        /// Emit exactly WIDTH packed bytes in field order.
        fn write(self, emit: impl FnMut(&[u8]));
    }
}
use wire::Wire;

// A single field list determines both codecs and the stride. The compiler's
// alignment, tail padding and field order never enter the wire representation.
macro_rules! row {
    ($name:ident { $($field:ident: $ty:ty),+ $(,)? }) => {
        #[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
        pub struct $name {
            $(pub $field: $ty,)+
        }

        impl Wire for $name {
            const NAME: &'static str = stringify!($name);
            const WIDTH: usize = 0 $(+ size_of::<$ty>())+;

            fn read(bytes: &[u8]) -> Option<Self> {
                $(
                    let (field, bytes) = split_field::<{ size_of::<$ty>() }>(bytes)?;
                    let $field = <$ty>::from_le_bytes(*field);
                )+
                if !bytes.is_empty() {
                    return None;
                }
                Some(Self { $($field,)+ })
            }

            fn write(self, mut emit: impl FnMut(&[u8])) {
                $(emit(&self.$field.to_le_bytes());)+
            }
        }
    };
}

row!(OutlineRow {
    item_key: u128,
    content_hash: u128,
    file_id: u32,
    parent_item: u32,
    span_start: u32,
    span_len: u32,
    kind: u16,
    flags: u16,
});
row!(NameRow {
    item_id: u32,
    module_id: u32,
    path_hash: u128,
    def_kind: u16,
    visibility: u16,
    dense_target: u32,
});
row!(HeadRow {
    item_id: u32,
    head_kind: u16,
    flags: u16,
    payload_off: u32,
    payload_len: u32,
    generics_count: u32,
    sig_hash: u128,
});
row!(AdtRow {
    item_id: u32,
    kind: u16,
    repr_flags: u16,
    field_start: u32,
    field_len: u32,
    variant_start: u32,
    variant_len: u32,
    layout_hash: u128,
});
row!(OpaqueRow { item_id: u32, owner_fn: u32, hidden_ty_off: u32, hidden_ty_len: u32, flags: u32 });
row!(ConstRow {
    item_id: u32,
    value_off: u32,
    value_len: u32,
    reloc_start: u32,
    reloc_len: u32,
    value_hash: u128,
});
row!(CheckedBodyRow {
    fn_item: u32,
    adt_start: u32,
    adt_len: u32,
    callee_start: u32,
    callee_len: u32,
    opaque_start: u32,
    opaque_len: u32,
    const_start: u32,
    const_len: u32,
    body_off: u32,
    body_len: u32,
    body_hash: u128,
});
row!(AirRow {
    fn_id: u32,
    stage_flags: u32,
    air_off: u32,
    air_len: u32,
    dep_start: u32,
    dep_len: u32,
    air_hash: u128,
});
row!(CalleeRefRow { target_fn: u32, site_expr: u32, kind: u16, flags: u16 });

// Edges have a common packed u32 representation, even for distinct ID types.
trait Edge: Copy {
    const NAME: &'static str;
    const NEW: fn(u32) -> Self;
    fn index(self) -> u32;
}

impl<T: Edge> Wire for T {
    const NAME: &'static str = <T as Edge>::NAME;
    const WIDTH: usize = size_of::<u32>();

    fn read(bytes: &[u8]) -> Option<Self> {
        let Ok(field) = bytes.try_into() else { return None };
        Some((T::NEW)(u32::from_le_bytes(field)))
    }

    fn write(self, mut emit: impl FnMut(&[u8])) {
        emit(&self.index().to_le_bytes());
    }
}

impl Edge for WorldAdtId {
    const NAME: &'static str = "WorldAdtId";
    const NEW: fn(u32) -> Self = WorldAdtId;
    fn index(self) -> u32 { self.0 }
}

impl Edge for WorldOpaqueId {
    const NAME: &'static str = "WorldOpaqueId";
    const NEW: fn(u32) -> Self = WorldOpaqueId;
    fn index(self) -> u32 { self.0 }
}

impl Edge for WorldConstId {
    const NAME: &'static str = "WorldConstId";
    const NEW: fn(u32) -> Self = WorldConstId;
    fn index(self) -> u32 { self.0 }
}

impl Edge for WorldFnId {
    const NAME: &'static str = "WorldFnId";
    const NEW: fn(u32) -> Self = WorldFnId;
    fn index(self) -> u32 { self.0 }
}

impl Edge for WorldItemId {
    const NAME: &'static str = "WorldItemId";
    const NEW: fn(u32) -> Self = WorldItemId;
    fn index(self) -> u32 { self.0 }
}

impl<'a, T: Wire> TableView<'a, T> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, marker: PhantomData }
    }

    /// Exact packed bytes, including for a function-local slice of edges.
    pub fn as_bytes(&self) -> &'a [u8] {
        self.bytes
    }

    pub fn len(&self) -> u32 {
        u32::try_from(self.bytes.len() / T::WIDTH).unwrap_or(u32::MAX)
    }

    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    fn at(&self, i: u32) -> WorldResult<T> {
        self.get(i).ok_or(Invalid(T::NAME))
    }

    pub fn get(&self, i: u32) -> Option<T> {
        let start = u32_to_usize(i).checked_mul(T::WIDTH)?;
        T::read(self.bytes.get(start..start.checked_add(T::WIDTH)?)?)
    }

    fn slice(&self, start: u32, len: u32) -> Option<Self> {
        let end = u32_to_usize(start.checked_add(len)?).checked_mul(T::WIDTH)?;
        let start = u32_to_usize(start).checked_mul(T::WIDTH)?;
        Some(Self::new(self.bytes.get(start..end)?))
    }
}

struct Column<T> {
    bytes: CapVec<u8>,
    marker: PhantomData<T>,
}

impl<T: Wire> Column<T> {
    fn new() -> Self {
        Self { bytes: CapVec::new(), marker: PhantomData }
    }

    fn view(&self) -> TableView<'_, T> {
        TableView::new(&self.bytes)
    }

    fn reserve(&mut self, len: usize, alloc: Alloc<'_>) -> WorldResult<(u32, u32)> {
        let range = span(self.bytes.len() / T::WIDTH, len, T::WIDTH, T::NAME)?;
        let additional = byte_len(len, T::WIDTH, T::NAME)?;
        with alloc = alloc { self.bytes.try_reserve(additional) }
            .map_err(WorldFormatError::Allocation)?;
        Ok(range)
    }

    fn push(&mut self, row: T, alloc: Alloc<'_>) -> WorldResult<u32> {
        let (id, _) = self.reserve(1, alloc)?;
        self.extend(core::slice::from_ref(&row), alloc);
        Ok(id)
    }

    // The caller reserves every participating column before the first write.
    fn extend(&mut self, rows: &[T], alloc: Alloc<'_>) {
        for row in rows {
            row.write(|bytes| with alloc = alloc { self.bytes.extend_from_slice(bytes) });
        }
    }
}

fn span(start: usize, len: usize, width: usize, section: &'static str) -> WorldResult<(u32, u32)> {
    let start = u32::try_from(start).map_err(|_| Overflow(section))?;
    let len = u32::try_from(len).map_err(|_| Overflow(section))?;
    let end = start.checked_add(len).ok_or(Overflow(section))?;
    byte_len(usize::try_from(end).map_err(|_| Overflow(section))?, width, section)?;
    Ok((start, len))
}

// A valid wire count can still exceed the host's maximum contiguous allocation.
fn byte_len(rows: usize, width: usize, section: &'static str) -> WorldResult<usize> {
    let bytes = rows.checked_mul(width).ok_or(Overflow(section))?;
    isize::try_from(bytes).map_err(|_| Overflow(section))?;
    Ok(bytes)
}

fn index_len(items: u32) -> WorldResult<u32> {
    items.checked_mul(2).and_then(u32::checked_next_power_of_two).ok_or(Overflow("item index"))
}

fn index_byte_len(slots: u32) -> WorldResult<usize> {
    let rows = usize::try_from(slots).map_err(|_| Overflow("item index"))?;
    byte_len(rows, WorldItemId::WIDTH, "item index")
}

fn write_index(out: &mut [u8], slots: u32, outlines: TableView<'_, OutlineRow>) -> WorldResult<()> {
    let mask = slots - 1;
    for id in 0..outlines.len() {
        let key = ItemKey(outlines.at(id)?.item_key);
        let mut slot = key_hash(key) & mask;
        loop {
            let pos = u32_to_usize(slot) * 4;
            let cell = out.get_mut(pos..pos + 4).ok_or(Invalid("item index"))?;
            let current = WorldItemId::read(cell).ok_or(Invalid("item index"))?.0;
            if current == EMPTY {
                cell.copy_from_slice(&id.to_le_bytes());
                break;
            }
            if outlines.at(current)?.item_key == key.0 {
                return Err(WorldFormatError::DuplicateItem(key));
            }
            slot = (slot + 1) & mask;
        }
    }
    Ok(())
}

struct Directory<'a> {
    counts: &'a [u8],
    data: &'a [u8],
}

impl<'a> Directory<'a> {
    fn take(&mut self, width: usize, name: &'static str) -> WorldResult<&'a [u8]> {
        let (count, rest) = split_field::<4>(self.counts).ok_or(Invalid("world directory"))?;
        self.counts = rest;
        let rows = u32::from_le_bytes(*count);
        let len = u32_to_usize(rows).checked_mul(width).ok_or(Overflow(name))?;
        if len > self.data.len() {
            return Err(Invalid(name));
        }
        let (column, rest) = self.data.split_at(len);
        self.data = rest;
        Ok(column)
    }
}

// Keep directory order, builder storage and mapped columns in lockstep.
macro_rules! columns {
    ($($field:ident: $ty:ty,)+) => {
        const DIRECTORY_LEN: usize = 4 * (2 + [$(stringify!($field)),+].len());

        /// Immutable frame and the column lengths validated at finish.
        pub struct CompiledWorldBuf<A: Allocator + Copy> {
            alloc: A,
            bytes: CapVec<u8>,
            $($field: usize,)+
            index: usize,
        }

        impl<A: Allocator + Copy> Drop for CompiledWorldBuf<A> {
            fn drop(&mut self) {
                replace_linear(&mut self.bytes, CapVec::new()).drop_with(Erased::new(self.alloc).handle());
            }
        }

        impl<A: Allocator + Copy> CompiledWorldBuf<A> {
            pub fn as_bytes(&self) -> &[u8] {
                &self.bytes
            }

            pub fn view(&self) -> CompiledWorldView<'_> {
                // Only finish_in constructs this buffer. Its private lengths partition
                // the immutable suffix exactly, without re-parsing the wire directory.
                let (_, data) = self.bytes.split_at(FRAME_LEN + DIRECTORY_LEN);
                $(let ($field, data) = data.split_at(self.$field);)+
                let (index, payload) = data.split_at(self.index);
                CompiledWorldView {
                    bytes: &self.bytes,
                    $($field: TableView::new($field),)+
                    index: TableView::new(index),
                    payload,
                }
            }
        }

        /// Append-only stage columns. Push methods assign byte offsets and edge spans.
        pub struct CompiledWorldBuilder<A: Allocator + Copy> {
            alloc: Erased<A>,
            $($field: Column<$ty>,)+
            index: CapVec<u8>,
            payload: CapVec<u8>,
        }

        impl<A: Allocator + Copy> Drop for CompiledWorldBuilder<A> {
            fn drop(&mut self) {
                for bytes in [$(&mut self.$field.bytes,)+ &mut self.index, &mut self.payload] {
                    replace_linear(bytes, CapVec::new()).drop_with(self.alloc.handle());
                }
            }
        }

        impl<A: Allocator + Copy> CompiledWorldBuilder<A> {
            pub fn new_in(alloc: A) -> Self {
                Self {
                    alloc: Erased::new(alloc),
                    $($field: Column::new(),)+
                    index: CapVec::new(),
                    payload: CapVec::new(),
                }
            }

            /// Borrow the current stage's columns directly. Only appending outlines
            /// invalidates the lookup index. No frame is packed or hashed here.
            pub fn view(&mut self) -> WorldResult<CompiledWorldView<'_, ()>> {
                self.prepare_index()?;
                let view = CompiledWorldView {
                    bytes: (),
                    $($field: self.$field.view(),)+
                    index: TableView::new(&self.index),
                    payload: &self.payload,
                };
                view.validate_rows()?;
                Ok(view)
            }

            pub fn finish_in(self, alloc: A) -> WorldResult<CompiledWorldBuf<A>> {
                let erased = Erased::new(alloc);
                let mut bytes = scratch(CapVec::new(), erased.handle());
                let index_bytes = self.pack(
                    &[$((stringify!($field), self.$field.view().len(), self.$field.bytes.as_slice()),)+],
                    &mut bytes,
                    erased.handle(),
                )?;
                drop(self);
                let contents = bytes.get(FRAME_LEN..).ok_or(Invalid("world frame"))?;
                let image = CompiledWorldView::directory(&bytes, contents)?;
                image.validate_rows()?;
                $(let $field = image.$field.as_bytes().len();)+
                seal_frame(&mut bytes, TAG)?;
                Ok(CompiledWorldBuf {
                    alloc,
                    bytes: LinearGuard::dismiss(bytes),
                    $($field,)+
                    index: index_bytes,
                })
            }
        }

        /// A validated view over framed bytes or live builder columns (`Image = ()`).
        #[derive(Clone, Copy, Debug)]
        pub struct CompiledWorldView<'a, Image = &'a [u8]> {
            bytes: Image,
            $($field: TableView<'a, $ty>,)+
            index: TableView<'a, WorldItemId>,
            payload: &'a [u8],
        }

        impl<'a> CompiledWorldView<'a> {
            fn directory(bytes: &'a [u8], contents: &'a [u8]) -> WorldResult<Self> {
                if contents.len() < DIRECTORY_LEN {
                    return Err(Invalid("world directory"));
                }
                let (counts, data) = contents.split_at(DIRECTORY_LEN);
                let mut dir = Directory { counts, data };
                let view = Self {
                    bytes,
                    $($field: TableView::new(dir.take(<$ty>::WIDTH, stringify!($field))?),)+
                    index: TableView::new(dir.take(4, "item index")?),
                    payload: dir.take(1, "payload")?,
                };
                if !dir.data.is_empty() {
                    return Err(Invalid("trailing world bytes"));
                }
                if view.index.len() != index_len(view.outlines.len())? {
                    return Err(Invalid("item index capacity"));
                }
                Ok(view)
            }
        }

        impl<'a, Image> CompiledWorldView<'a, Image> {
            $(pub fn $field(&self) -> TableView<'a, $ty> { self.$field })+
        }
    };
}

columns! {
    outlines: OutlineRow,
    names: NameRow,
    heads: HeadRow,
    adts: AdtRow,
    opaques: OpaqueRow,
    consts: ConstRow,
    checked_bodies: CheckedBodyRow,
    air_bodies: AirRow,
    fn_adt_refs: WorldAdtId,
    fn_callee_refs: CalleeRefRow,
    fn_opaque_refs: WorldOpaqueId,
    fn_const_refs: WorldConstId,
    air_dep_refs: WorldFnId,
}

impl<A: Allocator + Copy> CompiledWorldBuilder<A> {
    fn prepare_index(&mut self) -> WorldResult<()> {
        if !self.index.is_empty() {
            return Ok(());
        }
        let outlines = self.outlines.view();
        let slots = index_len(outlines.len())?;
        let len = index_byte_len(slots)?;
        with alloc = self.alloc.handle() { self.index.try_resize(len, 0xff) }
            .map_err(WorldFormatError::Allocation)?;
        if let Err(error) = write_index(&mut self.index, slots, outlines) {
            self.index.clear();
            return Err(error);
        }
        Ok(())
    }

    fn pack(
        &self,
        columns: &[(&'static str, u32, &[u8])],
        bytes: &mut CapVec<u8>,
        alloc: Alloc<'_>,
    ) -> WorldResult<usize> {
        let slots = index_len(self.outlines.view().len())?;
        let index_bytes = index_byte_len(slots)?;
        let mut total = FRAME_LEN + DIRECTORY_LEN;
        for &(name, _, column) in columns {
            total = total.checked_add(column.len()).ok_or(Overflow(name))?;
        }
        let total = total.checked_add(index_bytes)
            .and_then(|n| n.checked_add(self.payload.len())).ok_or(Overflow("world"))?;
        let payload_len = u32::try_from(self.payload.len()).map_err(|_| Overflow("payload"))?;
        with alloc = alloc {
            bytes.try_reserve_exact(byte_len(total, 1, "world")?)
                .map_err(WorldFormatError::Allocation)?;
            bytes.resize(FRAME_LEN, 0);
            for &(_, count, _) in columns {
                bytes.extend_from_slice(&count.to_le_bytes());
            }
            bytes.extend_from_slice(&slots.to_le_bytes());
            bytes.extend_from_slice(&payload_len.to_le_bytes());
            for &(_, _, column) in columns {
                bytes.extend_from_slice(column);
            }
            if self.index.is_empty() {
                let start = bytes.len();
                bytes.resize(start + index_bytes, 0xff);
                let index = bytes.get_mut(start..).ok_or(Invalid("item index"))?;
                write_index(index, slots, self.outlines.view())?;
            } else {
                bytes.extend_from_slice(&self.index);
            }
            bytes.extend_from_slice(&self.payload);
        }
        Ok(index_bytes)
    }

    fn reserve_payload(&mut self, len: usize, section: &'static str) -> WorldResult<(u32, u32)> {
        let range = span(self.payload.len(), len, 1, section)?;
        with alloc = self.alloc.handle() { self.payload.try_reserve(len) }
            .map_err(WorldFormatError::Allocation)?;
        Ok(range)
    }

    pub fn push_outline(&mut self, row: OutlineRow) -> WorldResult<WorldItemId> {
        let id = self.outlines.push(row, self.alloc.handle())?;
        self.index.clear();
        Ok(WorldItemId(id))
    }

    pub fn push_name(&mut self, row: NameRow) -> WorldResult<WorldItemId> {
        Ok(WorldItemId(self.names.push(row, self.alloc.handle())?))
    }

    pub fn push_head(&mut self, mut row: HeadRow, bytes: &[u8]) -> WorldResult<WorldItemId> {
        (row.payload_off, row.payload_len) = self.reserve_payload(bytes.len(), "head")?;
        let id = self.heads.push(row, self.alloc.handle())?;
        with alloc = self.alloc.handle() { self.payload.extend_from_slice(bytes); }
        Ok(WorldItemId(id))
    }

    pub fn push_adt(&mut self, row: AdtRow) -> WorldResult<WorldAdtId> {
        Ok(WorldAdtId(self.adts.push(row, self.alloc.handle())?))
    }

    pub fn push_opaque(&mut self, mut row: OpaqueRow, bytes: &[u8]) -> WorldResult<WorldOpaqueId> {
        (row.hidden_ty_off, row.hidden_ty_len) =
            self.reserve_payload(bytes.len(), "hidden type")?;
        let id = self.opaques.push(row, self.alloc.handle())?;
        with alloc = self.alloc.handle() { self.payload.extend_from_slice(bytes); }
        Ok(WorldOpaqueId(id))
    }

    pub fn push_const(&mut self, mut row: ConstRow, bytes: &[u8]) -> WorldResult<WorldConstId> {
        (row.value_off, row.value_len) = self.reserve_payload(bytes.len(), "const value")?;
        let id = self.consts.push(row, self.alloc.handle())?;
        with alloc = self.alloc.handle() { self.payload.extend_from_slice(bytes); }
        Ok(WorldConstId(id))
    }

    /// Check all spans before committing any bytes. Forward references resolve at finish.
    pub fn push_checked_body(
        &mut self,
        mut row: CheckedBodyRow,
        bytes: &[u8],
        adts: &[WorldAdtId],
        callees: &[CalleeRefRow],
        opaques: &[WorldOpaqueId],
        consts: &[WorldConstId],
    ) -> WorldResult<WorldFnId> {
        (row.body_off, row.body_len) = self.reserve_payload(bytes.len(), "checked body")?;
        (row.adt_start, row.adt_len) = self.fn_adt_refs.reserve(adts.len(), self.alloc.handle())?;
        (row.callee_start, row.callee_len) = self.fn_callee_refs.reserve(callees.len(), self.alloc.handle())?;
        (row.opaque_start, row.opaque_len) = self.fn_opaque_refs.reserve(opaques.len(), self.alloc.handle())?;
        (row.const_start, row.const_len) = self.fn_const_refs.reserve(consts.len(), self.alloc.handle())?;
        let id = self.checked_bodies.push(row, self.alloc.handle())?;
        with alloc = self.alloc.handle() { self.payload.extend_from_slice(bytes); }
        self.fn_adt_refs.extend(adts, self.alloc.handle());
        self.fn_callee_refs.extend(callees, self.alloc.handle());
        self.fn_opaque_refs.extend(opaques, self.alloc.handle());
        self.fn_const_refs.extend(consts, self.alloc.handle());
        Ok(WorldFnId(id))
    }

    pub fn push_air(
        &mut self,
        mut row: AirRow,
        bytes: &[u8],
        deps: &[WorldFnId],
    ) -> WorldResult<WorldFnId> {
        (row.air_off, row.air_len) = self.reserve_payload(bytes.len(), "AIR")?;
        (row.dep_start, row.dep_len) = self.air_dep_refs.reserve(deps.len(), self.alloc.handle())?;
        let id = self.air_bodies.push(row, self.alloc.handle())?;
        with alloc = self.alloc.handle() { self.payload.extend_from_slice(bytes); }
        self.air_dep_refs.extend(deps, self.alloc.handle());
        Ok(WorldFnId(id))
    }
}

#[derive(Clone, Copy, Debug)]
pub struct FnEmitView<'a> {
    pub checked: CheckedBodyRow,
    pub air: AirRow,
    pub body_bytes: &'a [u8],
    pub air_bytes: &'a [u8],
    pub adts: TableView<'a, WorldAdtId>,
    pub callees: TableView<'a, CalleeRefRow>,
    pub opaques: TableView<'a, WorldOpaqueId>,
    pub consts: TableView<'a, WorldConstId>,
    pub air_deps: TableView<'a, WorldFnId>,
}

impl<'a> CompiledWorldView<'a> {
    pub fn from_bytes(bytes: &'a [u8]) -> WorldResult<Self> {
        let view = Self::directory(bytes, open_frame(bytes, TAG)?)?;
        view.validate_rows()?;
        // Count plus reachability proves a bijection without allocating a visited set.
        let mut occupied = 0u32;
        for i in 0..view.index.len() {
            if view.index.at(i)?.0 != EMPTY {
                occupied += 1;
            }
        }
        if occupied != view.outlines.len() {
            return Err(Invalid("item index occupancy"));
        }
        for i in 0..view.outlines.len() {
            let key = ItemKey(view.outlines.at(i)?.item_key);
            if view.lookup_item(key) != Some(WorldItemId(i)) {
                return Err(Invalid("item index probe chain"));
            }
        }
        Ok(view)
    }

    pub fn as_bytes(&self) -> &'a [u8] {
        self.bytes
    }
}

impl<'a, Image> CompiledWorldView<'a, Image> {
    pub fn lookup_item(&self, key: ItemKey) -> Option<WorldItemId> {
        let mask = self.index.len() - 1;
        let mut slot = key_hash(key) & mask;
        loop {
            let id = self.index.get(slot)?;
            // EMPTY, like any out-of-range slot, terminates the probe. At least
            // half of the slots are empty, including during index validation.
            if self.outline(id)?.item_key == key.0 {
                return Some(id);
            }
            slot = (slot + 1) & mask;
        }
    }

    pub fn outline(&self, id: WorldItemId) -> Option<OutlineRow> {
        self.outlines.get(id.0)
    }

    pub fn name(&self, id: WorldItemId) -> Option<NameRow> {
        self.names.get(id.0)
    }

    pub fn head(&self, id: WorldItemId) -> Option<HeadRow> {
        self.heads.get(id.0)
    }

    pub fn adt(&self, id: WorldAdtId) -> Option<AdtRow> {
        self.adts.get(id.0)
    }

    pub fn opaque(&self, id: WorldOpaqueId) -> Option<OpaqueRow> {
        self.opaques.get(id.0)
    }

    pub fn const_entry(&self, id: WorldConstId) -> Option<ConstRow> {
        self.consts.get(id.0)
    }

    pub fn checked_body(&self, id: WorldFnId) -> Option<CheckedBodyRow> {
        self.checked_bodies.get(id.0)
    }

    pub fn air_body(&self, id: WorldFnId) -> Option<AirRow> {
        self.air_bodies.get(id.0)
    }

    fn payload(&self, off: u32, len: u32) -> Option<&'a [u8]> {
        self.payload.get(u32_to_usize(off)..u32_to_usize(off.checked_add(len)?))
    }

    pub fn head_bytes(&self, id: WorldItemId) -> Option<&'a [u8]> {
        let row = self.head(id)?;
        self.payload(row.payload_off, row.payload_len)
    }

    pub fn opaque_bytes(&self, id: WorldOpaqueId) -> Option<&'a [u8]> {
        let row = self.opaque(id)?;
        self.payload(row.hidden_ty_off, row.hidden_ty_len)
    }

    pub fn const_bytes(&self, id: WorldConstId) -> Option<&'a [u8]> {
        let row = self.const_entry(id)?;
        self.payload(row.value_off, row.value_len)
    }

    pub fn checked_bytes(&self, id: WorldFnId) -> Option<&'a [u8]> {
        let row = self.checked_body(id)?;
        self.payload(row.body_off, row.body_len)
    }

    /// Borrow the completed upstream phases for a dense shard. Function and
    /// item ordinals differ when the crate also contains non-function items.
    pub fn function_phases(&self, id: WorldFnId) -> Option<(LocalItemIdx, [(ShardPhase, &'a [u8]); 3])> {
        let body = self.checked_body(id)?;
        let air = self.air_body(id)?;
        let head = self.head_bytes(WorldItemId(body.fn_item))?;
        Some((LocalItemIdx(body.fn_item), [
            (ShardPhase::Heads, head),
            (ShardPhase::Bodies, self.payload(body.body_off, body.body_len)?),
            (ShardPhase::Lower, self.payload(air.air_off, air.air_len)?),
        ]))
    }

    pub fn fn_emit_view(&self, id: WorldFnId) -> Option<FnEmitView<'a>> {
        let checked = self.checked_body(id)?;
        let air = self.air_body(id)?;
        Some(FnEmitView {
            checked,
            air,
            body_bytes: self.payload(checked.body_off, checked.body_len)?,
            air_bytes: self.payload(air.air_off, air.air_len)?,
            adts: self.fn_adt_refs.slice(checked.adt_start, checked.adt_len)?,
            callees: self.fn_callee_refs.slice(checked.callee_start, checked.callee_len)?,
            opaques: self.fn_opaque_refs.slice(checked.opaque_start, checked.opaque_len)?,
            consts: self.fn_const_refs.slice(checked.const_start, checked.const_len)?,
            air_deps: self.air_dep_refs.slice(air.dep_start, air.dep_len)?,
        })
    }

    fn validate_rows(&self) -> WorldResult<()> {
        let items = self.outlines.len();
        let funcs = self.checked_bodies.len();
        let bytes = u32::try_from(self.payload.len()).map_err(|_| Overflow("payload"))?;
        for i in 0..items {
            let row = self.outlines.at(i)?;
            if row.parent_item != EMPTY && row.parent_item >= items {
                return Err(Invalid("outline parent"));
            }
            check_range(row.span_start, row.span_len, u32::MAX, "source span")?;
        }
        for i in 0..self.names.len() {
            if i >= items || self.names.at(i)?.item_id != i {
                return Err(Invalid("name item"));
            }
        }
        for i in 0..self.heads.len() {
            let row = self.heads.at(i)?;
            if i >= items || row.item_id != i {
                return Err(Invalid("head item"));
            }
            check_range(row.payload_off, row.payload_len, bytes, "head payload")?;
        }
        for i in 0..self.adts.len() {
            let row = self.adts.at(i)?;
            if row.item_id >= items {
                return Err(Invalid("ADT item"));
            }
            check_range(row.field_start, row.field_len, u32::MAX, "ADT fields")?;
            check_range(row.variant_start, row.variant_len, u32::MAX, "ADT variants")?;
        }
        for i in 0..self.opaques.len() {
            let row = self.opaques.at(i)?;
            if row.item_id >= items || row.owner_fn >= funcs {
                return Err(Invalid("opaque item or owner"));
            }
            check_range(row.hidden_ty_off, row.hidden_ty_len, bytes, "hidden type")?;
        }
        for i in 0..self.consts.len() {
            let row = self.consts.at(i)?;
            if row.item_id >= items {
                return Err(Invalid("const item"));
            }
            check_range(row.value_off, row.value_len, bytes, "const value")?;
            check_range(row.reloc_start, row.reloc_len, u32::MAX, "const relocations")?;
        }
        let mut adts = 0u32;
        let mut calls = 0u32;
        let mut opaques = 0u32;
        let mut consts = 0u32;
        for i in 0..funcs {
            let row = self.checked_bodies.at(i)?;
            if row.fn_item >= items {
                return Err(Invalid("checked function item"));
            }
            check_range(row.body_off, row.body_len, bytes, "checked body")?;
            advance(&mut adts, row.adt_start, row.adt_len, "ADT references")?;
            advance(&mut calls, row.callee_start, row.callee_len, "callees")?;
            advance(&mut opaques, row.opaque_start, row.opaque_len, "opaque references")?;
            advance(&mut consts, row.const_start, row.const_len, "const references")?;
        }
        let mut deps = 0u32;
        for i in 0..self.air_bodies.len() {
            let row = self.air_bodies.at(i)?;
            if i >= funcs || row.fn_id != i {
                return Err(Invalid("AIR function"));
            }
            check_range(row.air_off, row.air_len, bytes, "AIR payload")?;
            advance(&mut deps, row.dep_start, row.dep_len, "AIR dependencies")?;
        }
        if adts != self.fn_adt_refs.len()
            || calls != self.fn_callee_refs.len()
            || opaques != self.fn_opaque_refs.len()
            || consts != self.fn_const_refs.len()
            || deps != self.air_dep_refs.len()
        {
            return Err(Invalid("edge column counts"));
        }
        for i in 0..adts {
            if self.fn_adt_refs.at(i)?.0 >= self.adts.len() {
                return Err(Invalid("ADT reference"));
            }
        }
        for i in 0..calls {
            if self.fn_callee_refs.at(i)?.target_fn >= funcs {
                return Err(Invalid("callee target"));
            }
        }
        for i in 0..opaques {
            if self.fn_opaque_refs.at(i)?.0 >= self.opaques.len() {
                return Err(Invalid("opaque reference"));
            }
        }
        for i in 0..consts {
            if self.fn_const_refs.at(i)?.0 >= self.consts.len() {
                return Err(Invalid("const reference"));
            }
        }
        for i in 0..deps {
            if self.air_dep_refs.at(i)?.0 >= funcs {
                return Err(Invalid("AIR dependency"));
            }
        }
        Ok(())
    }
}

fn check_range(start: u32, len: u32, limit: u32, field: &'static str) -> WorldResult<()> {
    if start > limit || len > limit - start {
        return Err(Invalid(field));
    }
    Ok(())
}

fn advance(next: &mut u32, start: u32, len: u32, field: &'static str) -> WorldResult<()> {
    if start != *next {
        return Err(Invalid(field));
    }
    *next = start.checked_add(len).ok_or(Overflow(field))?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{Overflow, byte_len};

    #[test]
    fn allocation_limits_apply_to_encoded_bytes_before_reserving() {
        let limit = usize::MAX / 2;
        assert_eq!(byte_len(limit, 1, "world"), Ok(limit));
        assert_eq!(byte_len(limit + 1, 1, "world"), Err(Overflow("world")));
        assert_eq!(byte_len(limit / 4 + 1, 4, "index"), Err(Overflow("index")));
        assert_eq!(byte_len(usize::MAX, 4, "rows"), Err(Overflow("rows")));
    }
}
