//! Borrow either stage of the compiled world. Pool epochs share one immutable reverse index.

use core::alloc::Allocator;
use core::borrow::Borrow;

use blaze_build::compiled_world::{
    AdtRow, CalleeRefRow, CheckedBodyRow, CompiledWorldBuf, CompiledWorldView, ConstRow,
    FnEmitView, OpaqueRow, OutlineRow, TableView, WorldAdtId, WorldConstId,
    WorldFnId, WorldFormatError, WorldItemId, WorldOpaqueId,
};
use blaze_own::{Alloc, SharedAlloc, Vec};
use std::sync::Arc;
use blaze_typeck::ItemKey;

#[derive(Clone, Copy)]
pub enum WorldImage<'w> {
    Framed(CompiledWorldView<'w, &'w [u8]>),
    Live(CompiledWorldView<'w, ()>),
}

// Both image types expose the same borrowed tables. Dispatch once per query.
macro_rules! read {
    ($image:expr, $view:ident => $query:expr) => {
        match &$image {
            WorldImage::Framed($view) => $query,
            WorldImage::Live($view) => $query,
        }
    };
}

pub struct WorldBridge<'w> {
    image: WorldImage<'w>,
    index: Index,
}

#[derive(Clone, Copy)]
struct Rows {
    function: u32,
    constant: u32,
    opaque: u32,
}

struct Tables {
    rows: Vec<Rows, SharedAlloc<'static>>,
    decoded: Vec<super::typed::Decoded, SharedAlloc<'static>>,
}

type SharedRows = Arc<Tables, SharedAlloc<'static>>;

enum Index {
    Local(Vec<Rows, Alloc<'static>>),
    Shared(SharedRows),
}

fn index_in<A: Allocator + Copy>(image: WorldImage<'_>, alloc: A) -> Vec<Rows, A> {
    let (items, bodies, constants, opaques) = read!(image, v =>
        (v.outlines().len(), v.checked_bodies(), v.consts(), v.opaques()));
    let empty = Rows { function: u32::MAX, constant: u32::MAX, opaque: u32::MAX };
    let mut rows = Vec::from_elem_in(empty, items as usize, alloc);
    for i in 0..bodies.len() {
        if let Some(row) = bodies.get(i) {
            if let Some(entry) = rows.get_mut(row.fn_item as usize) {
                entry.function = i;
            }
        }
    }
    // Preserve the former linear search's first match for sparse columns.
    for i in 0..constants.len() {
        if let Some(row) = constants.get(i) {
            if let Some(entry) = rows.get_mut(row.item_id as usize) {
                entry.constant = entry.constant.min(i);
            }
        }
    }
    for i in 0..opaques.len() {
        if let Some(row) = opaques.get(i) {
            if let Some(entry) = rows.get_mut(row.item_id as usize) {
                entry.opaque = entry.opaque.min(i);
            }
        }
    }
    rows
}

/// Keep the image and index inseparable across workers and epoch resets.
pub struct SharedWorld<'w> {
    image: WorldImage<'w>,
    index: SharedRows,
}

impl<'w> SharedWorld<'w> {
    pub fn new(image: WorldImage<'w>, alloc: SharedAlloc<'static>) -> Self {
        // TableView derives its row count from the validated byte slice and row width.
        let count = read!(image, v => v.checked_bodies().len()) as usize;
        let mut decoded = Vec::with_capacity_in(count.min(4096), alloc);
        decoded.resize_with(count, super::typed::Decoded::default);
        let tables = Tables { rows: index_in(image, alloc), decoded };
        Self { image, index: Arc::new_in(tables, alloc) }
    }

    pub fn image(&self) -> WorldImage<'w> {
        self.image
    }

    pub fn bridge(&self) -> WorldBridge<'w> {
        WorldBridge { image: self.image, index: Index::Shared(self.index.clone()) }
    }
}

// Checked edges exist before AIR. Take just their validated span and the two
// lookup columns so the iterator can outlive the borrow of the bridge.
macro_rules! edges {
    ($name:ident, $iter:ident, $body:ident, $start:ident, $len:ident,
     $refs:ident.$id:tt: $ref_ty:ident, $rows:ident.$item:ident: $row_ty:ident) => {
        pub struct $iter<'w> {
            span: core::ops::Range<u32>,
            refs: TableView<'w, $ref_ty>,
            rows: TableView<'w, $row_ty>,
            outlines: TableView<'w, OutlineRow>,
        }

        impl Iterator for $iter<'_> {
            type Item = ItemKey;

            fn next(&mut self) -> Option<ItemKey> {
                let target = self.refs.get(self.span.next()?)?.$id;
                Some(ItemKey(self.outlines.get(self.rows.get(target)?.$item)?.item_key))
            }
        }

        impl<'w> WorldBridge<'w> {
            pub fn $name(&self, id: WorldFnId) -> $iter<'w> {
                let (body, refs, rows, outlines) = read!(self.image, v =>
                    (v.$body(id), v.$refs(), v.$rows(), v.outlines()));
                let span = body.map_or(0..0, |row| row.$start..row.$start + row.$len);
                $iter { span, refs, rows, outlines }
            }
        }
    };
}

edges!(adts, AdtEdges, checked_body, adt_start, adt_len, fn_adt_refs.0: WorldAdtId, adts.item_id: AdtRow);
edges!(callees, CalleeEdges, checked_body, callee_start, callee_len, fn_callee_refs.target_fn: CalleeRefRow, checked_bodies.fn_item: CheckedBodyRow);
edges!(opaques, OpaqueEdges, checked_body, opaque_start, opaque_len, fn_opaque_refs.0: WorldOpaqueId, opaques.item_id: OpaqueRow);
edges!(consts, ConstEdges, checked_body, const_start, const_len, fn_const_refs.0: WorldConstId, consts.item_id: ConstRow);
edges!(air_deps, AirEdges, air_body, dep_start, dep_len, air_dep_refs.0: WorldFnId, checked_bodies.fn_item: CheckedBodyRow);

impl<'w> WorldBridge<'w> {
    fn new(image: &WorldImage<'w>, alloc: Alloc<'static>) -> Self {
        Self { image: *image, index: Index::Local(index_in(*image, alloc)) }
    }

    fn rows(&self, key: ItemKey) -> Option<&Rows> {
        let item = self.lookup_item(key)?.0 as usize;
        match &self.index {
            Index::Local(rows) => rows.get(item),
            Index::Shared(tables) => tables.rows.get(item),
        }
    }

    pub fn from_view(view: impl Borrow<CompiledWorldView<'w>>, alloc: Alloc<'static>) -> Self {
        Self::new(&WorldImage::Framed(*view.borrow()), alloc)
    }

    pub fn from_live_view(view: impl Borrow<CompiledWorldView<'w, ()>>, alloc: Alloc<'static>) -> Self {
        Self::new(&WorldImage::Live(*view.borrow()), alloc)
    }

    pub fn from_buf<A: Allocator + Copy>(buf: &'w CompiledWorldBuf<A>, alloc: Alloc<'static>) -> Self {
        Self::from_view(buf.view(), alloc)
    }

    pub fn from_bytes(bytes: &'w [u8], alloc: Alloc<'static>) -> Result<Self, WorldFormatError> {
        Ok(Self::from_view(CompiledWorldView::from_bytes(bytes)?, alloc))
    }

    pub fn lookup_item(&self, key: ItemKey) -> Option<WorldItemId> {
        read!(self.image, v => v.lookup_item(key))
    }

    pub fn fn_id(&self, key: ItemKey) -> Option<WorldFnId> {
        let id = self.rows(key)?.function;
        (id != u32::MAX).then_some(WorldFnId(id))
    }

    pub fn item_key(&self, id: WorldItemId) -> Option<ItemKey> {
        Some(ItemKey(read!(self.image, v => v.outline(id))?.item_key))
    }

    pub fn fn_emit_view(&self, key: ItemKey) -> Option<FnEmitView<'w>> {
        let id = self.fn_id(key)?;
        read!(self.image, v => v.fn_emit_view(id))
    }

    pub fn checked_row(&self, key: ItemKey) -> Option<CheckedBodyRow> {
        let id = self.fn_id(key)?;
        read!(self.image, v => v.checked_body(id))
    }

    pub fn checked_bytes(&self, key: ItemKey) -> Option<&'w [u8]> {
        let id = self.fn_id(key)?;
        read!(self.image, v => v.checked_bytes(id))
    }

    pub(super) fn checked(&self, key: ItemKey, alloc: Alloc<'static>)
        -> Option<(WorldFnId, Result<blaze_typeck::Checked<'static>, super::typed::TypedGap>)>
    {
        let id = self.fn_id(key)?;
        let bytes = read!(self.image, v => v.checked_bytes(id))?;
        if bytes.is_empty() {
            return None;
        }
        let result = match &self.index {
            Index::Local(_) => blaze_typeck::checked_record::decode(bytes, alloc),
            Index::Shared(tables) => tables.decoded.get(id.0 as usize)?.copy(|| bytes, *Arc::allocator(tables), alloc),
        };
        Some((id, result.map_err(|why| super::typed::TypedGap::Record { key, why })))
    }

    pub fn air_bytes(&self, key: ItemKey) -> Option<&'w [u8]> {
        Some(self.fn_emit_view(key)?.air_bytes)
    }

    pub fn head_bytes(&self, key: ItemKey) -> Option<&'w [u8]> {
        let id = self.lookup_item(key)?;
        read!(self.image, v => v.head_bytes(id))
    }

    pub fn const_bytes(&self, key: ItemKey) -> Option<&'w [u8]> {
        let id = self.rows(key)?.constant;
        if id == u32::MAX { return None; }
        read!(self.image, v => v.const_bytes(WorldConstId(id)))
    }

    pub fn opaque_bytes(&self, key: ItemKey) -> Option<&'w [u8]> {
        let id = self.rows(key)?.opaque;
        if id == u32::MAX { return None; }
        read!(self.image, v => v.opaque_bytes(WorldOpaqueId(id)))
    }
}

/// A maker can reuse an existing index or build it from borrowed world columns.
pub trait IntoWorldBridge<'w> {
    fn into_world_bridge(self, alloc: Alloc<'static>) -> WorldBridge<'w>;
}

impl<'w> IntoWorldBridge<'w> for WorldBridge<'w> {
    fn into_world_bridge(self, _: Alloc<'static>) -> Self {
        self
    }
}

impl<'w, A: Allocator + Copy> IntoWorldBridge<'w> for &'w CompiledWorldBuf<A> {
    fn into_world_bridge(self, alloc: Alloc<'static>) -> WorldBridge<'w> {
        WorldBridge::from_buf(self, alloc)
    }
}

impl<'w> IntoWorldBridge<'w> for CompiledWorldView<'w> {
    fn into_world_bridge(self, alloc: Alloc<'static>) -> WorldBridge<'w> {
        WorldBridge::from_view(self, alloc)
    }
}

impl<'w> IntoWorldBridge<'w> for CompiledWorldView<'w, ()> {
    fn into_world_bridge(self, alloc: Alloc<'static>) -> WorldBridge<'w> {
        WorldBridge::from_live_view(self, alloc)
    }
}

impl<'w> IntoWorldBridge<'w> for &CompiledWorldView<'w> {
    fn into_world_bridge(self, alloc: Alloc<'static>) -> WorldBridge<'w> {
        WorldBridge::from_view(self, alloc)
    }
}

impl<'w> IntoWorldBridge<'w> for &CompiledWorldView<'w, ()> {
    fn into_world_bridge(self, alloc: Alloc<'static>) -> WorldBridge<'w> {
        WorldBridge::from_live_view(self, alloc)
    }
}

#[test]
fn sparse_function_ids_resolve_before_air_and_after_framing() -> Result<(), WorldFormatError> {
    use blaze_build::compiled_world::{AirRow, CompiledWorldBuilder, HeadRow};

    let alloc = blaze_own::testing::heap().alloc();
    let mut builder = CompiledWorldBuilder::new_in(alloc);
    for item_key in [11, 22, 33, 44, 55] {
        builder.push_outline(OutlineRow { item_key, parent_item: u32::MAX, ..Default::default() })?;
    }
    builder.push_head(HeadRow::default(), b"head")?;
    let adt = builder.push_adt(AdtRow { item_id: 0, ..Default::default() })?;
    let opaque = builder.push_opaque(OpaqueRow { item_id: 3, ..Default::default() }, b"hidden")?;
    let constant = builder.push_const(ConstRow { item_id: 4, ..Default::default() }, b"value")?;
    let call = CalleeRefRow { target_fn: 1, ..Default::default() };
    let caller = builder.push_checked_body(
        CheckedBodyRow { fn_item: 2, ..Default::default() },
        b"body", &[adt], &[call], &[opaque], &[constant],
    )?;
    let target = builder.push_checked_body(
        CheckedBodyRow { fn_item: 1, ..Default::default() },
        &[], &[], &[], &[], &[],
    )?;
    let verify = |world: &WorldBridge<'_>| {
        assert_eq!(world.fn_id(ItemKey(11)), None);
        assert_eq!(world.fn_id(ItemKey(33)), Some(caller));
        assert_eq!(world.fn_id(ItemKey(22)), Some(target));
        assert_eq!(world.item_key(WorldItemId(2)), Some(ItemKey(33)));
        assert_eq!(world.checked_row(ItemKey(33)).map(|row| row.fn_item), Some(2));
        assert_eq!(world.head_bytes(ItemKey(11)), Some(b"head".as_slice()));
        assert_eq!(world.checked_bytes(ItemKey(33)), Some(b"body".as_slice()));
        assert_eq!(world.opaque_bytes(ItemKey(44)), Some(b"hidden".as_slice()));
        assert_eq!(world.const_bytes(ItemKey(55)), Some(b"value".as_slice()));
        assert!(world.adts(caller).eq([ItemKey(11)]));
        assert!(world.callees(caller).eq([ItemKey(22)]));
        assert!(world.opaques(caller).eq([ItemKey(44)]));
        assert!(world.consts(caller).eq([ItemKey(55)]));
    };
    {
        let live = (&builder.view()?).into_world_bridge(alloc);
        verify(&live);
        let shared = SharedWorld::new(live.image, blaze_own::SharedAlloc::global());
        let a = shared.bridge();
        let b = shared.bridge();
        verify(&a);
        verify(&b);
        assert!(core::ptr::eq(a.rows(ItemKey(33)).unwrap(), b.rows(ItemKey(33)).unwrap()));
        assert!(live.fn_emit_view(ItemKey(33)).is_none());
    }
    builder.push_air(AirRow::default(), b"air", &[target])?;
    let buf = builder.finish_in(alloc)?;
    verify(&(&buf).into_world_bridge(alloc));
    let mapped = WorldBridge::from_bytes(buf.as_bytes(), alloc)?;
    verify(&mapped);
    assert_eq!(mapped.air_bytes(ItemKey(33)), Some(b"air".as_slice()));
    // The iterator and emission data borrow the buffer, independently of the index.
    let deps = mapped.air_deps(caller);
    let emit = mapped.fn_emit_view(ItemKey(33));
    drop(mapped);
    assert!(deps.eq([ItemKey(22)]));
    assert_eq!(emit.map(|view| view.body_bytes), Some(b"body".as_slice()));
    Ok(())
}
