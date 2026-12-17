//! Borrow either stage of the compiled world. Pool epochs share one immutable reverse index.

use core::alloc::Allocator;
use core::borrow::Borrow;

use blaze_build::compiled_world::{
    AdtRow, CalleeRefRow, CheckedBodyRow, CompiledWorldBuf, CompiledWorldView, ConstRow,
    FnEmitView, OpaqueRow, OutlineRow, TableView, WorldAdtId, WorldConstId,
    WorldFnId, WorldFormatError, WorldItemId, WorldOpaqueId,
};
use blaze_build::compiled_world::wire::Wire;
use blaze_own::{Alloc, SharedAlloc};
use crate::guarded::SharedVec;
use std::sync::Arc;
use blaze_typeck::ItemKey;

#[derive(Clone, Copy)]
pub enum WorldImage<'w> {
    Framed(CompiledWorldView<'w, &'w [u8]>),
    Live(CompiledWorldView<'w, ()>),
}

// Both image types expose the same borrowed tables. Dispatch once per query.
impl<'w> WorldImage<'w> {
    fn read<R>(
        &self,
        framed: impl FnOnce(&CompiledWorldView<'w>) -> R,
        live: impl FnOnce(&CompiledWorldView<'w, ()>) -> R,
    ) -> R {
        match self {
            Self::Framed(view) => framed(view),
            Self::Live(view) => live(view),
        }
    }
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
    rows: SharedVec<Rows>,
    decoded: SharedVec<super::typed::Decoded>,
}

type SharedRows = Arc<Tables, SharedAlloc<'static>>;

enum Index {
    Local(SharedVec<Rows, Alloc<'static>>),
    Shared(SharedRows),
}

fn index_in<A: Allocator + Copy>(image: WorldImage<'_>, alloc: A) -> SharedVec<Rows, A> {
    let (items, bodies, constants, opaques) = image.read(
        |v| (v.outlines().len(), v.checked_bodies(), v.consts(), v.opaques()),
        |v| (v.outlines().len(), v.checked_bodies(), v.consts(), v.opaques()),
    );
    let empty = Rows { function: u32::MAX, constant: u32::MAX, opaque: u32::MAX };
    let mut rows = SharedVec::new_in(alloc);
    rows.extend_in((0..items).map(|_| empty));
    for i in 0..bodies.len() {
        if let Some(row) = bodies.get(i) {
            if let Some(entry) = usize::try_from(row.fn_item).ok().and_then(|at| rows.get_mut(at)) {
                entry.function = i;
            }
        }
    }
    // Preserve the former linear search's first match for sparse columns.
    for i in 0..constants.len() {
        if let Some(row) = constants.get(i) {
            if let Some(entry) = usize::try_from(row.item_id).ok().and_then(|at| rows.get_mut(at)) {
                entry.constant = entry.constant.min(i);
            }
        }
    }
    for i in 0..opaques.len() {
        if let Some(row) = opaques.get(i) {
            if let Some(entry) = usize::try_from(row.item_id).ok().and_then(|at| rows.get_mut(at)) {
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
        let count = image.read(|v| v.checked_bodies().len(), |v| v.checked_bodies().len());
        let mut decoded = SharedVec::new_in(alloc);
        decoded.extend_in((0..count).map(|_| super::typed::Decoded::default()));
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
pub struct Edges<'w, R, T> {
    span: core::ops::Range<u32>,
    refs: TableView<'w, R>,
    rows: TableView<'w, T>,
    outlines: TableView<'w, OutlineRow>,
    target: fn(R) -> u32,
    item: fn(T) -> u32,
}

impl<R: Wire, T: Wire> Iterator for Edges<'_, R, T> {
    type Item = ItemKey;

    fn next(&mut self) -> Option<ItemKey> {
        let target = (self.target)(self.refs.get(self.span.next()?)?);
        let item = (self.item)(self.rows.get(target)?);
        Some(ItemKey(self.outlines.get(item)?.item_key))
    }
}

impl<'w> WorldImage<'w> {
    fn edges<B, R, T>(
        &self,
        columns: (Option<B>, TableView<'w, R>, TableView<'w, T>),
        bounds: fn(B) -> (u32, u32),
        target: fn(R) -> u32,
        item: fn(T) -> u32,
    ) -> Edges<'w, R, T> {
        let outlines = self.read(|v| v.outlines(), |v| v.outlines());
        let (body, refs, rows) = columns;
        let span = body.map_or(0..0, |row| {
            let (start, len) = bounds(row);
            start..start + len
        });
        Edges { span, refs, rows, outlines, target, item }
    }
}

pub type AdtEdges<'w> = Edges<'w, WorldAdtId, AdtRow>;
pub type CalleeEdges<'w> = Edges<'w, CalleeRefRow, CheckedBodyRow>;
pub type OpaqueEdges<'w> = Edges<'w, WorldOpaqueId, OpaqueRow>;
pub type ConstEdges<'w> = Edges<'w, WorldConstId, ConstRow>;
pub type AirEdges<'w> = Edges<'w, WorldFnId, CheckedBodyRow>;

impl<'w> WorldBridge<'w> {
    pub fn adts(&self, id: WorldFnId) -> AdtEdges<'w> {
        let columns = self.image.read(
            |v| (v.checked_body(id), v.fn_adt_refs(), v.adts()),
            |v| (v.checked_body(id), v.fn_adt_refs(), v.adts()),
        );
        self.image.edges(columns, |b| (b.adt_start, b.adt_len), |r| r.0, |row| row.item_id)
    }

    pub fn callees(&self, id: WorldFnId) -> CalleeEdges<'w> {
        let columns = self.image.read(
            |v| (v.checked_body(id), v.fn_callee_refs(), v.checked_bodies()),
            |v| (v.checked_body(id), v.fn_callee_refs(), v.checked_bodies()),
        );
        self.image.edges(columns, |b| (b.callee_start, b.callee_len), |r| r.target_fn, |row| row.fn_item)
    }

    pub fn opaques(&self, id: WorldFnId) -> OpaqueEdges<'w> {
        let columns = self.image.read(
            |v| (v.checked_body(id), v.fn_opaque_refs(), v.opaques()),
            |v| (v.checked_body(id), v.fn_opaque_refs(), v.opaques()),
        );
        self.image.edges(columns, |b| (b.opaque_start, b.opaque_len), |r| r.0, |row| row.item_id)
    }

    pub fn consts(&self, id: WorldFnId) -> ConstEdges<'w> {
        let columns = self.image.read(
            |v| (v.checked_body(id), v.fn_const_refs(), v.consts()),
            |v| (v.checked_body(id), v.fn_const_refs(), v.consts()),
        );
        self.image.edges(columns, |b| (b.const_start, b.const_len), |r| r.0, |row| row.item_id)
    }

    pub fn air_deps(&self, id: WorldFnId) -> AirEdges<'w> {
        let columns = self.image.read(
            |v| (v.air_body(id), v.air_dep_refs(), v.checked_bodies()),
            |v| (v.air_body(id), v.air_dep_refs(), v.checked_bodies()),
        );
        self.image.edges(columns, |b| (b.dep_start, b.dep_len), |r| r.0, |row| row.fn_item)
    }

    fn new(image: &WorldImage<'w>, alloc: Alloc<'static>) -> Self {
        Self { image: *image, index: Index::Local(index_in(*image, alloc)) }
    }

    fn rows(&self, key: ItemKey) -> Option<&Rows> {
        let item = usize::try_from(self.lookup_item(key)?.0).ok()?;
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
        self.image.read(|v| v.lookup_item(key), |v| v.lookup_item(key))
    }

    pub fn fn_id(&self, key: ItemKey) -> Option<WorldFnId> {
        let id = self.rows(key)?.function;
        (id != u32::MAX).then_some(WorldFnId(id))
    }

    pub fn item_key(&self, id: WorldItemId) -> Option<ItemKey> {
        Some(ItemKey(self.image.read(|v| v.outline(id), |v| v.outline(id))?.item_key))
    }

    pub fn fn_emit_view(&self, key: ItemKey) -> Option<FnEmitView<'w>> {
        let id = self.fn_id(key)?;
        self.image.read(|v| v.fn_emit_view(id), |v| v.fn_emit_view(id))
    }

    pub fn checked_row(&self, key: ItemKey) -> Option<CheckedBodyRow> {
        let id = self.fn_id(key)?;
        self.image.read(|v| v.checked_body(id), |v| v.checked_body(id))
    }

    pub fn checked_bytes(&self, key: ItemKey) -> Option<&'w [u8]> {
        let id = self.fn_id(key)?;
        self.image.read(|v| v.checked_bytes(id), |v| v.checked_bytes(id))
    }

    pub(super) fn checked(&self, key: ItemKey, alloc: Alloc<'static>)
        -> Option<(WorldFnId, Result<blaze_typeck::Checked<'static>, super::typed::TypedGap>)>
    {
        let id = self.fn_id(key)?;
        let bytes = self.image.read(|v| v.checked_bytes(id), |v| v.checked_bytes(id))?;
        if bytes.is_empty() {
            return None;
        }
        let result = match &self.index {
            Index::Local(_) => blaze_typeck::checked_record::decode(bytes, alloc),
            Index::Shared(tables) => tables.decoded.get(usize::try_from(id.0).ok()?)?.copy(|| bytes, *Arc::allocator(tables), alloc),
        };
        Some((id, result.map_err(|why| super::typed::TypedGap::Record { key, why })))
    }

    pub fn air_bytes(&self, key: ItemKey) -> Option<&'w [u8]> {
        Some(self.fn_emit_view(key)?.air_bytes)
    }

    pub fn head_bytes(&self, key: ItemKey) -> Option<&'w [u8]> {
        let id = self.lookup_item(key)?;
        self.image.read(|v| v.head_bytes(id), |v| v.head_bytes(id))
    }

    pub fn const_bytes(&self, key: ItemKey) -> Option<&'w [u8]> {
        let id = self.rows(key)?.constant;
        if id == u32::MAX { return None; }
        self.image.read(|v| v.const_bytes(WorldConstId(id)), |v| v.const_bytes(WorldConstId(id)))
    }

    pub fn opaque_bytes(&self, key: ItemKey) -> Option<&'w [u8]> {
        let id = self.rows(key)?.opaque;
        if id == u32::MAX { return None; }
        self.image.read(|v| v.opaque_bytes(WorldOpaqueId(id)), |v| v.opaque_bytes(WorldOpaqueId(id)))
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
        assert!(core::ptr::eq(crate::must_some(a.rows(ItemKey(33)), "world row"), crate::must_some(b.rows(ItemKey(33)), "world row")));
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
