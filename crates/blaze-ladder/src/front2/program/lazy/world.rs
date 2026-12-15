//! Borrow either stage of the compiled world. Only the item-to-function index is owned.

use core::alloc::Allocator;
use core::borrow::Borrow;

use blaze_build::compiled_world::{
    CheckedBodyRow, CompiledWorldBuf, CompiledWorldView, FnEmitView, WorldConstId,
    WorldFnId, WorldFormatError, WorldItemId, WorldOpaqueId,
};
use blaze_own::{Alloc, cap::Vec};
use crate::guarded::Covariant;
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
    fn_by_item: Covariant<'static, Vec<u32>>,
}

// Checked edges exist before AIR. Take just their validated span and the two
// lookup columns so the iterator can outlive the borrow of the bridge.
macro_rules! edges {
    ($name:ident, $body:ident, $start:ident, $len:ident, $refs:ident.$id:tt, $rows:ident.$item:ident) => {
        pub fn $name(&self, id: WorldFnId) -> impl Iterator<Item = ItemKey> + 'w + use<'w> {
            let (body, refs, rows, outlines) = read!(self.image, v =>
                (v.$body(id), v.$refs(), v.$rows(), v.outlines()));
            body.into_iter().flat_map(|row| row.$start..row.$start + row.$len).map_while(move |i| {
                let target = refs.get(i)?.$id;
                Some(ItemKey(outlines.get(rows.get(target)?.$item)?.item_key))
            })
        }
    };
}

impl<'w> WorldBridge<'w> {
    fn new(image: &WorldImage<'w>, alloc: Alloc<'static>) -> Self {
        let (items, bodies) = read!(image, v => (v.outlines().len(), v.checked_bodies()));
        let mut fn_by_item = with alloc = alloc {
            Covariant::new(Vec::from_elem(u32::MAX, items as usize), alloc)
        };
        for i in 0..bodies.len() {
            if let Some(row) = bodies.get(i) {
                // CompiledWorldView validates fn_item against the outline count.
                fn_by_item[row.fn_item as usize] = i;
            }
        }
        Self { image: *image, fn_by_item }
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
        let id = *self.fn_by_item.as_slice().get(self.lookup_item(key)?.0 as usize)?;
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

    pub fn air_bytes(&self, key: ItemKey) -> Option<&'w [u8]> {
        Some(self.fn_emit_view(key)?.air_bytes)
    }

    pub fn head_bytes(&self, key: ItemKey) -> Option<&'w [u8]> {
        let id = self.lookup_item(key)?;
        read!(self.image, v => v.head_bytes(id))
    }

    // Unlike heads, these sparse columns have no ordering or item-index guarantee.
    pub fn const_bytes(&self, key: ItemKey) -> Option<&'w [u8]> {
        let item = self.lookup_item(key)?;
        read!(self.image, v => {
            let rows = v.consts();
            let id = (0..rows.len()).find(|&i| rows.get(i).is_some_and(|r| r.item_id == item.0))?;
            v.const_bytes(WorldConstId(id))
        })
    }

    pub fn opaque_bytes(&self, key: ItemKey) -> Option<&'w [u8]> {
        let item = self.lookup_item(key)?;
        read!(self.image, v => {
            let rows = v.opaques();
            let id = (0..rows.len()).find(|&i| rows.get(i).is_some_and(|r| r.item_id == item.0))?;
            v.opaque_bytes(WorldOpaqueId(id))
        })
    }

    edges!(adts, checked_body, adt_start, adt_len, fn_adt_refs.0, adts.item_id);
    edges!(callees, checked_body, callee_start, callee_len, fn_callee_refs.target_fn, checked_bodies.fn_item);
    edges!(opaques, checked_body, opaque_start, opaque_len, fn_opaque_refs.0, opaques.item_id);
    edges!(consts, checked_body, const_start, const_len, fn_const_refs.0, consts.item_id);
    edges!(air_deps, air_body, dep_start, dep_len, air_dep_refs.0, checked_bodies.fn_item);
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
    use blaze_build::compiled_world::{
        AdtRow, AirRow, CalleeRefRow, CompiledWorldBuilder, ConstRow, HeadRow, OpaqueRow, OutlineRow,
    };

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
