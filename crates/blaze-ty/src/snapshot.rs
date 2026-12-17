//! BZTY01 read-only extent payload. The enclosing manifest owns placement.
//! The header gives (offset, count) per section. Starts are 16-byte aligned,
//! gaps zeroed, and the trailing digest covers the entire preceding image.
//! Canonical ids are local to this image. Solver markers are task-local caches.

use blaze_id::{ContentId, ItemKey};

use blaze_own::{Alloc, cap::Vec};
use crate::guarded::guard;
use crate::ids::{MOST_ROWS, PRESETS, TAG_CONST, TAG_LIST, TAG_REGION, TAG_TY, ix};
use crate::kind::{self, Role, ct, re, ty};
use crate::properties::{Facts, PLANES, Summary, derive, primitive};
use crate::tys::preset;
use crate::{
    Arg, Const, Def, Flags, FnHeader, InternPool, InternPoolView, List, Node, PoolSnapshotError,
    Prop, PropConflict, PropState, Region, SubByteInt, Ty, TyListId, Tys,
};

const MAGIC: &[u8; 8] = b"BZTY01\0\0";
const VERSION: u32 = 1;
const DOMAIN: &str = "blaze-ty snapshot v1";
// The first four section numbers equal Node tags.
const ARGS: usize = 4;
const SLICES: usize = 5;
const TYPES: usize = 6;
const ITEMS: usize = 7;
const SCALARS: usize = 8;
const BITS: usize = 9;
const WIDTH: [usize; 10] = [16, 16, 16, 16, 4, 8, 4, 32, 16, 1];
const HEADER: usize = 16 + WIDTH.len() * 8;

// Existentials and predicates share TAG_TY but cannot serve as field types.
const EXISTENTIAL: u8 = 1 << 3;
const PREDICATE: u8 = 1 << 4;

fn arg_class(tag: u32, k: u8) -> u8 {
    match tag {
        TAG_TY if kind::is_existential(k) => EXISTENTIAL,
        TAG_TY if kind::is_pred(k) => PREDICATE,
        _ => 1 << tag,
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum SnapshotError {
    Magic,
    Version,
    Bounds,
    Alignment,
    Padding,
    Digest,
    Order,
    Reference,
    Kind,
    Properties,
    Conflict(PropConflict),
}

use SnapshotError::{Bounds, Kind, Order, Properties, Reference};

fn narrow(n: usize) -> Result<u32, SnapshotError> {
    match u32::try_from(n) {
        Ok(count) => Ok(count),
        Err(_) => Err(Bounds),
    }
}

fn align(n: usize) -> Result<usize, SnapshotError> {
    Ok(n.checked_add(15).ok_or(Bounds)? & !15)
}

fn word(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]])
}

fn plane_bytes(types: usize) -> usize {
    types / 8 + usize::from(types % 8 != 0)
}

pub struct TySnapshot<'a>(Vec<u8>, Alloc<'a>);

impl Drop for TySnapshot<'_> {
    fn drop(&mut self) {
        with alloc = self.1 { self.0.clear_and_free(); }
    }
}

// BZIN01 is a sibling extent of BZTY01. Local Ty leaves name the associated
// arena, while portable nodes can be read independently of any Tys instance.
impl<A: core::alloc::Allocator + Copy> InternPool<A> {
    /// Canonical BZIN01 with 16-byte relative section offsets. The store
    /// supplies the aligned base. Use encode_snapshot_with_remap for local roots.
    pub fn encode_flat_aligned(&self, alloc: A) -> blaze_own::Vec<u8, A> {
        self.encode_snapshot(alloc)
    }
}

impl<'a> InternPoolView<'a> {
    /// Validate the digest, canonical order and typed edges in linear time.
    /// Lookups borrow bytes at any base alignment and take constant time.
    /// Use canonical handles belonging to this image and the queried row class.
    pub fn open_verified(bytes: &'a [u8]) -> Result<Self, PoolSnapshotError> {
        Self::from_bytes(bytes)
    }
}

impl TySnapshot<'_> {
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }

    pub fn view(&self) -> Result<TySnapshotView<'_>, SnapshotError> {
        TySnapshotView::from_bytes(self.as_bytes())
    }

    fn finish_section(&mut self, section: usize, start: usize) -> Result<usize, SnapshotError> {
        let at = 16 + section * 8;
        let count = (self.0.len() - start) / WIDTH[section];
        self.0[at..at + 4].copy_from_slice(&narrow(start)?.to_le_bytes());
        self.0[at + 4..at + 8].copy_from_slice(&narrow(count)?.to_le_bytes());
        let end = align(self.0.len())?;
        narrow(end)?;
        with alloc = self.1 { self.0.resize(end, 0); }
        Ok(end)
    }
}

impl<'a> Tys<'a> {
    pub fn snapshot(&self) -> Result<TySnapshot<'a>, SnapshotError> {
        let (image, _) = self.snapshot_with_remap()?;
        Ok(image)
    }

    /// Translate local handles before storing roots alongside the image.
    pub fn snapshot_with_remap(&self) -> Result<(TySnapshot<'a>, crate::TyRemap<'a>), SnapshotError> {
        with alloc = self.allocator() { self.write_snapshot() }
    }

    fn write_snapshot(&self) -> Result<(TySnapshot<'a>, crate::TyRemap<'a>), SnapshotError>
    using alloc: Alloc<'a>
    {
        let (arena, depths, remap) = self.canonical().map_err(SnapshotError::Conflict)?;
        let mut out = TySnapshot(Vec::new(), alloc);
        out.0.extend_from_slice(MAGIC);
        out.0.extend_from_slice(&VERSION.to_le_bytes());
        out.0.extend_from_slice(&narrow(WIDTH.len())?.to_le_bytes());
        out.0.resize(HEADER, 0);
        let mut start = HEADER;
        let counts = [arena.type_count(), arena.re.len(), arena.ct.len(), arena.list_start.len()];
        for tag in 0..=TAG_LIST {
            for i in 0..narrow(counts[ix(tag)])? {
                let n = Node(i << 2 | tag);
                let (mut k, a, b) = arena.raw(n);
                // Cache the list's classes so a shared signature is checked once.
                let mut classes = 0;
                if let Some(l) = n.as_list() {
                    k = arena.props.summaries[ix(i)].encode();
                    for arg in arena.list(l) {
                        let node = arg.node();
                        classes |= arg_class(node.tag(), arena.raw(node).0);
                    }
                }
                out.0.extend_from_slice(&[k, classes]);
                out.0.extend_from_slice(&arena.node_flags(n).bits().to_le_bytes());
                for value in [a, b, depths.get(n)] {
                    out.0.extend_from_slice(&value.to_le_bytes());
                }
            }
            start = out.finish_section(ix(tag), start)?;
        }
        for arg in arena.pool.iter() {
            out.0.extend_from_slice(&arg.bits().to_le_bytes());
        }
        start = out.finish_section(ARGS, start)?;
        let mut offset = 0u32;
        for i in 0..narrow(arena.ty_slice_count())? {
            let len = narrow(arena.ty_slice(TyListId(i)).len())?;
            out.0.extend_from_slice(&offset.to_le_bytes());
            out.0.extend_from_slice(&len.to_le_bytes());
            offset = offset.checked_add(len).ok_or(Bounds)?;
        }
        start = out.finish_section(SLICES, start)?;
        for i in 0..narrow(arena.ty_slice_count())? {
            for t in arena.ty_slice(TyListId(i)) {
                out.0.extend_from_slice(&t.index().to_le_bytes());
            }
        }
        start = out.finish_section(TYPES, start)?;
        for item in arena.items.iter() {
            out.0.extend_from_slice(&item.0.0);
        }
        start = out.finish_section(ITEMS, start)?;
        for scalar in arena.scalars.iter() {
            out.0.extend_from_slice(&scalar.to_le_bytes());
        }
        start = out.finish_section(SCALARS, start)?;
        let props = arena.props();
        let stride = plane_bytes(arena.type_count());
        for plane in 0..PLANES {
            let mut remaining = stride;
            for value in props.words(plane) {
                let take = remaining.min(8);
                out.0.extend_from_slice(&value.to_le_bytes()[..take]);
                remaining -= take;
            }
            debug_assert_eq!(remaining, 0);
        }
        out.finish_section(BITS, start)?;
        let digest = ContentId::of(DOMAIN, &out.0);
        out.0.extend_from_slice(&digest.0);
        Ok((out, remap))
    }
}

/// Borrowed little-endian words. A homogeneous slice stores bare Ty indices,
/// an argument list stores tagged Node bits. No alignment-dependent casts.
#[derive(Clone, Copy, Debug)]
pub struct SnapshotWords<'a>(&'a [u8]);

impl<'a> SnapshotWords<'a> {
    pub fn as_bytes(self) -> &'a [u8] {
        self.0
    }

    pub fn len(self) -> usize {
        self.0.len() / 4
    }

    pub fn is_empty(self) -> bool {
        self.0.is_empty()
    }

    pub fn get(self, i: usize) -> Option<u32> {
        if i < self.len() { Some(word(self.0, i * 4)) } else { None }
    }

    pub fn iter(self) -> impl Iterator<Item = u32> + 'a {
        self.0.chunks_exact(4).map(|bytes| word(bytes, 0))
    }
}

#[derive(Clone, Copy)]
pub struct TySnapshotView<'a> {
    bytes: &'a [u8],
    sections: [&'a [u8]; WIDTH.len()],
}

impl<'a> TySnapshotView<'a> {
    pub fn from_bytes(bytes: &'a [u8]) -> Result<Self, SnapshotError> {
        if bytes.len() < HEADER + 32 {
            return Err(Bounds);
        }
        if &bytes[..8] != MAGIC {
            return Err(SnapshotError::Magic);
        }
        if word(bytes, 8) != VERSION || ix(word(bytes, 12)) != WIDTH.len() {
            return Err(SnapshotError::Version);
        }
        let (body, digest) = bytes.split_at(bytes.len() - 32);
        narrow(body.len())?;
        let mut sections = [&bytes[..0]; WIDTH.len()];
        let mut cursor = HEADER;
        for section in 0..WIDTH.len() {
            let start = ix(word(body, 16 + section * 8));
            let count = ix(word(body, 20 + section * 8));
            if start % 16 != 0 {
                return Err(SnapshotError::Alignment);
            }
            if start != cursor {
                return Err(Bounds);
            }
            let end = start.checked_add(count.checked_mul(WIDTH[section]).ok_or(Bounds)?).ok_or(Bounds)?;
            sections[section] = body.get(start..end).ok_or(Bounds)?;
            cursor = align(end)?;
            if body.get(end..cursor).ok_or(Bounds)?.iter().any(|&b| b != 0) {
                return Err(SnapshotError::Padding);
            }
        }
        if cursor != body.len() {
            return Err(Bounds);
        }
        if &ContentId::of(DOMAIN, body).0[..] != digest {
            return Err(SnapshotError::Digest);
        }
        let view = Self { bytes, sections };
        view.verify()?;
        Ok(view)
    }

    pub fn as_bytes(&self) -> &'a [u8] {
        self.bytes
    }

    fn count(&self, section: usize) -> usize {
        self.sections[section].len() / WIDTH[section]
    }

    pub fn type_count(&self) -> usize {
        self.count(ix(TAG_TY))
    }

    pub fn ty_slice_count(&self) -> usize {
        self.count(SLICES)
    }

    pub fn ty_at(&self, i: u32) -> Option<Ty> {
        if ix(i) < self.type_count() { Some(Ty(i)) } else { None }
    }

    pub fn node_at(&self, bits: u32) -> Option<Node> {
        if ix(bits >> 2) < self.count(ix(bits & 3)) { Some(Node(bits)) } else { None }
    }

    fn row(&self, n: Node) -> &'a [u8] {
        let start = ix(n.index()) * 16;
        &self.sections[ix(n.tag())][start..start + 16]
    }

    pub fn raw(&self, n: Node) -> (u8, u32, u32) {
        let r = self.row(n);
        (if n.tag() == TAG_LIST { 0 } else { r[0] }, word(r, 4), word(r, 8))
    }

    pub fn ty_kind(&self, t: Ty) -> crate::TyKind {
        let (k, a, b) = self.raw(t.node());
        Tys::decode_ty(k, a, b, |i| self.scalar(i))
    }

    pub fn const_kind(&self, c: Const) -> crate::ConstKind {
        let (k, a, b) = self.raw(c.node());
        Tys::decode_const(k, a, b, |i| self.scalar(i))
    }

    pub fn flags(&self, n: Node) -> Flags {
        let r = self.row(n);
        Flags(u16::from_le_bytes([r[2], r[3]]))
    }

    pub fn item_key(&self, def: Def) -> ItemKey {
        let at = ix(def.index()) * 32;
        let mut key = [0; 32];
        key.copy_from_slice(&self.sections[ITEMS][at..at + 32]);
        ItemKey(ContentId(key))
    }

    pub fn def_at(&self, i: u32) -> Option<Def> {
        if ix(i) < self.count(ITEMS) { Some(Def(i)) } else { None }
    }

    pub fn scalar(&self, i: u32) -> u128 {
        let at = ix(i) * 16;
        let mut value = [0; 16];
        value.copy_from_slice(&self.sections[SCALARS][at..at + 16]);
        u128::from_le_bytes(value)
    }

    pub fn list(&self, id: List) -> SnapshotWords<'a> {
        let (_, start, len) = self.raw(id.node());
        SnapshotWords(&self.sections[ARGS][ix(start) * 4..(ix(start) + ix(len)) * 4])
    }

    pub fn ty_list_at(&self, i: u32) -> Option<TyListId> {
        if ix(i) < self.ty_slice_count() { Some(TyListId(i)) } else { None }
    }

    pub fn ty_slice(&self, id: TyListId) -> SnapshotWords<'a> {
        let at = ix(id.index()) * 8;
        let start = ix(word(self.sections[SLICES], at));
        let len = ix(word(self.sections[SLICES], at + 4));
        SnapshotWords(&self.sections[TYPES][start * 4..(start + len) * 4])
    }

    fn bit(&self, plane: usize, ty: Ty) -> bool {
        let i = ix(ty.index());
        assert!(i < self.type_count());
        self.sections[BITS][plane * plane_bytes(self.type_count()) + i / 8] & (1 << (i % 8)) != 0
    }

    pub fn has_params(&self, ty: Ty) -> bool { self.bit(0, ty) }
    pub fn has_infer(&self, ty: Ty) -> bool { self.bit(1, ty) }
    pub fn is_primitive(&self, ty: Ty) -> bool { self.bit(2, ty) }
    pub fn is_copy(&self, ty: Ty) -> bool { self.bit(Prop::IS_COPY.plane(), ty) }
    pub fn is_sized(&self, ty: Ty) -> bool { self.bit(Prop::IS_SIZED.plane(), ty) }
    pub fn is_uninhabited(&self, ty: Ty) -> bool { self.bit(Prop::IS_UNINHABITED.plane(), ty) }
    pub fn needs_drop(&self, ty: Ty) -> bool { self.bit(Prop::NEEDS_DROP.plane(), ty) }

    pub fn prop_state(&self, ty: Ty, prop: Prop) -> PropState {
        let p = prop.plane();
        let Some(state) = PropState::from_bits(self.bit(p, ty), self.bit(p + 1, ty)) else {
            unreachable!("verified property")
        };
        state
    }

    fn depth(&self, n: Node) -> u32 {
        word(self.row(n), 12)
    }

    fn verify(&self) -> Result<(), SnapshotError> {
        for (tag, min) in PRESETS.iter().enumerate() {
            if self.count(tag) < ix(*min) || self.count(tag) > ix(MOST_ROWS) + 1 {
                return Err(Bounds);
            }
        }
        let stride = plane_bytes(self.type_count());
        if self.sections[BITS].len() != stride * PLANES {
            return Err(Bounds);
        }
        let used = self.type_count() % 8;
        if used != 0 {
            for plane in 0..PLANES {
                if self.sections[BITS][(plane + 1) * stride - 1] >> used != 0 {
                    return Err(SnapshotError::Padding);
                }
            }
        }
        for i in 1..narrow(self.count(ITEMS))? {
            if self.item_key(Def(i - 1)) >= self.item_key(Def(i)) {
                return Err(Order);
            }
        }
        for i in 1..narrow(self.count(SCALARS))? {
            if self.scalar(i - 1) >= self.scalar(i) {
                return Err(Order);
            }
        }
        self.verify_lists(false)?;
        self.verify_lists(true)?;
        for tag in 0..=TAG_CONST {
            let mut previous = None;
            for i in 0..narrow(self.count(ix(tag)))? {
                let n = Node(i << 2 | tag);
                let (k, a, b) = self.raw(n);
                if self.row(n)[1] != 0 {
                    return Err(SnapshotError::Padding);
                }
                if !kind::valid(tag, k) {
                    return Err(Kind);
                }
                let (desc, bound, presets) = match tag {
                    TAG_TY => (kind::ty_d(k), k == ty::BOUND, Ty::PRESET),
                    TAG_REGION => (kind::re_d(k), k == re::BOUND, Region::PRESET),
                    TAG_CONST => (kind::ct_d(k), k == ct::BOUND, Const::PRESET),
                    _ => return Err(Kind),
                };
                let mut flags = if bound { Flags::bound(desc.flags, a) } else { Flags::of(desc.flags) };
                let mut depth = 0;
                for (role, value, second) in [(desc.a, a, false), (desc.b, b, true)] {
                    match role {
                        Role::None if value != 0 => return Err(SnapshotError::Padding),
                        Role::Def if ix(value) >= self.count(ITEMS) => return Err(Reference),
                        Role::Scalar if ix(value) >= self.count(SCALARS) => return Err(Reference),
                        Role::Child => {
                            let child = self.node_at(value).ok_or(Reference)?;
                            if !child_class(tag, k, second, child.tag()) {
                                return Err(Reference);
                            }
                            if child.tag() == TAG_LIST {
                                self.verify_list_use(tag, k, List(child.index()))?;
                            } else if child.tag() == TAG_TY && arg_class(TAG_TY, self.row(child)[0]) != 1 << TAG_TY {
                                return Err(Reference);
                            }
                            flags = flags.with_child(self.flags(child), desc.binder);
                            depth = depth.max(self.depth(child));
                        }
                        Role::None | Role::Raw | Role::Def | Role::Scalar => {}
                    }
                }
                // Aliases relate two terms of the same sort. Only WellFormed
                // accepts an arbitrary argument (including a lifetime).
                if tag == TAG_TY && matches!(k, ty::P_PROJECTION | ty::P_NORMALIZES_TO | ty::P_ALIAS_EQ | ty::P_ALIAS_SUB) {
                    let lhs = Node(a);
                    let rhs = Node(b);
                    let is_alias = |term: Node| {
                        let head = self.row(term)[0];
                        if term.tag() == TAG_TY { kind::is_alias(head) } else { head == ct::UNEVALUATED }
                    };
                    let either = matches!(k, ty::P_ALIAS_EQ | ty::P_ALIAS_SUB);
                    if lhs.tag() != rhs.tag() || !(is_alias(lhs) || (either && is_alias(rhs))) {
                        return Err(Reference);
                    }
                }
                if flags != self.flags(n) {
                    return Err(Properties);
                }
                if i < presets {
                    if self.depth(n) != 0 || (k, a, b) != preset(tag, i) {
                        return Err(Order);
                    }
                } else {
                    let key = (depth.checked_add(1).ok_or(Order)?, k, a, b);
                    if key.0 != self.depth(n) || previous.is_some_and(|prev| prev >= key) {
                        return Err(Order);
                    }
                    previous = Some(key);
                    match tag {
                        TAG_TY => match k {
                            ty::BOOL | ty::CHAR | ty::STR | ty::NEVER | ty::ERROR
                            | ty::INT | ty::UINT | ty::FLOAT => return Err(Kind),
                            ty::TUPLE if a == List::EMPTY.node().bits() => return Err(Order),
                            ty::SUB_BYTE_INT if SubByteInt::of_code(a).is_none() => return Err(Kind),
                            ty::SMALL_FLOAT if !(1..=3).contains(&a) => return Err(Kind),
                            ty::FN_PTR => {
                                let header = FnHeader(b);
                                // bound_vars reads the 11-bit field, so it always fits.
                                let plain = FnHeader::new(
                                    header.abi(), header.is_unsafe(), header.c_variadic(), header.bound_vars(),
                                );
                                if header.declared_effects().is_none() && header != plain {
                                    return Err(SnapshotError::Padding);
                                }
                            }
                            _ => {}
                        },
                        TAG_REGION if matches!(k, re::STATIC | re::ERASED | re::ERROR) => return Err(Order),
                        TAG_CONST if k == ct::ERROR => return Err(Order),
                        _ => {}
                    }
                }
                if let Some(t) = n.as_ty() {
                    if self.has_params(t) != flags.has(Flags::PARAM)
                        || self.has_infer(t) != flags.has(Flags::INFER)
                        || self.is_primitive(t) != primitive(k, a)
                    {
                        return Err(Properties);
                    }
                    for prop in Prop::ALL {
                        if self.bit(prop.plane(), t) && self.bit(prop.plane() + 1, t) {
                            return Err(Properties);
                        }
                    }
                }
            }
        }
        // Decode only after checking every reference, including scalar indices
        // in child const rows, and excluding contradictory bit pairs.
        self.verify_facts()
    }

    fn facts(&self, t: Ty) -> Facts {
        Prop::ALL.map(|prop| self.prop_state(t, prop))
    }

    fn verify_facts(&self) -> Result<(), SnapshotError> {
        for i in 0..narrow(self.count(ix(TAG_LIST)))? {
            let mut summary = Summary::EMPTY;
            for bits in self.list(List(i)).iter() {
                summary.add(match Node(bits).as_ty() {
                    Some(t) => self.facts(t),
                    None => [PropState::Unknown; 4],
                });
            }
            if self.row(List(i).node())[0] != summary.encode() {
                return Err(Properties);
            }
        }
        for i in 0..narrow(self.type_count())? {
            let (required, _) = derive(
                self.ty_kind(Ty(i)),
                |list| Summary::decode(self.row(list.node())[0]),
                |t| self.facts(t),
                |c| self.const_kind(c),
            );
            for (expected, actual) in required.into_iter().zip(self.facts(Ty(i))) {
                if expected != PropState::Unknown && expected != actual {
                    return Err(Properties);
                }
            }
        }
        Ok(())
    }

    // Spans, class masks and element references were checked once in verify_lists.
    fn verify_list_use(&self, tag: u32, k: u8, list: List) -> Result<(), SnapshotError> {
        let classes = self.row(list.node())[1];
        let generic: u8 = (1 << TAG_TY) | (1 << TAG_REGION) | (1 << TAG_CONST);
        let allowed = match (tag, k) {
            (TAG_TY, ty::FN_PTR) if list == List::EMPTY => return Err(Reference),
            (TAG_TY, ty::FN_PTR | ty::RECORD | ty::TUPLE | ty::UNION) => 1 << TAG_TY,
            (TAG_TY, ty::DYNAMIC) => EXISTENTIAL,
            (TAG_TY, ty::PAT) => 1 << TAG_CONST,
            (TAG_TY, ty::P_TRAIT | ty::P_NOT_TRAIT) => {
                let first = self.list(list).get(0).ok_or(Reference)?;
                if Node(first).tag() != TAG_TY {
                    return Err(Reference);
                }
                generic
            }
            (TAG_TY, ty::EX_PROJECTION) => {
                let args = self.list(list);
                if args.is_empty() || Node(args.get(args.len() - 1).ok_or(Reference)?).tag() == TAG_REGION {
                    return Err(Reference);
                }
                generic
            }
            _ => generic,
        };
        if classes & !allowed != 0 {
            return Err(Reference);
        }
        Ok(())
    }

    fn verify_lists(&self, homogeneous: bool) -> Result<(), SnapshotError> {
        let (rows, pool) = if homogeneous { (SLICES, TYPES) } else { (ix(TAG_LIST), ARGS) };
        if self.count(rows) == 0 {
            return Err(Bounds);
        }
        let mut cursor = 0u32;
        let mut previous: Option<(u32, SnapshotWords<'_>)> = None;
        for i in 0..narrow(self.count(rows))? {
            let n = List(i).node();
            let (start, len) = if homogeneous {
                let at = ix(i) * 8;
                (word(self.sections[rows], at), word(self.sections[rows], at + 4))
            } else {
                let r = self.row(n);
                (word(r, 4), word(r, 8))
            };
            if start != cursor || (len == 0) != (i == 0) {
                return Err(Order);
            }
            cursor = cursor.checked_add(len).ok_or(Bounds)?;
            if ix(cursor) > self.count(pool) {
                return Err(Bounds);
            }
            let words = SnapshotWords(&self.sections[pool][ix(start) * 4..ix(cursor) * 4]);
            let mut depth = 0;
            let mut flags = Flags::default();
            let mut classes = 0;
            for bits in words.iter() {
                if homogeneous {
                    self.ty_at(bits).ok_or(Reference)?;
                } else {
                    let arg = self.node_at(bits).ok_or(Reference)?;
                    if arg.tag() == TAG_LIST {
                        return Err(Reference);
                    }
                    depth = depth.max(self.depth(arg).checked_add(1).ok_or(Order)?);
                    classes |= arg_class(arg.tag(), self.row(arg)[0]);
                    flags = flags.with_child(self.flags(arg), false);
                }
            }
            if !homogeneous && (self.depth(n) != depth || self.flags(n) != flags || self.row(n)[1] != classes) {
                return Err(Reference);
            }
            if let Some((d, prev)) = previous {
                if depth < d || (depth == d && !prev.iter().cmp(words.iter()).is_lt()) {
                    return Err(Order);
                }
            }
            previous = Some((depth, words));
        }
        if ix(cursor) != self.count(pool) {
            return Err(Bounds);
        }
        Ok(())
    }
}

// Called only for Role::Child. Generic argument positions accept all non-list tags.
fn child_class(tag: u32, k: u8, second: bool, child: u32) -> bool {
    if tag == TAG_CONST {
        return child == if second { TAG_LIST } else { TAG_TY };
    }
    let expected = match k {
        ty::ARRAY => if second { TAG_CONST } else { TAG_TY },
        ty::REF | ty::REF_MUT | ty::OUT_REF | ty::P_TYPE_OUTLIVES => if second { TAG_REGION } else { TAG_TY },
        ty::DYNAMIC => if second { TAG_REGION } else { TAG_LIST },
        ty::PAT => if second { TAG_LIST } else { TAG_TY },
        ty::SLICE | ty::PTR | ty::PTR_MUT | ty::P_SUBTYPE | ty::P_COERCE | ty::P_ALIAS_SUB => TAG_TY,
        ty::P_REGION_OUTLIVES => TAG_REGION,
        ty::P_CONST_HAS_TYPE => if second { TAG_TY } else { TAG_CONST },
        ty::P_CONST_EVALUATABLE | ty::P_CONST_EQUATE => TAG_CONST,
        ty::P_WELL_FORMED => return child != TAG_LIST,
        ty::P_PROJECTION | ty::P_ALIAS_EQ | ty::P_NORMALIZES_TO => return matches!(child, TAG_TY | TAG_CONST),
        _ => TAG_LIST,
    };
    child == expected
}

impl TySnapshotView<'_> {
    /// Materialize only when more interning is needed. Merge the four sorted
    /// classes by depth, preserving the image's ids without a relocation table.
    pub fn to_tys_in<'b>(&self, alloc: blaze_own::Alloc<'b>) -> Result<Tys<'b>, SnapshotError> {
        let mut out = Tys::with_capacity_in(self.type_count(), alloc);
        for i in 0..narrow(self.count(ITEMS))? {
            out.def(self.item_key(Def(i)));
        }
        for i in 0..narrow(self.count(SCALARS))? {
            out.scalar(self.scalar(i));
        }
        let mut next = [0u32; 4];
        loop {
            let mut first = None;
            for tag in 0..=TAG_LIST {
                let i = next[ix(tag)];
                if ix(i) < self.count(ix(tag)) {
                    let n = Node(i << 2 | tag);
                    let key = (self.depth(n), n);
                    if first.map_or(true, |best| key < best) {
                        first = Some(key);
                    }
                }
            }
            let Some((_, n)) = first else { break };
            let new = if let Some(l) = n.as_list() {
                let mark = out.list_mark();
                for bits in self.list(l).iter() {
                    out.list_push(Arg(bits));
                }
                out.list_finish(mark).node()
            } else {
                let (k, a, b) = self.raw(n);
                out.intern_node(n.tag(), k, a, b)
            };
            if new != n {
                return Err(Order);
            }
            if let Some(t) = n.as_ty() {
                for prop in Prop::ALL {
                    let answer = self.prop_state(t, prop);
                    if answer != PropState::Unknown && answer != out.prop_state(t, prop) {
                        out.set_prop(t, prop, answer == PropState::True).map_err(SnapshotError::Conflict)?;
                    }
                }
            }
            next[ix(n.tag())] += 1;
        }
        let mut members = guard(Vec::new(), alloc);
        for i in 0..narrow(self.ty_slice_count())? {
            members.0.clear();
            for index in self.ty_slice(TyListId(i)).iter() {
                with alloc = alloc { members.0.push(Ty(index)); }
            }
            if out.intern_ty_slice(members.0.as_slice()).index() != i {
                return Err(Order);
            }
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        BITS, ContentId, Const, DOMAIN, FnHeader, HEADER, InternPool, InternPoolView, ItemKey,
        List, PoolSnapshotError, Prop, Reference, Region, SnapshotError, TAG_TY, TYPES, Ty,
        TyListId, TySnapshotView, Tys, ix, plane_bytes, ty, word,
    };
    use crate::{Mutability, TyInterner};
    use blaze_own::testing::heap;

    #[test]
    fn pool_snapshot_borrows_even_at_odd_addresses() -> Result<(), PoolSnapshotError> {
        use crate::unified::{PoolTyRef, WordsRef};
        #[repr(align(16))]
        struct Page([u8; 256]);
        let alloc = heap().alloc();
        let mut pool = InternPool::new_in(alloc);
        let empty = pool.encode_flat_aligned(alloc);
        assert!(InternPoolView::open_verified(&empty)?.is_empty());
        let child = pool.intern_ty_primitive(7);
        let node = pool.intern_ty_node(9, &[child], &[0x1234_5678, u32::MAX]);
        pool.intern_bytes(child, b"abcde");
        let (image, ids) = pool.encode_snapshot_with_remap(alloc);
        assert_eq!(pool.encode_flat_aligned(alloc).as_slice(), image.as_slice());
        let mut page = Page([0; 256]);
        for offset in [0, 1, 2, 3, 7] {
            let bytes = &mut page.0[offset..offset + image.len()];
            bytes.copy_from_slice(&image);
            let view = InternPoolView::open_verified(bytes)?;
            let id = crate::PoolTyId::from_raw(ids[node.index()].raw());
            let PoolTyRef::Node { kind: 9, children, data: WordsRef::Le(data) } = view.ty(id) else {
                panic!("expected mapped node");
            };
            assert_eq!(view.ty_list(children).get(0), Some(ids[child.index()].raw()));
            // BZIN01's fourth section holds the node header and its data words.
            let start = ix(word(bytes, 40)) + (ix(view.payload(id.intern_id())) + 3) * 4;
            assert_eq!(data.as_ptr(), bytes[start..].as_ptr());
            assert_eq!(data, &[0x78, 0x56, 0x34, 0x12, 255, 255, 255, 255]);
            let restored = InternPool::from_snapshot(view, alloc);
            assert_eq!(restored.encode_flat_aligned(alloc).as_slice(), image.as_slice());
            assert!(InternPoolView::open_verified(&bytes[..bytes.len() - 1]).is_err());
            bytes[8..12].copy_from_slice(&1u32.to_be_bytes());
            assert_eq!(InternPoolView::open_verified(bytes).err(), Some(PoolSnapshotError::Version));
            bytes[0] ^= 1;
            assert_eq!(InternPoolView::open_verified(bytes).err(), Some(PoolSnapshotError::Magic));
        }
        Ok(())
    }

    fn add(t: &mut TyInterner<'_>, key: u8) -> (Ty, TyListId) {
        let def = t.def(ItemKey(ContentId([key; 32])));
        let param = t.param(u32::from(key));
        let region = t.re_late_param(def, 0);
        let len = t.const_value(Ty::uint(crate::UintTy::U128), u128::from(key) << 80);
        let args = t.mk_list(&[param.arg(), region.arg(), len.arg()]);
        let adt = t.adt(def, args);
        let r = t.reference(region, adt, Mutability::Not);
        let a = t.array_n(adt, 4);
        let pair = t.tuple_of(&[a, r]);
        assert_eq!(pair, t.tuple_of(&[a, r]));
        assert!(t.set_prop(adt, Prop::IS_COPY, true).is_ok());
        assert!(t.is_copy(pair));
        let list = t.intern_ty_slice(&[pair, adt, Ty::BOOL]);
        assert_eq!(list, t.intern_ty_slice(&[pair, adt, Ty::BOOL]));
        assert_eq!(t.ty_slice(list), &[pair, adt, Ty::BOOL]);
        (pair, list)
    }

    #[test]
    fn partition_order_does_not_change_the_image() -> Result<(), SnapshotError> {
        let alloc = heap().alloc();
        let mut all = Tys::new_in(alloc);
        assert_eq!(all.intern_ty_slice(&[]), TyListId::EMPTY);
        assert!(all.ty_slice(TyListId::EMPTY).is_empty());
        for key in 0..12 {
            add(&mut all, key);
        }
        let image = all.snapshot()?;
        let view = image.view()?;
        assert_eq!(view.ty_slice_count(), 13);
        assert_eq!(view.item_key(view.def_at(0).ok_or(Reference)?), ItemKey(ContentId([0; 32])));
        assert_eq!(view.scalar(0), 0);
        for i in 1..13 {
            let list = view.ty_slice(view.ty_list_at(i).ok_or(Reference)?);
            let pair = view.ty_at(list.get(0).ok_or(Reference)?).ok_or(Reference)?;
            assert_eq!(list.get(2), Some(Ty::BOOL.index()));
            assert_eq!(list.get(3), None);
            assert!(view.has_params(pair) && view.is_copy(pair));
        }
        let restored = view.to_tys_in(alloc)?;
        assert_eq!(restored.snapshot()?.as_bytes(), image.as_bytes());
        for partitions in 1..=5 {
            let mut target = TyInterner::new_in(alloc);
            for lane in (0..partitions).rev() {
                let mut worker = TyInterner::new_in(alloc);
                for key in (0..12).rev() {
                    if key % partitions == lane {
                        add(&mut worker, key);
                    }
                }
                let (shared, list) = add(&mut worker, 0);
                let map = worker.merge_into(&mut target).map_err(SnapshotError::Conflict)?;
                assert_eq!(target.ty_slice(map.ty_list(list))[0], map.ty(shared));
                assert_eq!(add(&mut target, 0).0, map.ty(shared));
            }
            assert_eq!(target.type_count(), all.type_count());
            assert_eq!(target.snapshot()?.as_bytes(), image.as_bytes());
        }
        Ok(())
    }

    #[test]
    fn worker_handles_translate_to_the_same_canonical_rows() -> Result<(), SnapshotError> {
        let alloc = heap().alloc();
        let mut left = Tys::new_in(alloc);
        let mut right = Tys::new_in(alloc);
        let (pair, slice) = add(&mut left, 9);
        add(&mut right, 1);
        let forward = Tys::merge_partitions_in(&[&left, &right], alloc).map_err(SnapshotError::Conflict)?;
        let mut reverse = Tys::merge_partitions_in(&[&right, &left], alloc).map_err(SnapshotError::Conflict)?;
        let map = left.merge_into(&mut reverse).map_err(SnapshotError::Conflict)?;
        let (image, remap) = reverse.snapshot_with_remap()?;
        let ty = map.ty(pair);
        let list = map.ty_list(slice);
        assert_eq!(forward.ty_slice(list), reverse.ty_slice(list));
        assert_eq!(forward.ty_kind(ty), reverse.ty_kind(ty));
        let view = image.view()?;
        assert_eq!(view.ty_slice(remap.ty_list(list)).get(0), Some(remap.ty(ty).index()));
        Ok(())
    }

    #[test]
    fn deeply_shared_terms_use_no_recursive_walk() -> Result<(), SnapshotError> {
        let alloc = heap().alloc();
        let mut t = Tys::new_in(alloc);
        let mut root = t.param(0);
        for _ in 0..4096 {
            root = t.tuple_of(&[root, root]);
        }
        t.set_markers(root, 17);
        let (image, map) = t.snapshot_with_remap()?;
        let view = image.view()?;
        assert!(view.has_params(map.ty(root)));
        assert_eq!(t.markers(root), 17);
        assert_eq!(view.type_count(), t.type_count());
        Ok(())
    }

    #[test]
    fn alias_predicates_require_matching_terms_and_projection_heads() -> Result<(), SnapshotError> {
        let mut t = Tys::new_in(heap().alloc());
        let def = t.def(ItemKey(ContentId([7; 32])));
        let alias = t.alias(crate::AliasKind::Projection, def, List::EMPTY);
        let konst = t.const_unevaluated(def, List::EMPTY);
        t.pred_projection(alias.arg(), Ty::BOOL.arg());
        t.pred_normalizes_to(konst.arg(), Const::ERROR.arg());
        t.pred_alias_eq(Ty::BOOL.arg(), alias.arg());
        t.pred_alias_sub(alias, Ty::BOOL);
        t.pred_well_formed(Region::STATIC.arg());
        t.snapshot()?.view()?;

        for k in [ty::P_PROJECTION, ty::P_NORMALIZES_TO, ty::P_ALIAS_EQ] {
            for rhs in [Const::ERROR.arg(), Region::STATIC.arg()] {
                let mut bad = Tys::new_in(heap().alloc());
                let def = bad.def(ItemKey(ContentId([7; 32])));
                let lhs = bad.alias(crate::AliasKind::Projection, def, List::EMPTY);
                bad.intern_node(TAG_TY, k, lhs.node().bits(), rhs.bits());
                assert_eq!(bad.snapshot()?.view().err(), Some(Reference));
            }
        }
        for k in [ty::P_PROJECTION, ty::P_NORMALIZES_TO, ty::P_ALIAS_EQ, ty::P_ALIAS_SUB] {
            let mut bad = Tys::new_in(heap().alloc());
            bad.intern_node(TAG_TY, k, Ty::BOOL.node().bits(), Ty::CHAR.node().bits());
            assert_eq!(bad.snapshot()?.view().err(), Some(Reference));
        }
        Ok(())
    }

    #[test]
    fn resealed_signatures_must_match_their_list_roles() -> Result<(), SnapshotError> {
        let mut t = Tys::new_in(heap().alloc());
        let def = t.def(ItemKey(ContentId([8; 32])));
        let auto = t.ex_auto(def);
        let preds = t.mk_ty_list(&[auto]);
        let object = t.dynamic(preds, Region::STATIC);
        let sig = t.mk_ty_list(&[Ty::BOOL]);
        let pointer = t.fn_ptr(sig, FnHeader::RUST);
        let (mut image, map) = t.snapshot_with_remap()?;
        image.view()?;
        let ptr = HEADER + ix(map.ty(pointer).index()) * 16;
        let obj = HEADER + ix(map.ty(object).index()) * 16;
        let bytes = &mut image.0[..];
        let end = bytes.len() - 32;
        for (at, value, expected) in [
            (ptr + 4, List::EMPTY.node().bits(), Reference),
            (ptr + 4, map.node(preds.node()).bits(), Reference),
            (obj + 4, map.node(sig.node()).bits(), Reference),
            (ptr + 8, 1 << 11, SnapshotError::Padding),
        ] {
            let original = word(bytes, at);
            bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
            let digest = ContentId::of(DOMAIN, &bytes[..end]);
            bytes[end..].copy_from_slice(&digest.0);
            assert_eq!(TySnapshotView::from_bytes(bytes).err(), Some(expected));
            bytes[at..at + 4].copy_from_slice(&original.to_le_bytes());
        }
        Ok(())
    }

    #[test]
    fn rejects_truncation_corruption_and_resealed_bad_sections() -> Result<(), SnapshotError> {
        let mut t = Tys::new_in(heap().alloc());
        add(&mut t, 1);
        let mut image = t.snapshot()?;
        let bytes = &mut image.0[..];
        for end in 0..bytes.len() {
            assert!(TySnapshotView::from_bytes(&bytes[..end]).is_err());
        }
        let end = bytes.len() - 32;
        bytes[end] ^= 1;
        assert!(matches!(TySnapshotView::from_bytes(bytes), Err(SnapshotError::Digest)));
        let types = ix(word(bytes, 16 + TYPES * 8));
        let props = ix(word(bytes, 16 + BITS * 8));
        let stride = plane_bytes(t.type_count());
        for (at, mask) in [
            (0, 1), (8, 1), (16, 1), (20, 128), (HEADER, 1), (HEADER + 1, 1),
            (types + 3, 128), (types + 12, 1), (props, 1),
            (props + Prop::IS_COPY.plane() * stride, 1),
            (props + (Prop::IS_COPY.plane() + 1) * stride, 1),
        ] {
            bytes[at] ^= mask;
            let digest = ContentId::of(DOMAIN, &bytes[..end]);
            bytes[end..].copy_from_slice(&digest.0);
            assert!(TySnapshotView::from_bytes(bytes).is_err(), "accepted change at {at}");
            bytes[at] ^= mask;
        }
        Ok(())
    }
}
