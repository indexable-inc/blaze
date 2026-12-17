//! Small, exact keys over portable (region-erased) arguments. The cap is on
//! expanded occurrences, so even a cyclic table or an exponentially shared DAG
//! costs bounded work. A miss leaves validation to the normal importer.

use crate::StableHasher;
use crate::portable::{PNode, PTy, PTys, encode_pnode};
use crate::world::ImplHeader;

const NODES: usize = 16;

/// Prefix order. A tag determines the payload width and child count (explicit
/// for tuples and ADTs). No table offsets, list starts or pool numbers survive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Ground {
    bytes: [u8; 128],
    len: u8,
    structural: bool,
}

impl Ground {
    fn append(&mut self, bytes: &[u8]) -> Option<()> {
        let at = usize::from(self.len);
        let end = at.checked_add(bytes.len())?;
        self.bytes.get_mut(at..end)?.copy_from_slice(bytes);
        self.len = u8::try_from(end).ok()?;
        Some(())
    }

    pub(super) fn new(types: PTys<'_>, args: &[PTy]) -> Option<Self> {
        let (&first, rest) = args.split_first()?;
        Self::encode(types, first, rest)
    }

    fn encode(types: PTys<'_>, first: PTy, rest: &[PTy]) -> Option<Self> {
        if rest.len() >= NODES {
            return None;
        }
        let mut stack = [(first, false); NODES];
        // Const values are arguments and array lengths, never Self, the
        // target of a pointer, or an element type.
        let mut pending = rest.len() + 1;
        for (slot, &arg) in stack.iter_mut().zip(rest.iter().rev()) {
            *slot = (arg, true);
        }
        let mut key = Self { bytes: [0; 128], len: 0, structural: true };
        key.append(&[u8::try_from(pending).ok()?])?;
        for _ in 0..NODES {
            pending -= 1;
            let &(ty, allow_const) = stack.get(pending)?;
            let node = types.node(ty).ok()?;
            if !allow_const && matches!(node, PNode::ConstValue { .. }) {
                return None;
            }
            if matches!(node, PNode::Int(crate::IntTy::Bits(_)) | PNode::Uint(crate::UintTy::Bits(_))) {
                return None;
            }
            let encoded = encode_pnode(node);
            key.append(&[u8::try_from(encoded.tag).ok()?])?;
            match node {
                PNode::Bool | PNode::Char | PNode::Str | PNode::Never => {}
                PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) => key.append(&encoded.w.first()?.to_le_bytes())?,
                PNode::Tuple(list) | PNode::Adt(_, list) => {
                    if let PNode::Adt(item, _) = node {
                        key.structural = false;
                        key.append(&item.0.to_le_bytes())?;
                    }
                    let children = types.list(list).ok()?;
                    if children.len() > NODES - pending {
                        return None;
                    }
                    key.append(&[u8::try_from(children.len()).ok()?])?;
                    for &child in children.iter().rev() {
                        if child.0 >= ty.0 { return None; }
                        *stack.get_mut(pending)? = (child, matches!(node, PNode::Adt(..)));
                        pending += 1;
                    }
                }
                PNode::Ref(_, child) | PNode::Ptr(_, child) | PNode::Slice(child) | PNode::OutRef(child)
                | PNode::ConstValue { ty: child, .. } => {
                    if child.0 >= ty.0 { return None; }
                    if matches!(node, PNode::Ref(..) | PNode::Ptr(..)) {
                        key.append(&[u8::try_from(*encoded.w.first()?).ok()?])?;
                    }
                    if let PNode::ConstValue { bits, .. } = node {
                        if !matches!(types.node(child).ok()?, PNode::Bool | PNode::Char | PNode::Int(_)
                            | PNode::Uint(_) | PNode::Adt(..))
                        {
                            return None;
                        }
                        key.append(&bits.to_le_bytes())?;
                    }
                    *stack.get_mut(pending)? = (child, false);
                    pending += 1;
                }
                PNode::Array(elem, len) => {
                    if elem.0 >= ty.0 || len.0 >= ty.0 { return None; }
                    let PNode::ConstValue { ty, .. } = types.node(len).ok()? else { return None };
                    if types.node(ty).ok()? != PNode::Uint(crate::UintTy::Usize) {
                        return None;
                    }
                    *stack.get_mut(pending)? = (len, true);
                    *stack.get_mut(pending + 1)? = (elem, false);
                    pending += 2;
                }
                PNode::Infer | PNode::Error | PNode::Param(_) | PNode::ConstParam(_) | PNode::Alias { .. }
                | PNode::Opaque(..) | PNode::Closure { .. } | PNode::Coroutine { .. } | PNode::Future(..)
                | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Record(..) | PNode::Union(_) | PNode::Pat(..)
                | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_)
                | PNode::Foreign(_) => return None,
            }
            if pending == 0 {
                return Some(key);
            }
        }
        None
    }

    pub(super) fn matches_header(&self, h: &ImplHeader<'_>) -> bool {
        if h.generics != 0 || h.regions.is_some() {
            return false;
        }
        let Ok(rest) = h.types.list(h.trait_args.list()) else { return false };
        Self::encode(h.types, h.self_ty, rest) == Some(*self)
    }

    pub(super) fn structural(&self) -> bool {
        self.structural
    }

    pub(super) fn hash_into(&self, h: &mut StableHasher) {
        // Only append advances len, after checking the entire destination.
        if let Some(bytes) = self.bytes.get(..usize::from(self.len)) {
            *h = h.bytes(bytes);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Ground, NODES};
    use crate::portable::{PNode, PTy, PTys};
    use crate::ids::{ItemKey, List, Mutbl, UintTy};

    #[test]
    fn ground_identity_ignores_numbering_but_keeps_children_and_const_bits() {
        let a = [
            PNode::Uint(UintTy::Usize),
            PNode::ConstValue { ty: PTy(0), bits: 1 },
            PNode::Array(PTy(0), PTy(1)),
            PNode::Adt(ItemKey(7), List { start: 0, len: 1 }),
        ];
        let b = [
            PNode::Bool,
            a[0],
            PNode::ConstValue { ty: PTy(1), bits: 1 },
            PNode::Array(PTy(1), PTy(2)),
            PNode::Adt(ItemKey(7), List { start: 1, len: 1 }),
            PNode::ConstValue { ty: PTy(1), bits: (1u128 << 127) | 1 },
            PNode::Array(PTy(1), PTy(5)),
        ];
        let left = PTys::flat(&a, &[PTy(2)]);
        let right = PTys::flat(&b, &[PTy(0), PTy(3)]);
        let key = crate::tests::present(Ground::new(left, &[PTy(3)]));
        assert!(!key.structural());
        assert_eq!(Some(key), Ground::new(right, &[PTy(4)]));
        assert_ne!(Ground::new(right, &[PTy(3)]), Ground::new(right, &[PTy(6)]));
        assert_ne!(Ground::new(right, &[PTy(0), PTy(1)]), Ground::new(right, &[PTy(1), PTy(0)]));
    }

    #[test]
    fn open_cyclic_and_oversized_keys_bypass_the_cache() {
        for child in [PNode::Infer, PNode::Error, PNode::Param(0), PNode::ConstParam(0), PNode::Slice(PTy(0))] {
            let nodes = [child, PNode::Ref(Mutbl::Not, PTy(0))];
            assert_eq!(Ground::new(PTys::flat(&nodes, &[]), &[PTy(1)]), None);
        }
        let malformed = [PNode::Tuple(List { start: u32::MAX, len: 1 })];
        let bad = PTys::flat(&malformed, &[]);
        assert_eq!(Ground::new(bad, &[PTy(0)]), None);
        assert_eq!(Ground::new(bad, &[PTy(u32::MAX)]), None);
        assert_eq!(bad.list_slot(usize::MAX), None);
        let types = PTys::flat(&[PNode::Bool], &[]);
        assert_eq!(Ground::new(types, &[]), None);
        assert!(Ground::new(types, &[PTy(0); NODES]).is_some());
        assert_eq!(Ground::new(types, &[PTy(0); NODES + 1]), None);
    }
}
