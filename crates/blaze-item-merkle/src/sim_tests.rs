//! Unit tests and `blaze-sim` deterministic simulation tests (DST) with typed planted-bug
//! controls for `blaze-item-merkle`.
//!
//! Every test runs inside [`blaze_own::with_brand`] backed by [`blaze_own::testing::Counting`]
//! and asserts zero leaked blocks (`counting.assert_empty()`).

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;
use core::mem;

use blaze_id::{ContentId, ItemKey};
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::testing::{Counting, TestHeap};
use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedVec, replace_linear, with_brand};
use blaze_sim::{Broken, Config, Tape, check, controls};

use crate::node::{
    BodyDigest, EDGE_WIRE_SIZE, EdgeKind, ItemKind, ItemNodeInput, MerkleEdge, MerkleError,
    NODE_HEADER_SIZE, NodeDigest, VerifiedItemNode, alloc_vec, canonicalize_surface_text,
    encode_item_node, encode_item_node_planted,
};
use crate::plant::MerklePlant;
use crate::tree::{
    MerkleDiff, MerkleModuleTree, ModuleTreeRecord, TREE_ENTRY_WIRE_SIZE, TREE_HEADER_SIZE,
    TransitiveInvalidation, TreeDigest, TreeEntry, VerifiedModuleTree, diff_trees, try_diff_trees,
};

fn assert_ok<#[blaze::linear] T, E: fmt::Debug>(res: Result<T, E>) -> Option<T> {
    match res {
        Ok(val) => Some(val),
        Err(err) => {
            let ok = false;
            assert!(ok, "expected Ok, got Err({err:?})");
            None
        }
    }
}

fn assert_some<#[blaze::linear] T>(opt: Option<T>) -> Option<T> {
    match opt {
        Some(val) => Some(val),
        None => {
            let is_some = false;
            assert!(is_some, "expected Some, got None");
            None
        }
    }
}

fn replace_unmanaged<'id, T, A: Allocator>(
    #[blaze::consumes] slot: &mut UnmanagedVec<'id, T>,
    #[blaze::consumes] next: UnmanagedVec<'id, T>,
    alloc: &BrandedAlloc<'id, A>,
) {
    let old = replace_linear(slot, next);
    old.free(alloc);
}

fn copy_slice<'id, T: Clone, A: Allocator>(
    src: &[T],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, T>, MerkleError> {
    let mut out = LinearGuard::new(
        alloc_vec(alloc, src.len())?,
        move |v: UnmanagedVec<'id, T>| v.free(alloc),
    );
    out.try_extend_from_slice(alloc, src)
        .map_err(|_| MerkleError::AllocFailure)?;
    Ok(LinearGuard::dismiss(out))
}

/// Builds a deterministic portable [`ItemKey`] sharing `crate_tag` in its 8-byte crate prefix
/// (matching `ItemKey::crate_prefix` layout).
fn make_item_key(crate_tag: u8, item_id: u32) -> ItemKey {
    let mut raw = blaze_blake3::hash(&item_id.to_le_bytes());
    if let Some(prefix) = raw.get_mut(..8) {
        prefix.fill(crate_tag);
    }
    ItemKey(ContentId(raw))
}

#[inline]
fn hex_nibble(n: u8) -> u8 {
    match n & 0x0f {
        0 => b'0',
        1 => b'1',
        2 => b'2',
        3 => b'3',
        4 => b'4',
        5 => b'5',
        6 => b'6',
        7 => b'7',
        8 => b'8',
        9 => b'9',
        10 => b'a',
        11 => b'b',
        12 => b'c',
        13 => b'd',
        14 => b'e',
        _ => b'f',
    }
}

fn surface_tokens_bytes<'id, A: Allocator>(
    slot: u8,
    rev: u8,
    messy: bool,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, u8>, MerkleError> {
    let mut raw = LinearGuard::new(
        alloc_vec(alloc, 64)?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );
    let prefix: &[u8] = if messy {
        b"  // leading doc comment\n\tpub  /* nested /* block */ comment */  fn  "
    } else {
        b"pub fn "
    };
    raw.try_extend_from_slice(alloc, prefix)
        .map_err(|_| MerkleError::AllocFailure)?;
    let name = [
        b'i',
        hex_nibble(slot >> 4),
        hex_nibble(slot),
        b'_',
        b'r',
        hex_nibble(rev >> 4),
        hex_nibble(rev),
        b'(',
        b')',
    ];
    raw.try_extend_from_slice(alloc, &name)
        .map_err(|_| MerkleError::AllocFailure)?;
    let suffix: &[u8] = if messy {
        b"   ->   u32   // trailing comment\n  "
    } else {
        b" -> u32"
    };
    raw.try_extend_from_slice(alloc, suffix)
        .map_err(|_| MerkleError::AllocFailure)?;
    canonicalize_surface_text(raw.as_slice(), alloc)
}

#[test]
fn zero_stored_allocators_layout_and_counting_drop_with() {
    #[cfg(target_pointer_width = "64")]
    {
        assert_eq!(mem::size_of::<MerkleModuleTree<'_>>(), 32);
        assert_eq!(mem::size_of::<MerkleDiff<'_>>(), 72);
        assert_eq!(mem::size_of::<TransitiveInvalidation<'_>>(), 64);
    }

    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut store = MerkleModuleTree::new();
        let Some(dig) = assert_ok(store.put_node(
            &ItemNodeInput {
                kind: ItemKind::Const,
                surface_bytes: b"pub const X: u32 = 1;",
                bindings_bytes: b"",
                bzir01_bytes: b"BZIR01:1",
                edges: &[],
            },
            &alloc,
        )) else {
            store.drop_with(&alloc);
            return;
        };
        assert_eq!(store.node_count(), 1);
        assert!(store.contains_node(dig));
        assert!(store.arena_bytes() > 0);
        store.drop_with(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn reformat_comments_reorder_and_branch_switch_zero_dirty() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut store = LinearGuard::new(MerkleModuleTree::new(), |s| s.drop_with(&alloc));

        let key_a = make_item_key(0x11, 1);
        let key_b = make_item_key(0x11, 2);
        let key_c = make_item_key(0x11, 3);

        let Some(surf_a_clean) = assert_ok(surface_tokens_bytes(1, 0, false, &alloc)) else { return };
        let surf_a_clean = LinearGuard::new(surf_a_clean, |v| v.drop_with(&alloc));
        let Some(surf_b_clean) = assert_ok(surface_tokens_bytes(2, 0, false, &alloc)) else { return };
        let surf_b_clean = LinearGuard::new(surf_b_clean, |v| v.drop_with(&alloc));
        let Some(surf_c_clean) = assert_ok(surface_tokens_bytes(3, 0, false, &alloc)) else { return };
        let surf_c_clean = LinearGuard::new(surf_c_clean, |v| v.drop_with(&alloc));

        let Some(surf_a_messy) = assert_ok(surface_tokens_bytes(1, 0, true, &alloc)) else { return };
        let surf_a_messy = LinearGuard::new(surf_a_messy, |v| v.drop_with(&alloc));
        let Some(surf_b_messy) = assert_ok(surface_tokens_bytes(2, 0, true, &alloc)) else { return };
        let surf_b_messy = LinearGuard::new(surf_b_messy, |v| v.drop_with(&alloc));
        let Some(surf_c_messy) = assert_ok(surface_tokens_bytes(3, 0, true, &alloc)) else { return };
        let surf_c_messy = LinearGuard::new(surf_c_messy, |v| v.drop_with(&alloc));

        assert_eq!(surf_a_clean.as_slice(), surf_a_messy.as_slice());
        assert_eq!(surf_b_clean.as_slice(), surf_b_messy.as_slice());
        assert_eq!(surf_c_clean.as_slice(), surf_c_messy.as_slice());

        let Some(dig_a1) = assert_ok(store.put_node(
            &ItemNodeInput {
                kind: ItemKind::Fn,
                surface_bytes: surf_a_clean.as_slice(),
                bindings_bytes: b"bind_a",
                bzir01_bytes: b"BZIR01_body_a",
                edges: &[],
            },
            &alloc,
        )) else {
            return;
        };
        let Some(dig_a2) = assert_ok(store.put_node(
            &ItemNodeInput {
                kind: ItemKind::Fn,
                surface_bytes: surf_a_messy.as_slice(),
                bindings_bytes: b"bind_a",
                bzir01_bytes: b"BZIR01_body_a",
                edges: &[],
            },
            &alloc,
        )) else {
            return;
        };
        assert_eq!(dig_a1, dig_a2);

        let Some(dig_b) = assert_ok(store.put_node(
            &ItemNodeInput {
                kind: ItemKind::Fn,
                surface_bytes: surf_b_clean.as_slice(),
                bindings_bytes: b"bind_b",
                bzir01_bytes: b"BZIR01_body_b",
                edges: &[MerkleEdge { edge_kind: EdgeKind::Call, target: dig_a1 }],
            },
            &alloc,
        )) else {
            return;
        };
        let Some(dig_c) = assert_ok(store.put_node(
            &ItemNodeInput {
                kind: ItemKind::Struct,
                surface_bytes: surf_c_clean.as_slice(),
                bindings_bytes: b"bind_c",
                bzir01_bytes: &[],
                edges: &[
                    MerkleEdge { edge_kind: EdgeKind::TypeRef, target: dig_b },
                    MerkleEdge { edge_kind: EdgeKind::TypeRef, target: dig_a1 },
                    MerkleEdge { edge_kind: EdgeKind::TypeRef, target: dig_a1 },
                ],
            },
            &alloc,
        )) else {
            return;
        };

        let Some(node_a) = assert_some(assert_ok(store.open_node(dig_a1)).flatten()) else { return };
        let Some(node_b) = assert_some(assert_ok(store.open_node(dig_b)).flatten()) else { return };
        let Some(node_c) = assert_some(assert_ok(store.open_node(dig_c)).flatten()) else { return };
        assert_eq!(node_c.body_digest(), BodyDigest::EMPTY);
        assert_eq!(node_c.edges().len(), 2);

        let entry_a = TreeEntry::from_verified_node(key_a, &node_a);
        let entry_b = TreeEntry::from_verified_node(key_b, &node_b);
        let entry_c = TreeEntry::from_verified_node(key_c, &node_c);

        // Order 1: [A, B, C] vs Order 2: [C, A, B] (moving items within a file).
        let Some(tree_order1_bytes) =
            assert_ok(store.seal_entries(&[entry_a, entry_b, entry_c], &alloc))
        else {
            return;
        };
        let tree_order1_bytes = LinearGuard::new(tree_order1_bytes, |v| v.drop_with(&alloc));
        let Some(tree_order2_bytes) =
            assert_ok(store.seal_entries(&[entry_c, entry_a, entry_b], &alloc))
        else {
            return;
        };
        let tree_order2_bytes = LinearGuard::new(tree_order2_bytes, |v| v.drop_with(&alloc));
        assert_eq!(tree_order1_bytes.as_slice(), tree_order2_bytes.as_slice());

        let Some(tree_a1) = assert_ok(VerifiedModuleTree::open(tree_order1_bytes.as_slice()))
        else {
            return;
        };
        let Some(tree_a2) = assert_ok(VerifiedModuleTree::open(tree_order2_bytes.as_slice()))
        else {
            return;
        };
        assert_eq!(tree_a1.root_digest(), tree_a2.root_digest());

        let Some(diff_reordered) = assert_ok(diff_trees(&tree_a1, &tree_a2, &alloc)) else {
            return;
        };
        let diff_reordered = LinearGuard::new(diff_reordered, |d| d.drop_with(&alloc));
        assert!(diff_reordered.is_empty());
        assert_eq!(diff_reordered.unchanged, 3);

        let Some(inv_reordered) = assert_ok(store.invalidate(&tree_a1, &diff_reordered, &alloc))
        else {
            return;
        };
        let inv_reordered = LinearGuard::new(inv_reordered, |v| v.drop_with(&alloc));
        assert!(inv_reordered.all_dirty.is_empty());
        assert!(inv_reordered.invalidated_dependents.is_empty());

        // Branch B edits item A; switching A -> B -> A yields 0 dirty nodes against cached branch A.
        let Some(surf_a_branch_b) = assert_ok(surface_tokens_bytes(1, 9, false, &alloc)) else {
            return;
        };
        let surf_a_branch_b = LinearGuard::new(surf_a_branch_b, |v| v.drop_with(&alloc));
        let Some(dig_a_branch_b) = assert_ok(store.put_node(
            &ItemNodeInput {
                kind: ItemKind::Fn,
                surface_bytes: surf_a_branch_b.as_slice(),
                bindings_bytes: b"bind_a",
                bzir01_bytes: b"BZIR01_body_a_branch_b",
                edges: &[],
            },
            &alloc,
        )) else {
            return;
        };
        let Some(node_a_branch_b) =
            assert_some(assert_ok(store.open_node(dig_a_branch_b)).flatten())
        else {
            return;
        };
        let Some(tree_branch_b_bytes) = assert_ok(store.seal_entries(
            &[TreeEntry::from_verified_node(key_a, &node_a_branch_b), entry_b, entry_c],
            &alloc,
        )) else {
            return;
        };
        let tree_branch_b_bytes = LinearGuard::new(tree_branch_b_bytes, |v| v.drop_with(&alloc));
        let Some(tree_branch_b) =
            assert_ok(VerifiedModuleTree::open(tree_branch_b_bytes.as_slice()))
        else {
            return;
        };
        assert_ne!(tree_a1.root_digest(), tree_branch_b.root_digest());

        // Switch back to branch A: rebuild from branch A's messy text and compare against original A.
        let Some(dig_a_back) = assert_ok(store.put_node(
            &ItemNodeInput {
                kind: ItemKind::Fn,
                surface_bytes: surf_a_messy.as_slice(),
                bindings_bytes: b"bind_a",
                bzir01_bytes: b"BZIR01_body_a",
                edges: &[],
            },
            &alloc,
        )) else {
            return;
        };
        let Some(node_a_back) = assert_some(assert_ok(store.open_node(dig_a_back)).flatten())
        else {
            return;
        };
        let Some(tree_a_back_bytes) = assert_ok(store.seal_entries(
            &[TreeEntry::from_verified_node(key_a, &node_a_back), entry_b, entry_c],
            &alloc,
        )) else {
            return;
        };
        let tree_a_back_bytes = LinearGuard::new(tree_a_back_bytes, |v| v.drop_with(&alloc));
        let Some(tree_a_back) = assert_ok(VerifiedModuleTree::open(tree_a_back_bytes.as_slice()))
        else {
            return;
        };
        assert_eq!(tree_a1.root_digest(), tree_a_back.root_digest());
        let Some(diff_back) = assert_ok(diff_trees(&tree_a1, &tree_a_back, &alloc)) else {
            return;
        };
        let diff_back = LinearGuard::new(diff_back, |d| d.drop_with(&alloc));
        assert!(diff_back.is_empty());
        assert_eq!(diff_back.unchanged, 3);
    });
    counting.assert_empty();
}

#[test]
fn body_only_edit_invalidates_zero_dependents() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut store = LinearGuard::new(MerkleModuleTree::new(), |s| s.drop_with(&alloc));

        let key_a = make_item_key(0x22, 10);
        let key_b = make_item_key(0x22, 20);
        let key_c = make_item_key(0x22, 30);
        let key_d = make_item_key(0x22, 40);

        let Some(dig_a_v1) = assert_ok(store.put_node(
            &ItemNodeInput {
                kind: ItemKind::Fn,
                surface_bytes: b"pub fn fn_a(x: u32) -> u32",
                bindings_bytes: b"bind_a",
                bzir01_bytes: b"BZIR01:return x + 1",
                edges: &[],
            },
            &alloc,
        )) else {
            return;
        };
        let Some(dig_b) = assert_ok(store.put_node(
            &ItemNodeInput {
                kind: ItemKind::Fn,
                surface_bytes: b"pub fn fn_b(x: u32) -> u32",
                bindings_bytes: b"bind_b->fn_a",
                bzir01_bytes: b"BZIR01:call fn_a(x)",
                edges: &[MerkleEdge { edge_kind: EdgeKind::Call, target: dig_a_v1 }],
            },
            &alloc,
        )) else {
            return;
        };
        let Some(dig_c) = assert_ok(store.put_node(
            &ItemNodeInput {
                kind: ItemKind::Fn,
                surface_bytes: b"pub fn fn_c(x: u32) -> u32",
                bindings_bytes: b"bind_c->fn_b",
                bzir01_bytes: b"BZIR01:call fn_b(x)",
                edges: &[MerkleEdge { edge_kind: EdgeKind::Call, target: dig_b }],
            },
            &alloc,
        )) else {
            return;
        };
        let Some(dig_d) = assert_ok(store.put_node(
            &ItemNodeInput {
                kind: ItemKind::Fn,
                surface_bytes: b"pub fn fn_d() -> u32",
                bindings_bytes: b"bind_d",
                bzir01_bytes: b"BZIR01:return 42",
                edges: &[],
            },
            &alloc,
        )) else {
            return;
        };

        let Some(node_a_v1) = assert_some(assert_ok(store.open_node(dig_a_v1)).flatten()) else {
            return;
        };
        let Some(node_b) = assert_some(assert_ok(store.open_node(dig_b)).flatten()) else { return };
        let Some(node_c) = assert_some(assert_ok(store.open_node(dig_c)).flatten()) else { return };
        let Some(node_d) = assert_some(assert_ok(store.open_node(dig_d)).flatten()) else { return };

        let entry_b = TreeEntry::from_verified_node(key_b, &node_b);
        let entry_c = TreeEntry::from_verified_node(key_c, &node_c);
        let entry_d = TreeEntry::from_verified_node(key_d, &node_d);
        let old_surface_a = node_a_v1.surface_digest();
        let old_body_a = node_a_v1.body_digest();
        let old_node_a = node_a_v1.node_digest();

        let Some(old_bytes) = assert_ok(store.seal_entries(
            &[TreeEntry::from_verified_node(key_a, &node_a_v1), entry_b, entry_c, entry_d],
            &alloc,
        )) else {
            return;
        };
        let old_bytes = LinearGuard::new(old_bytes, |v| v.drop_with(&alloc));

        // Edit ONLY fn_a's body (identical signature/surface).
        let Some(dig_a_v2) = assert_ok(store.put_node(
            &ItemNodeInput {
                kind: ItemKind::Fn,
                surface_bytes: b"pub fn fn_a(x: u32) -> u32",
                bindings_bytes: b"bind_a",
                bzir01_bytes: b"BZIR01:return x.wrapping_add(2)",
                edges: &[],
            },
            &alloc,
        )) else {
            return;
        };
        let Some(node_a_v2) = assert_some(assert_ok(store.open_node(dig_a_v2)).flatten()) else {
            return;
        };
        assert_eq!(old_surface_a, node_a_v2.surface_digest());
        assert_ne!(old_body_a, node_a_v2.body_digest());
        assert_ne!(old_node_a, node_a_v2.node_digest());

        let Some(new_bytes) = assert_ok(store.seal_entries(
            &[TreeEntry::from_verified_node(key_a, &node_a_v2), entry_b, entry_c, entry_d],
            &alloc,
        )) else {
            return;
        };
        let new_bytes = LinearGuard::new(new_bytes, |v| v.drop_with(&alloc));

        let Some(old_tree) = assert_ok(VerifiedModuleTree::open(old_bytes.as_slice())) else {
            return;
        };
        let Some(new_tree) = assert_ok(VerifiedModuleTree::open(new_bytes.as_slice())) else {
            return;
        };

        let Some(diff) = assert_ok(diff_trees(&old_tree, &new_tree, &alloc)) else { return };
        let diff = LinearGuard::new(diff, |d| d.drop_with(&alloc));
        assert_eq!(diff.unchanged, 3);
        assert_eq!(diff.body_only_changed.as_slice(), &[key_a]);
        assert!(diff.surface_changed.is_empty());
        assert!(diff.added.is_empty());
        assert!(diff.removed.is_empty());

        let Some(inv) = assert_ok(store.invalidate(&old_tree, &diff, &alloc)) else { return };
        let inv = LinearGuard::new(inv, |v| v.drop_with(&alloc));
        assert_eq!(inv.body_only.as_slice(), &[key_a]);
        assert!(inv.surface_roots.is_empty());
        assert!(inv.invalidated_dependents.is_empty());
        assert_eq!(inv.all_dirty.as_slice(), &[key_a]);
    });
    counting.assert_empty();
}

#[test]
fn surface_edit_propagates_only_to_transitive_readers_and_handles_cycles() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut store = LinearGuard::new(MerkleModuleTree::new(), |s| s.drop_with(&alloc));

        let key_struct = make_item_key(0x33, 1);
        let key_reader1 = make_item_key(0x33, 2);
        let key_reader2 = make_item_key(0x33, 3);
        let key_diamond = make_item_key(0x33, 4);
        let key_unrelated = make_item_key(0x33, 5);
        let key_cyc_a = make_item_key(0x33, 6);
        let key_cyc_b = make_item_key(0x33, 7);

        let Some(dig_struct_v1) = assert_ok(store.put_node(
            &ItemNodeInput {
                kind: ItemKind::Struct,
                surface_bytes: b"pub struct Point { pub x: u32, pub y: u32 }",
                bindings_bytes: b"fields:x,y",
                bzir01_bytes: &[],
                edges: &[],
            },
            &alloc,
        )) else {
            return;
        };
        let Some(dig_reader1) = assert_ok(store.put_node(
            &ItemNodeInput {
                kind: ItemKind::Fn,
                surface_bytes: b"pub fn norm(p: Point) -> u32",
                bindings_bytes: b"Point",
                bzir01_bytes: b"BZIR01:p.x + p.y",
                edges: &[MerkleEdge { edge_kind: EdgeKind::TypeRef, target: dig_struct_v1 }],
            },
            &alloc,
        )) else {
            return;
        };
        let Some(dig_reader2) = assert_ok(store.put_node(
            &ItemNodeInput {
                kind: ItemKind::Fn,
                surface_bytes: b"pub fn double_norm(p: Point) -> u32",
                bindings_bytes: b"norm",
                bzir01_bytes: b"BZIR01:norm(p) * 2",
                edges: &[MerkleEdge { edge_kind: EdgeKind::Call, target: dig_reader1 }],
            },
            &alloc,
        )) else {
            return;
        };
        let Some(dig_diamond) = assert_ok(store.put_node(
            &ItemNodeInput {
                kind: ItemKind::Fn,
                surface_bytes: b"pub fn sum_both(p: Point) -> u32",
                bindings_bytes: b"Point,norm",
                bzir01_bytes: b"BZIR01:p.x + norm(p)",
                edges: &[
                    MerkleEdge { edge_kind: EdgeKind::TypeRef, target: dig_struct_v1 },
                    MerkleEdge { edge_kind: EdgeKind::Call, target: dig_reader1 },
                ],
            },
            &alloc,
        )) else {
            return;
        };
        let Some(dig_unrelated) = assert_ok(store.put_node(
            &ItemNodeInput {
                kind: ItemKind::Const,
                surface_bytes: b"pub const ANSWER: u32 = 42;",
                bindings_bytes: b"",
                bzir01_bytes: b"BZIR01:42",
                edges: &[],
            },
            &alloc,
        )) else {
            return;
        };
        let Some(dig_cyc_seed) = assert_ok(store.put_node(
            &ItemNodeInput {
                kind: ItemKind::Fn,
                surface_bytes: b"pub fn cyc_a() -> u32",
                bindings_bytes: b"cyc_b",
                bzir01_bytes: b"BZIR01:cyc_b()",
                edges: &[],
            },
            &alloc,
        )) else {
            return;
        };
        let Some(dig_cyc_b) = assert_ok(store.put_node(
            &ItemNodeInput {
                kind: ItemKind::Fn,
                surface_bytes: b"pub fn cyc_b() -> u32",
                bindings_bytes: b"cyc_a",
                bzir01_bytes: b"BZIR01:cyc_a()",
                edges: &[MerkleEdge { edge_kind: EdgeKind::Call, target: dig_cyc_seed }],
            },
            &alloc,
        )) else {
            return;
        };
        let Some(dig_cyc_a) = assert_ok(store.put_node(
            &ItemNodeInput {
                kind: ItemKind::Fn,
                surface_bytes: b"pub fn cyc_a() -> u32",
                bindings_bytes: b"cyc_b",
                bzir01_bytes: b"BZIR01:cyc_b()",
                edges: &[MerkleEdge { edge_kind: EdgeKind::Call, target: dig_cyc_b }],
            },
            &alloc,
        )) else {
            return;
        };

        let Some(n_struct_v1) = assert_some(assert_ok(store.open_node(dig_struct_v1)).flatten())
        else {
            return;
        };
        let Some(n_r1) = assert_some(assert_ok(store.open_node(dig_reader1)).flatten()) else {
            return;
        };
        let Some(n_r2) = assert_some(assert_ok(store.open_node(dig_reader2)).flatten()) else {
            return;
        };
        let Some(n_diam) = assert_some(assert_ok(store.open_node(dig_diamond)).flatten()) else {
            return;
        };
        let Some(n_unrel) = assert_some(assert_ok(store.open_node(dig_unrelated)).flatten()) else {
            return;
        };
        let Some(n_ca) = assert_some(assert_ok(store.open_node(dig_cyc_a)).flatten()) else {
            return;
        };
        let Some(n_cb) = assert_some(assert_ok(store.open_node(dig_cyc_b)).flatten()) else {
            return;
        };

        let e_struct_v1 = TreeEntry::from_verified_node(key_struct, &n_struct_v1);
        let e_r1 = TreeEntry::from_verified_node(key_reader1, &n_r1);
        let e_r2 = TreeEntry::from_verified_node(key_reader2, &n_r2);
        let e_diam = TreeEntry::from_verified_node(key_diamond, &n_diam);
        let e_unrel = TreeEntry::from_verified_node(key_unrelated, &n_unrel);
        let e_ca = TreeEntry::from_verified_node(key_cyc_a, &n_ca);
        let e_cb = TreeEntry::from_verified_node(key_cyc_b, &n_cb);

        let Some(old_bytes) = assert_ok(store.seal_entries(
            &[e_struct_v1, e_r1, e_r2, e_diam, e_unrel, e_ca, e_cb],
            &alloc,
        )) else {
            return;
        };
        let old_bytes = LinearGuard::new(old_bytes, |v| v.drop_with(&alloc));

        // Edit struct Point surface (add field `z: u32`).
        let Some(dig_struct_v2) = assert_ok(store.put_node(
            &ItemNodeInput {
                kind: ItemKind::Struct,
                surface_bytes: b"pub struct Point { pub x: u32, pub y: u32, pub z: u32 }",
                bindings_bytes: b"fields:x,y,z",
                bzir01_bytes: &[],
                edges: &[],
            },
            &alloc,
        )) else {
            return;
        };
        let Some(n_struct_v2) = assert_some(assert_ok(store.open_node(dig_struct_v2)).flatten())
        else {
            return;
        };

        let Some(new_bytes) = assert_ok(store.seal_entries(
            &[
                TreeEntry::from_verified_node(key_struct, &n_struct_v2),
                e_r1,
                e_r2,
                e_diam,
                e_unrel,
                e_ca,
                e_cb,
            ],
            &alloc,
        )) else {
            return;
        };
        let new_bytes = LinearGuard::new(new_bytes, |v| v.drop_with(&alloc));

        let Some(old_tree) = assert_ok(VerifiedModuleTree::open(old_bytes.as_slice())) else {
            return;
        };
        let Some(new_tree) = assert_ok(VerifiedModuleTree::open(new_bytes.as_slice())) else {
            return;
        };

        let Some(diff) = assert_ok(diff_trees(&old_tree, &new_tree, &alloc)) else { return };
        let diff = LinearGuard::new(diff, |d| d.drop_with(&alloc));
        assert_eq!(diff.surface_changed.as_slice(), &[key_struct]);
        assert!(diff.body_only_changed.is_empty());
        assert_eq!(diff.unchanged, 6);

        let Some(inv) = assert_ok(store.invalidate(&old_tree, &diff, &alloc)) else { return };
        let inv = LinearGuard::new(inv, |v| v.drop_with(&alloc));
        let mut expected_deps = [key_reader1, key_reader2, key_diamond];
        expected_deps.sort_unstable();
        assert_eq!(inv.invalidated_dependents.as_slice(), expected_deps.as_slice());

        assert!(!inv.all_dirty.as_slice().contains(&key_unrelated));
        assert!(!inv.all_dirty.as_slice().contains(&key_cyc_a));
        assert!(!inv.all_dirty.as_slice().contains(&key_cyc_b));

        // Edit cyc_b surface: verifies propagation to cyc_a terminates cleanly without recursion.
        let Some(dig_cyc_b_v2) = assert_ok(store.put_node(
            &ItemNodeInput {
                kind: ItemKind::Fn,
                surface_bytes: b"pub fn cyc_b() -> u64",
                bindings_bytes: b"cyc_a",
                bzir01_bytes: b"BZIR01:cyc_a()",
                edges: &[MerkleEdge { edge_kind: EdgeKind::Call, target: dig_cyc_seed }],
            },
            &alloc,
        )) else {
            return;
        };
        let Some(n_cb_v2) = assert_some(assert_ok(store.open_node(dig_cyc_b_v2)).flatten()) else {
            return;
        };
        let Some(cyc_new_bytes) = assert_ok(store.seal_entries(
            &[
                e_struct_v1,
                e_r1,
                e_r2,
                e_diam,
                e_unrel,
                e_ca,
                TreeEntry::from_verified_node(key_cyc_b, &n_cb_v2),
            ],
            &alloc,
        )) else {
            return;
        };
        let cyc_new_bytes = LinearGuard::new(cyc_new_bytes, |v| v.drop_with(&alloc));
        let Some(cyc_new_tree) = assert_ok(VerifiedModuleTree::open(cyc_new_bytes.as_slice()))
        else {
            return;
        };
        let Some(cyc_diff) = assert_ok(diff_trees(&old_tree, &cyc_new_tree, &alloc)) else {
            return;
        };
        let cyc_diff = LinearGuard::new(cyc_diff, |d| d.drop_with(&alloc));
        let Some(cyc_inv) = assert_ok(store.invalidate(&old_tree, &cyc_diff, &alloc)) else {
            return;
        };
        let cyc_inv = LinearGuard::new(cyc_inv, |v| v.drop_with(&alloc));
        assert_eq!(cyc_inv.invalidated_dependents.as_slice(), &[key_cyc_a]);
    });
    counting.assert_empty();
}

#[test]
fn bit_flip_corruption_and_unsorted_edges_rejected() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);

        let edge_lo = MerkleEdge { edge_kind: EdgeKind::TypeRef, target: NodeDigest([0x11; 32]) };
        let edge_hi = MerkleEdge { edge_kind: EdgeKind::Call, target: NodeDigest([0x22; 32]) };

        // Non-8-byte-multiple payload sizes (5, 3, 7) exercise zero-padding checks too.
        let Some(node_bytes) = assert_ok(encode_item_node(
            &ItemNodeInput {
                kind: ItemKind::Fn,
                surface_bytes: b"fn a!",
                bindings_bytes: b"xyz",
                bzir01_bytes: b"BZIR01!",
                edges: &[edge_hi, edge_lo, edge_hi],
            },
            &alloc,
        )) else {
            return;
        };
        let node_bytes = LinearGuard::new(node_bytes, |v| v.drop_with(&alloc));

        let Some(opened) = assert_ok(VerifiedItemNode::open(node_bytes.as_slice())) else {
            return;
        };
        assert_eq!(opened.edges().len(), 2);
        assert_eq!(opened.edges().get(0), Some(edge_lo));
        assert_eq!(opened.edges().get(1), Some(edge_hi));
        assert!(opened.edges().contains(&edge_lo));
        assert!(opened.edges().contains(&edge_hi));

        // Every single 1-bit flip across the entire BZMN01 record must be rejected loudly!
        let Some(scratched) = assert_ok(copy_slice(node_bytes.as_slice(), &alloc)) else { return };
        let mut scratched = LinearGuard::new(scratched, |v| v.drop_with(&alloc));
        for byte_idx in 0..node_bytes.len() {
            if let Some(slot) = scratched.get_mut(byte_idx) {
                *slot ^= 0x01;
            }
            assert!(
                VerifiedItemNode::open(scratched.as_slice()).is_err(),
                "BZMN01 bit flip at byte {byte_idx} was not rejected"
            );
            if let Some(slot) = scratched.get_mut(byte_idx) {
                *slot ^= 0x01;
            }
        }

        // Truncation and unaligned length must be rejected.
        if let Some(short) = node_bytes.as_slice().get(..NODE_HEADER_SIZE - 8) {
            assert_eq!(VerifiedItemNode::open(short), Err(MerkleError::Truncated));
        }
        if let Some(unaligned) = node_bytes.as_slice().get(..node_bytes.len() - 1) {
            assert_eq!(
                VerifiedItemNode::open(unaligned),
                Err(MerkleError::UnalignedLength { len: node_bytes.len() - 1 })
            );
        }

        // Swapping the two encoded 40-byte edges in place must fail with EdgesNotStrictlySorted.
        let edges_start = node_bytes.len().saturating_sub(2 * EDGE_WIRE_SIZE);
        let Some(unsorted_node) = assert_ok(copy_slice(node_bytes.as_slice(), &alloc)) else {
            return;
        };
        let mut unsorted_node = LinearGuard::new(unsorted_node, |v| v.drop_with(&alloc));
        let Some(first_edge_slice) = assert_some(
            node_bytes
                .as_slice()
                .get(edges_start..edges_start + EDGE_WIRE_SIZE),
        ) else {
            return;
        };
        let Some(second_edge_slice) = assert_some(
            node_bytes
                .as_slice()
                .get(edges_start + EDGE_WIRE_SIZE..edges_start + 2 * EDGE_WIRE_SIZE),
        ) else {
            return;
        };
        let Some(first_edge) = assert_ok(copy_slice(first_edge_slice, &alloc)) else { return };
        let first_edge = LinearGuard::new(first_edge, |v| v.drop_with(&alloc));
        let Some(second_edge) = assert_ok(copy_slice(second_edge_slice, &alloc)) else { return };
        let second_edge = LinearGuard::new(second_edge, |v| v.drop_with(&alloc));

        if let Some(dst) = unsorted_node.get_mut(edges_start..edges_start + EDGE_WIRE_SIZE) {
            dst.copy_from_slice(second_edge.as_slice());
        }
        if let Some(dst) =
            unsorted_node.get_mut(edges_start + EDGE_WIRE_SIZE..edges_start + 2 * EDGE_WIRE_SIZE)
        {
            dst.copy_from_slice(first_edge.as_slice());
        }
        assert_eq!(
            VerifiedItemNode::open(unsorted_node.as_slice()),
            Err(MerkleError::EdgesNotStrictlySorted)
        );

        // BZMT01 bit-flip corruption, unsorted entries, and duplicate keys.
        let e1 = TreeEntry::from_verified_node(make_item_key(0x55, 1), &opened);
        let e2 = TreeEntry::from_verified_node(make_item_key(0x55, 2), &opened);
        let e3 = TreeEntry::from_verified_node(make_item_key(0x55, 3), &opened);
        let dup_err = match ModuleTreeRecord::encode(&[e1, e1], &alloc) {
            Ok(unexpected) => {
                unexpected.free(&alloc);
                None
            }
            Err(err) => Some(err),
        };
        assert_eq!(dup_err, Some(MerkleError::DuplicateItemKey { key: e1.key }));

        let Some(tree_bytes) = assert_ok(ModuleTreeRecord::encode(&[e1, e2, e3], &alloc)) else {
            return;
        };
        let tree_bytes = LinearGuard::new(tree_bytes, |v| v.drop_with(&alloc));
        let Some(scratched_tree) = assert_ok(copy_slice(tree_bytes.as_slice(), &alloc)) else {
            return;
        };
        let mut scratched_tree = LinearGuard::new(scratched_tree, |v| v.drop_with(&alloc));
        for byte_idx in 0..tree_bytes.len() {
            if let Some(slot) = scratched_tree.get_mut(byte_idx) {
                *slot ^= 0x01;
            }
            assert!(
                VerifiedModuleTree::open(scratched_tree.as_slice()).is_err(),
                "BZMT01 bit flip at byte {byte_idx} was not rejected"
            );
            if let Some(slot) = scratched_tree.get_mut(byte_idx) {
                *slot ^= 0x01;
            }
        }

        // Swapping the first two 128-byte entries in BZMT01 must fail with EntriesNotStrictlySorted.
        let Some(unsorted_tree) = assert_ok(copy_slice(tree_bytes.as_slice(), &alloc)) else {
            return;
        };
        let mut unsorted_tree = LinearGuard::new(unsorted_tree, |v| v.drop_with(&alloc));
        let Some(row0_slice) = assert_some(
            tree_bytes
                .as_slice()
                .get(TREE_HEADER_SIZE..TREE_HEADER_SIZE + TREE_ENTRY_WIRE_SIZE),
        ) else {
            return;
        };
        let Some(row1_slice) = assert_some(tree_bytes.as_slice().get(
            TREE_HEADER_SIZE + TREE_ENTRY_WIRE_SIZE..TREE_HEADER_SIZE + 2 * TREE_ENTRY_WIRE_SIZE,
        )) else {
            return;
        };
        let Some(row0) = assert_ok(copy_slice(row0_slice, &alloc)) else { return };
        let row0 = LinearGuard::new(row0, |v| v.drop_with(&alloc));
        let Some(row1) = assert_ok(copy_slice(row1_slice, &alloc)) else { return };
        let row1 = LinearGuard::new(row1, |v| v.drop_with(&alloc));

        if let Some(dst) =
            unsorted_tree.get_mut(TREE_HEADER_SIZE..TREE_HEADER_SIZE + TREE_ENTRY_WIRE_SIZE)
        {
            dst.copy_from_slice(row1.as_slice());
        }
        if let Some(dst) = unsorted_tree.get_mut(
            TREE_HEADER_SIZE + TREE_ENTRY_WIRE_SIZE..TREE_HEADER_SIZE + 2 * TREE_ENTRY_WIRE_SIZE,
        ) {
            dst.copy_from_slice(row0.as_slice());
        }
        assert_eq!(
            VerifiedModuleTree::open(unsorted_tree.as_slice()),
            Err(MerkleError::EntriesNotStrictlySorted)
        );
    });
    counting.assert_empty();
}

// -------------------------------------------------------------------------------------------------
// `blaze-sim` Deterministic Simulation Test (DST) + Typed Planted-Bug Controls
// -------------------------------------------------------------------------------------------------

const MAX_SIM_ITEMS: usize = 8;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum MerkleBroken {
    UnexpectedError(MerkleError),
    SpuriousDiffOnNoop,
    BodyEditMisclassified,
    BodyOnlyOverInvalidated,
    MissedSurfaceChange,
    WrongInvalidationClosure,
    BranchSwitchMismatch,
    LookupMismatch,
}

impl fmt::Display for MerkleBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MerkleBroken::UnexpectedError(err) => write!(f, "unexpected merkle error: {err}"),
            MerkleBroken::SpuriousDiffOnNoop => {
                f.write_str("comment/whitespace reformat or item reorder produced a non-empty diff")
            }
            MerkleBroken::BodyEditMisclassified => {
                f.write_str("body-only edit was not classified solely as body_only_changed")
            }
            MerkleBroken::BodyOnlyOverInvalidated => {
                f.write_str("body-only edit propagated invalidation to dependents")
            }
            MerkleBroken::MissedSurfaceChange => {
                f.write_str("surface edit escaped NodeDigest/TreeDigest diff detection")
            }
            MerkleBroken::WrongInvalidationClosure => {
                f.write_str("reverse-edge invalidation closure disagreed with reference model")
            }
            MerkleBroken::BranchSwitchMismatch => {
                f.write_str("switching branches and returning did not yield identical TreeDigest")
            }
            MerkleBroken::LookupMismatch => {
                f.write_str("BZMT01 binary-search lookup or self-diff disagreed with iter()")
            }
        }
    }
}

blaze_sim::plants! {
    impl MerklePlant breaks MerkleBroken {
        None,
        OmitSurfaceDigest => MerkleBroken::MissedSurfaceChange,
        PropagateBodyOnly => MerkleBroken::BodyOnlyOverInvalidated,
    }
}

#[derive(Clone, Copy)]
struct BranchModel {
    surface_rev: [u8; MAX_SIM_ITEMS],
    body_rev: [u8; MAX_SIM_ITEMS],
    deps: [u8; MAX_SIM_ITEMS],
}

impl BranchModel {
    fn new(deps: [u8; MAX_SIM_ITEMS]) -> BranchModel {
        BranchModel { surface_rev: [0; MAX_SIM_ITEMS], body_rev: [1; MAX_SIM_ITEMS], deps }
    }

    /// Reference iterative transitive reverse-dependency bitmask of all slots `j != target` that
    /// depend directly or transitively on `target`.
    fn reverse_closure_mask(&self, n_items: u8, target: u8) -> u8 {
        let mut dirty_mask = 1u8 << target;
        let mut changed = true;
        while changed {
            changed = false;
            let mut slot = 0u8;
            while slot < n_items {
                let bit = 1u8 << slot;
                if (dirty_mask & bit) == 0 {
                    let dep_bits = match self.deps.get(usize::from(slot)) {
                        Some(&b) => b,
                        None => 0,
                    };
                    if (dep_bits & dirty_mask) != 0 {
                        dirty_mask |= bit;
                        changed = true;
                    }
                }
                slot += 1;
            }
        }
        dirty_mask & !(1u8 << target)
    }

    /// Encodes all `n_items` in topological order `0..n_items` into `store` and seals `BZMT01`.
    fn seal_full<'id, A: Allocator>(
        &self,
        n_items: u8,
        messy: bool,
        reverse_entries: bool,
        store: &mut MerkleModuleTree<'id>,
        plant: impl Planted<MerklePlant>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(UnmanagedVec<'id, u8>, [NodeDigest; MAX_SIM_ITEMS]), MerkleError> {
        let mut digests = [NodeDigest::EMPTY; MAX_SIM_ITEMS];
        let mut entries = LinearGuard::new(
            alloc_vec(alloc, usize::from(n_items))?,
            move |v: UnmanagedVec<'id, TreeEntry>| v.free(alloc),
        );

        let mut slot = 0u8;
        while slot < n_items {
            let slot_idx = usize::from(slot);
            let s_rev = match self.surface_rev.get(slot_idx) {
                Some(&v) => v,
                None => 0,
            };
            let b_rev = match self.body_rev.get(slot_idx) {
                Some(&v) => v,
                None => 1,
            };
            let dep_bits = match self.deps.get(slot_idx) {
                Some(&v) => v,
                None => 0,
            };

            let surface = LinearGuard::new(
                surface_tokens_bytes(slot, s_rev, messy, alloc)?,
                move |v: UnmanagedVec<'id, u8>| v.free(alloc),
            );
            let bindings = [b'B', slot, dep_bits];
            let body = [b'B', b'Z', b'I', b'R', slot, b_rev];

            let mut edges = LinearGuard::new(
                UnmanagedVec::new(),
                move |v: UnmanagedVec<'id, MerkleEdge>| v.free(alloc),
            );
            let mut dep = 0u8;
            while dep < slot {
                if (dep_bits & (1u8 << dep)) != 0
                    && let Some(&target_digest) = digests.get(usize::from(dep))
                {
                    edges
                        .try_push(
                            alloc,
                            MerkleEdge { edge_kind: EdgeKind::Call, target: target_digest },
                        )
                        .map_err(|_| MerkleError::AllocFailure)?;
                }
                dep += 1;
            }

            let digest = store.put_node_planted(
                &ItemNodeInput {
                    kind: ItemKind::Fn,
                    surface_bytes: surface.as_slice(),
                    bindings_bytes: &bindings,
                    bzir01_bytes: &body,
                    edges: edges.as_slice(),
                },
                alloc,
                plant,
            )?;
            if let Some(d_slot) = digests.get_mut(slot_idx) {
                *d_slot = digest;
            }
            let node = store
                .open_node_planted(digest, plant)?
                .ok_or(MerkleError::MissingNode { digest })?;
            entries
                .try_push(
                    alloc,
                    TreeEntry::from_verified_node(make_item_key(0x77, u32::from(slot)), &node),
                )
                .map_err(|_| MerkleError::AllocFailure)?;
            slot += 1;
        }

        if reverse_entries {
            entries.reverse();
        }
        let tree_bytes = store.seal_entries(entries.as_slice(), alloc)?;
        Ok((tree_bytes, digests))
    }

    /// Rebuilds ONLY `target`'s node against `old_digests` and patches its single row in `old_tree`
    /// to model incremental compilation prior to propagating invalidation to dependents.
    fn seal_single_item_update<'id, A: Allocator>(
        &self,
        n_items: u8,
        target: u8,
        old_tree: &VerifiedModuleTree<'_>,
        old_digests: &[NodeDigest; MAX_SIM_ITEMS],
        store: &MerkleModuleTree<'id>,
        plant: impl Planted<MerklePlant>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedVec<'id, u8>, MerkleError> {
        let target_idx = usize::from(target);
        let s_rev = match self.surface_rev.get(target_idx) {
            Some(&v) => v,
            None => 0,
        };
        let b_rev = match self.body_rev.get(target_idx) {
            Some(&v) => v,
            None => 1,
        };
        let dep_bits = match self.deps.get(target_idx) {
            Some(&v) => v,
            None => 0,
        };

        let surface = LinearGuard::new(
            surface_tokens_bytes(target, s_rev, false, alloc)?,
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );
        let bindings = [b'B', target, dep_bits];
        let body = [b'B', b'Z', b'I', b'R', target, b_rev];

        let mut edges = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, MerkleEdge>| v.free(alloc),
        );
        let mut dep = 0u8;
        while dep < target {
            if (dep_bits & (1u8 << dep)) != 0
                && let Some(&target_digest) = old_digests.get(usize::from(dep))
            {
                edges
                    .try_push(
                        alloc,
                        MerkleEdge { edge_kind: EdgeKind::Call, target: target_digest },
                    )
                    .map_err(|_| MerkleError::AllocFailure)?;
            }
            dep += 1;
        }

        let new_bytes = LinearGuard::new(
            encode_item_node_planted(
                &ItemNodeInput {
                    kind: ItemKind::Fn,
                    surface_bytes: surface.as_slice(),
                    bindings_bytes: &bindings,
                    bzir01_bytes: &body,
                    edges: edges.as_slice(),
                },
                alloc,
                plant,
            )?,
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );
        let new_node = VerifiedItemNode::open_planted(new_bytes.as_slice(), plant)?;
        let target_key = make_item_key(0x77, u32::from(target));

        let mut entries = LinearGuard::new(
            alloc_vec(alloc, usize::from(n_items))?,
            move |v: UnmanagedVec<'id, TreeEntry>| v.free(alloc),
        );
        for entry in old_tree.iter() {
            if entry.key == target_key {
                entries
                    .try_push(alloc, TreeEntry::from_verified_node(target_key, &new_node))
                    .map_err(|_| MerkleError::AllocFailure)?;
            } else {
                entries
                    .try_push(alloc, entry)
                    .map_err(|_| MerkleError::AllocFailure)?;
            }
        }
        store.seal_entries(entries.as_slice(), alloc)
    }
}

fn map_merkle_err<#[blaze::linear] T>(
    res: Result<T, MerkleError>,
) -> Result<T, Broken<MerkleBroken>> {
    match res {
        Ok(val) => Ok(val),
        Err(err) => Err(Broken::Oracle(MerkleBroken::UnexpectedError(err))),
    }
}

fn run_branch_oracle(tape: &Tape, plant: impl Planted<MerklePlant>) -> Result<(), Broken<MerkleBroken>> {
    let counting = Counting::new(TestHeap);
    let outcome = with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let n_items = tape.int_in(4u8..=7, "items");

        // Draw a random DAG dependency structure (`dep < slot`).
        let mut deps = [0u8; MAX_SIM_ITEMS];
        let mut slot = 1u8;
        while slot < n_items {
            let mut mask = 0u8;
            let mut dep = 0u8;
            while dep < slot {
                if tape.coin("edge") {
                    mask |= 1u8 << dep;
                }
                dep += 1;
            }
            if let Some(m) = deps.get_mut(usize::from(slot)) {
                *m = mask;
            }
            slot += 1;
        }

        let mut store = LinearGuard::new(MerkleModuleTree::new(), |s| s.drop_with(&alloc));
        let mut branches = [BranchModel::new(deps), BranchModel::new(deps)];
        let mut active: usize = 0;

        let first_branch = branches
            .first()
            .ok_or(Broken::Oracle(MerkleBroken::BranchSwitchMismatch))?;
        let (init_bytes, mut cur_digests) = map_merkle_err(
            first_branch.seal_full(n_items, false, false, &mut store, plant, &alloc),
        )?;
        let mut cur_tree_bytes = LinearGuard::new(init_bytes, |v| v.drop_with(&alloc));

        let mut saved_branch_roots: [Option<TreeDigest>; 2] = [None, None];
        if let Some(r0) = saved_branch_roots.first_mut() {
            let t = VerifiedModuleTree::open(cur_tree_bytes.as_slice())
                .map_err(|err| Broken::Oracle(MerkleBroken::UnexpectedError(err)))?;
            *r0 = Some(t.root_digest());
        }

        let steps = tape.int_in(3u8..=10, "steps");
        let mut step = 0u8;
        while step < steps {
            let op = tape.int_in(0u8..=4, "op");
            match op {
                // 0: Reformat comments/whitespace + reorder entries => 0 dirty nodes.
                0 => {
                    let model = *branches
                        .get(active)
                        .ok_or(Broken::Oracle(MerkleBroken::BranchSwitchMismatch))?;
                    let (reformatted_bytes, _) = map_merkle_err(
                        model.seal_full(n_items, true, true, &mut store, plant, &alloc),
                    )?;
                    let reformatted_bytes =
                        LinearGuard::new(reformatted_bytes, |v| v.drop_with(&alloc));
                    let old_tree = VerifiedModuleTree::open(cur_tree_bytes.as_slice())
                        .map_err(|err| Broken::Oracle(MerkleBroken::UnexpectedError(err)))?;
                    let new_tree = VerifiedModuleTree::open(reformatted_bytes.as_slice())
                        .map_err(|err| Broken::Oracle(MerkleBroken::UnexpectedError(err)))?;
                    if old_tree.root_digest() != new_tree.root_digest() {
                        return Err(Broken::Oracle(MerkleBroken::SpuriousDiffOnNoop));
                    }
                    let diff = LinearGuard::new(
                        map_merkle_err(try_diff_trees(&old_tree, &new_tree, &alloc))?,
                        |d| d.drop_with(&alloc),
                    );
                    let inv = LinearGuard::new(
                        map_merkle_err(store.invalidate_planted(&old_tree, &diff, &alloc, plant))?,
                        |v| v.drop_with(&alloc),
                    );
                    if !diff.is_empty() || !inv.all_dirty.is_empty() {
                        return Err(Broken::Oracle(MerkleBroken::SpuriousDiffOnNoop));
                    }
                }
                // 1: Body-only edit => body_only_changed == [target], 0 dependents invalidated.
                1 => {
                    let target = tape.int_in(0u8..=(n_items - 1), "body_target");
                    if let Some(branch) = branches.get_mut(active)
                        && let Some(rev) = branch.body_rev.get_mut(usize::from(target))
                    {
                        *rev = rev.wrapping_add(1);
                    }
                    let model = *branches
                        .get(active)
                        .ok_or(Broken::Oracle(MerkleBroken::BranchSwitchMismatch))?;
                    let old_tree = VerifiedModuleTree::open(cur_tree_bytes.as_slice())
                        .map_err(|err| Broken::Oracle(MerkleBroken::UnexpectedError(err)))?;
                    let patched_bytes = LinearGuard::new(
                        map_merkle_err(model.seal_single_item_update(
                            n_items,
                            target,
                            &old_tree,
                            &cur_digests,
                            &store,
                            plant,
                            &alloc,
                        ))?,
                        |v| v.drop_with(&alloc),
                    );
                    let new_tree = VerifiedModuleTree::open(patched_bytes.as_slice())
                        .map_err(|err| Broken::Oracle(MerkleBroken::UnexpectedError(err)))?;
                    let diff = LinearGuard::new(
                        map_merkle_err(try_diff_trees(&old_tree, &new_tree, &alloc))?,
                        |d| d.drop_with(&alloc),
                    );
                    let inv = LinearGuard::new(
                        map_merkle_err(store.invalidate_planted(&old_tree, &diff, &alloc, plant))?,
                        |v| v.drop_with(&alloc),
                    );
                    let target_key = make_item_key(0x77, u32::from(target));
                    if diff.body_only_changed.as_slice() != [target_key].as_slice()
                        || !diff.surface_changed.is_empty()
                    {
                        return Err(Broken::Oracle(MerkleBroken::BodyEditMisclassified));
                    }
                    if !inv.invalidated_dependents.is_empty()
                        || inv.all_dirty.as_slice() != [target_key].as_slice()
                    {
                        return Err(Broken::Oracle(MerkleBroken::BodyOnlyOverInvalidated));
                    }
                    drop(inv);
                    drop(diff);
                    drop(patched_bytes);

                    let (next_bytes, next_digests) = map_merkle_err(
                        model.seal_full(n_items, false, false, &mut store, plant, &alloc),
                    )?;
                    let next_bytes = LinearGuard::new(next_bytes, |v| v.drop_with(&alloc));
                    if let Some(root_slot) = saved_branch_roots.get_mut(active) {
                        let t = VerifiedModuleTree::open(next_bytes.as_slice())
                            .map_err(|err| Broken::Oracle(MerkleBroken::UnexpectedError(err)))?;
                        *root_slot = Some(t.root_digest());
                    }
                    replace_unmanaged(&mut cur_tree_bytes, LinearGuard::dismiss(next_bytes), &alloc);
                    cur_digests = next_digests;
                }
                // 2: Surface-only edit => surface_changed == [target] and exact transitive closure.
                2 => {
                    let target = tape.int_in(0u8..=(n_items - 1), "surface_target");
                    if let Some(branch) = branches.get_mut(active)
                        && let Some(rev) = branch.surface_rev.get_mut(usize::from(target))
                    {
                        *rev = rev.wrapping_add(1);
                    }
                    let model = *branches
                        .get(active)
                        .ok_or(Broken::Oracle(MerkleBroken::BranchSwitchMismatch))?;
                    let old_tree = VerifiedModuleTree::open(cur_tree_bytes.as_slice())
                        .map_err(|err| Broken::Oracle(MerkleBroken::UnexpectedError(err)))?;
                    let patched_bytes = LinearGuard::new(
                        map_merkle_err(model.seal_single_item_update(
                            n_items,
                            target,
                            &old_tree,
                            &cur_digests,
                            &store,
                            plant,
                            &alloc,
                        ))?,
                        |v| v.drop_with(&alloc),
                    );
                    let new_tree = VerifiedModuleTree::open(patched_bytes.as_slice())
                        .map_err(|err| Broken::Oracle(MerkleBroken::UnexpectedError(err)))?;
                    let diff = LinearGuard::new(
                        map_merkle_err(try_diff_trees(&old_tree, &new_tree, &alloc))?,
                        |d| d.drop_with(&alloc),
                    );
                    let target_key = make_item_key(0x77, u32::from(target));
                    if diff.surface_changed.as_slice() != [target_key].as_slice()
                        || !diff.body_only_changed.is_empty()
                    {
                        return Err(Broken::Oracle(MerkleBroken::MissedSurfaceChange));
                    }
                    let inv = LinearGuard::new(
                        map_merkle_err(store.invalidate_planted(&old_tree, &diff, &alloc, plant))?,
                        |v| v.drop_with(&alloc),
                    );
                    let expected_mask = model.reverse_closure_mask(n_items, target);
                    let mut expected_deps = LinearGuard::new(
                        UnmanagedVec::new(),
                        |v: UnmanagedVec<'_, ItemKey>| v.drop_with(&alloc),
                    );
                    let mut idx = 0u8;
                    while idx < n_items {
                        if (expected_mask & (1u8 << idx)) != 0 {
                            expected_deps
                                .try_push(&alloc, make_item_key(0x77, u32::from(idx)))
                                .map_err(|_| {
                                    Broken::Oracle(MerkleBroken::UnexpectedError(
                                        MerkleError::AllocFailure,
                                    ))
                                })?;
                        }
                        idx += 1;
                    }
                    expected_deps.sort_unstable();
                    if inv.invalidated_dependents.as_slice() != expected_deps.as_slice() {
                        return Err(Broken::Oracle(MerkleBroken::WrongInvalidationClosure));
                    }
                    drop(expected_deps);
                    drop(inv);
                    drop(diff);
                    drop(patched_bytes);

                    let (next_bytes, next_digests) = map_merkle_err(
                        model.seal_full(n_items, false, false, &mut store, plant, &alloc),
                    )?;
                    let next_bytes = LinearGuard::new(next_bytes, |v| v.drop_with(&alloc));
                    if let Some(root_slot) = saved_branch_roots.get_mut(active) {
                        let t = VerifiedModuleTree::open(next_bytes.as_slice())
                            .map_err(|err| Broken::Oracle(MerkleBroken::UnexpectedError(err)))?;
                        *root_slot = Some(t.root_digest());
                    }
                    replace_unmanaged(&mut cur_tree_bytes, LinearGuard::dismiss(next_bytes), &alloc);
                    cur_digests = next_digests;
                }
                // 3: Switch between branch 0 and branch 1; returning to a saved branch matches root.
                3 => {
                    active = 1 - active;
                    let model = *branches
                        .get(active)
                        .ok_or(Broken::Oracle(MerkleBroken::BranchSwitchMismatch))?;
                    let (next_bytes, next_digests) = map_merkle_err(
                        model.seal_full(n_items, false, false, &mut store, plant, &alloc),
                    )?;
                    let next_bytes = LinearGuard::new(next_bytes, |v| v.drop_with(&alloc));
                    let next_root = VerifiedModuleTree::open(next_bytes.as_slice())
                        .map_err(|err| Broken::Oracle(MerkleBroken::UnexpectedError(err)))?
                        .root_digest();
                    if let Some(Some(prev_root)) = saved_branch_roots.get(active)
                        && *prev_root != next_root
                    {
                        return Err(Broken::Oracle(MerkleBroken::BranchSwitchMismatch));
                    }
                    if let Some(root_slot) = saved_branch_roots.get_mut(active) {
                        *root_slot = Some(next_root);
                    }
                    replace_unmanaged(&mut cur_tree_bytes, LinearGuard::dismiss(next_bytes), &alloc);
                    cur_digests = next_digests;
                }
                // 4: Verify zero-copy binary-search lookup & O(1) self-diff.
                _ => {
                    let cur_tree = VerifiedModuleTree::open(cur_tree_bytes.as_slice())
                        .map_err(|err| Broken::Oracle(MerkleBroken::UnexpectedError(err)))?;
                    for entry in cur_tree.iter() {
                        if cur_tree.lookup(entry.key) != Some(entry) {
                            return Err(Broken::Oracle(MerkleBroken::LookupMismatch));
                        }
                    }
                    let self_diff = LinearGuard::new(
                        map_merkle_err(diff_trees(&cur_tree, &cur_tree, &alloc))?,
                        |d| d.drop_with(&alloc),
                    );
                    if !self_diff.is_empty() || self_diff.unchanged != cur_tree.len() {
                        return Err(Broken::Oracle(MerkleBroken::LookupMismatch));
                    }
                }
            }
            step += 1;
        }

        Ok(())
    });
    counting.assert_empty();
    outcome
}

#[test]
fn sim_multi_branch_edit_and_switch_oracle() {
    check(Config::cases(400), |tape| run_branch_oracle(tape, NoPlant));
}

#[test]
fn sim_planted_controls_catch_omitted_surface_digest_and_over_invalidation() {
    controls(Config::cases(400), |tape, plant: MerklePlant| run_branch_oracle(tape, plant));
}

#[test]
fn lexer_canonicalize_preserves_doc_comments_raw_strings_char_lits_and_token_spacing() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);

        // 1. Doc comments (`///` and `/** ... */`) MUST be preserved; non-doc comments dropped.
        let doc_a = canonicalize_surface_text(
            b"/// Computes sum.\r\n// non-doc comment\npub   fn   add(a: u32, b: u32) -> u32",
            &alloc,
        )
        .expect("doc_a");
        let doc_a = LinearGuard::new(doc_a, |v| v.drop_with(&alloc));

        let doc_b = canonicalize_surface_text(
            b"/// Computes sum.\npub fn add(a:u32,b:u32)->u32 /* non-doc */",
            &alloc,
        )
        .expect("doc_b");
        let doc_b = LinearGuard::new(doc_b, |v| v.drop_with(&alloc));
        assert_eq!(doc_a.as_slice(), doc_b.as_slice());
        assert_eq!(doc_a.as_slice(), b"/// Computes sum.\npub fn add(a:u32,b:u32)->u32");

        let doc_changed = canonicalize_surface_text(
            b"/// Computes product.\npub fn add(a: u32, b: u32) -> u32",
            &alloc,
        )
        .expect("doc_changed");
        let doc_changed = LinearGuard::new(doc_changed, |v| v.drop_with(&alloc));
        assert_ne!(doc_a.as_slice(), doc_changed.as_slice());

        let block_doc = canonicalize_surface_text(
            b"/** Outer doc */  /* non-doc /* nested */ comment */  pub struct S;",
            &alloc,
        )
        .expect("block_doc");
        let block_doc = LinearGuard::new(block_doc, |v| v.drop_with(&alloc));
        assert_eq!(block_doc.as_slice(), b"/** Outer doc */ pub struct S;");

        // 2. Raw strings `r#"// not a comment"#` preserved verbatim!
        let raw_str = canonicalize_surface_text(
            br##"pub const S: &str = r#"// not a comment /* nope */"#; // drop me"##,
            &alloc,
        )
        .expect("raw_str");
        let raw_str = LinearGuard::new(raw_str, |v| v.drop_with(&alloc));
        assert_eq!(
            raw_str.as_slice(),
            br##"pub const S:&str=r#"// not a comment /* nope */"#;"##
        );

        // 3. Char literal `'/'` and division-by-deref `a / *ptr` never turn into comments!
        let char_lit = canonicalize_surface_text(
            b"pub const SLASH: char = '/'; // comment\n",
            &alloc,
        )
        .expect("char_lit");
        let char_lit = LinearGuard::new(char_lit, |v| v.drop_with(&alloc));
        assert_eq!(char_lit.as_slice(), b"pub const SLASH:char='/';");

        let div_deref = canonicalize_surface_text(b"fn f(a: i32, p: &i32) -> i32 { a / *p }", &alloc)
            .expect("div_deref");
        let div_deref = LinearGuard::new(div_deref, |v| v.drop_with(&alloc));
        assert!(
            !div_deref.as_slice().windows(2).any(|w| w == b"/*"),
            "division by deref must never merge into `/*`: {:?}",
            core::str::from_utf8(div_deref.as_slice())
        );

        // 4. Nested block comments `/* outer /* inner */ tail */` dropped cleanly.
        let nested = canonicalize_surface_text(
            b"pub /* outer /* inner */ tail */ fn ok() {}",
            &alloc,
        )
        .expect("nested");
        let nested = LinearGuard::new(nested, |v| v.drop_with(&alloc));
        assert_eq!(nested.as_slice(), b"pub fn ok(){}");

        // 5. Token-merge spacing keeps `& &x` distinct from `&&x`.
        let split_amp = canonicalize_surface_text(b"fn f(x: & &u8)", &alloc).expect("split_amp");
        let split_amp = LinearGuard::new(split_amp, |v| v.drop_with(&alloc));
        let joint_amp = canonicalize_surface_text(b"fn f(x: &&u8)", &alloc).expect("joint_amp");
        let joint_amp = LinearGuard::new(joint_amp, |v| v.drop_with(&alloc));
        assert_ne!(split_amp.as_slice(), joint_amp.as_slice());

        // 6. Invalid UTF-8 is refused loudly.
        match canonicalize_surface_text(&[0xFF, 0xFE], &alloc) {
            Err(err) => assert_eq!(err, MerkleError::InvalidUtf8),
            Ok(v) => {
                v.drop_with(&alloc);
                panic!("expected InvalidUtf8 for non-UTF-8 input");
            }
        }
    });
    counting.assert_empty();
}
