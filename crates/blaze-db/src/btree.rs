//! Copy-on-Write 4 KiB page B+Tree with per-page 64-bit BLAKE3 integrity tags.
//!
//! - Leaf and internal 4 KiB pages carry a 32-byte header (`BZBT` magic, node kind, entry count,
//!   self-identifying PBA, `txg`, 64-bit BLAKE3 tag) and a 16-byte end-of-page trailer (`TBZB`
//!   magic + mirrored 64-bit BLAKE3 tag) verified on load.
//! - Supports `get`, `insert` (CoW path copy + balanced byte-midpoint leaf/internal splits),
//!   `delete` (with sibling borrowing, coalescing/rebalancing, and root collapse), `scan_range`,
//!   `scan_all`, `count`, and `collect_pages`.
//! - Serves both primary table B+Trees (`pk_sort_key -> BZRW01 row bytes`) and secondary index
//!   B+Trees (`(indexed_col_sort_key, pk_sort_key) -> empty`).

#![blaze::sans_io]

use core::alloc::Allocator;
use core::cmp::Ordering;

use blaze_own::Vec;
use bstd::digest::Blake3;
use bstd::storage::{BLOCK_SIZE, Block4K, BlockDriver};

use crate::error::DbError;
use crate::pager::Pager;
use crate::record::{MAX_KEY_BYTES, MAX_ROW_BYTES};

const BTREE_MAGIC: [u8; 4] = *b"BZBT";
const BTREE_TRAILER_MAGIC: [u8; 4] = *b"TBZB";
const BTREE_HASH_DOMAIN: &[u8; 32] = b"blaze-db.btree_page.v1\0\0\0\0\0\0\0\0\0\0";

const NODE_HEADER_LEN: usize = 32;
const NODE_TRAILER_LEN: usize = 16;
const NODE_BODY_LEN: usize = BLOCK_SIZE - NODE_HEADER_LEN - NODE_TRAILER_LEN;

/// Underflow threshold in encoded body bytes (~35% of usable page body) triggering sibling borrow
/// or coalescing during [`delete`].
const UNDERFLOW_BYTES: usize = NODE_BODY_LEN / 3;

const KIND_LEAF: u8 = 1;
const KIND_INTERNAL: u8 = 2;

/// Key bound for [`scan_range`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum KeyBound<'a> {
    Unbounded,
    Included(&'a [u8]),
    Excluded(&'a [u8]),
}

/// Outcome of a CoW B+Tree [`insert`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct InsertOutcome {
    pub root_pba: u64,
    pub replaced: bool,
}

/// Outcome of a CoW B+Tree [`delete`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DeleteOutcome {
    pub root_pba: u64,
    pub deleted: bool,
}

struct LeafNode<A: Allocator> {
    entries: Vec<(Vec<u8, A>, Vec<u8, A>), A>,
}

struct InternalNode<A: Allocator> {
    /// `children.len() == keys.len() + 1` always.
    keys: Vec<Vec<u8, A>, A>,
    children: Vec<u64, A>,
}

enum DecodedNode<A: Allocator> {
    Leaf(LeafNode<A>),
    Internal(InternalNode<A>),
}

enum InsertStep<A: Allocator> {
    Updated { new_pba: u64, replaced: bool },
    Split { left_pba: u64, sep_key: Vec<u8, A>, right_pba: u64, replaced: bool },
}

enum DeleteStep {
    NotFound,
    Deleted { new_pba: u64, body_bytes: usize, empty: bool },
}

impl<A: Allocator> LeafNode<A> {
    fn encoded_body_len(&self) -> usize {
        let mut total = 0usize;
        for (k, v) in self.entries.as_slice() {
            total = total.saturating_add(4 + k.len() + v.len());
        }
        total
    }
}

impl<A: Allocator> InternalNode<A> {
    fn encoded_body_len(&self) -> usize {
        let mut total = 8usize;
        for k in self.keys.as_slice() {
            total = total.saturating_add(10 + k.len());
        }
        total
    }
}

/// Point lookup for exact `key` in the B+Tree rooted at `root_pba` (`0` = empty tree).
pub fn get<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    root_pba: u64,
    key: &[u8],
) -> Result<Option<Vec<u8, A>>, DbError> {
    if root_pba == 0 {
        return Ok(None);
    }
    let alloc = pager.allocator();
    let mut current = root_pba;
    loop {
        match read_node(pager, current, alloc)? {
            DecodedNode::Leaf(leaf) => {
                let idx = leaf
                    .entries
                    .as_slice()
                    .binary_search_by(|(k, _)| k.as_slice().cmp(key));
                match idx {
                    Ok(pos) => {
                        let Some((_, val)) = leaf.entries.get(pos) else {
                            return Ok(None);
                        };
                        return Ok(Some(Vec::from_slice_in(val.as_slice(), alloc)));
                    }
                    Err(_) => return Ok(None),
                }
            }
            DecodedNode::Internal(internal) => {
                let child_idx = find_child_index(internal.keys.as_slice(), key);
                let Some(&child_pba) = internal.children.get(child_idx) else {
                    return Err(DbError::CorruptPage {
                        page: current,
                        reason: "missing internal child pointer",
                    });
                };
                current = child_pba;
            }
        }
    }
}

/// Inserts or updates `(key, value)` in the CoW B+Tree rooted at `root_pba`.
///
/// Allocates fresh pages along the root-to-leaf path, retires superseded pages, and splits
/// overflowing leaf/internal nodes cleanly.
pub fn insert<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    root_pba: u64,
    key: &[u8],
    value: &[u8],
) -> Result<InsertOutcome, DbError> {
    if key.len() > MAX_KEY_BYTES {
        return Err(DbError::KeyTooLarge { len: key.len(), max: MAX_KEY_BYTES });
    }
    if value.len() > MAX_ROW_BYTES {
        return Err(DbError::ValueTooLarge { len: value.len(), max: MAX_ROW_BYTES });
    }
    let alloc = pager.allocator();
    if root_pba == 0 {
        let mut entries = Vec::try_with_capacity_in(1, alloc)?;
        entries
            .try_push((Vec::from_slice_in(key, alloc), Vec::from_slice_in(value, alloc)))
            .map_err(|_| DbError::AllocFailed)?;
        let leaf = LeafNode { entries };
        let new_pba = write_leaf_node(pager, &leaf)?;
        return Ok(InsertOutcome { root_pba: new_pba, replaced: false });
    }

    match insert_recursive(pager, root_pba, key, value, alloc)? {
        InsertStep::Updated { new_pba, replaced } => {
            Ok(InsertOutcome { root_pba: new_pba, replaced })
        }
        InsertStep::Split { left_pba, sep_key, right_pba, replaced } => {
            let mut keys = Vec::try_with_capacity_in(1, alloc)?;
            keys.try_push(sep_key).map_err(|_| DbError::AllocFailed)?;
            let mut children = Vec::try_with_capacity_in(2, alloc)?;
            children.try_push(left_pba).map_err(|_| DbError::AllocFailed)?;
            children.try_push(right_pba).map_err(|_| DbError::AllocFailed)?;
            let root = InternalNode { keys, children };
            let new_root = write_internal_node(pager, &root)?;
            Ok(InsertOutcome { root_pba: new_root, replaced })
        }
    }
}

fn insert_recursive<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    node_pba: u64,
    key: &[u8],
    value: &[u8],
    alloc: A,
) -> Result<InsertStep<A>, DbError> {
    match read_node(pager, node_pba, alloc)? {
        DecodedNode::Leaf(mut leaf) => {
            let replaced = match leaf
                .entries
                .as_slice()
                .binary_search_by(|(k, _)| k.as_slice().cmp(key))
            {
                Ok(pos) => {
                    if let Some((_, existing_val)) = leaf.entries.get_mut(pos) {
                        *existing_val = Vec::from_slice_in(value, alloc);
                    }
                    true
                }
                Err(pos) => {
                    leaf.entries.insert_shift(
                        pos,
                        (Vec::from_slice_in(key, alloc), Vec::from_slice_in(value, alloc)),
                    );
                    false
                }
            };

            if leaf.encoded_body_len() <= NODE_BODY_LEN {
                let new_pba = write_leaf_node(pager, &leaf)?;
                pager.retire_page(node_pba)?;
                return Ok(InsertStep::Updated { new_pba, replaced });
            }

            // Balanced split verifying that BOTH halves fit within NODE_BODY_LEN.
            let split_idx = choose_leaf_split_index(leaf.entries.as_slice())
                .ok_or(DbError::RowTooLarge { len: value.len(), max: MAX_ROW_BYTES })?;
            let right_entries = leaf.entries.split_off(split_idx);
            let Some((first_right_key, _)) = right_entries.first() else {
                return Err(DbError::RowTooLarge { len: value.len(), max: MAX_ROW_BYTES });
            };
            let sep_key = Vec::from_slice_in(first_right_key.as_slice(), alloc);
            let right_leaf = LeafNode { entries: right_entries };

            let left_pba = write_leaf_node(pager, &leaf)?;
            let right_pba = match write_leaf_node(pager, &right_leaf) {
                Ok(pba) => pba,
                Err(err) => {
                    let _ = pager.retire_page(left_pba);
                    return Err(err);
                }
            };
            pager.retire_page(node_pba)?;
            Ok(InsertStep::Split { left_pba, sep_key, right_pba, replaced })
        }
        DecodedNode::Internal(mut internal) => {
            let child_idx = find_child_index(internal.keys.as_slice(), key);
            let Some(&child_pba) = internal.children.get(child_idx) else {
                return Err(DbError::CorruptPage {
                    page: node_pba,
                    reason: "missing internal child pointer",
                });
            };
            let child_step = insert_recursive(pager, child_pba, key, value, alloc)?;

            match child_step {
                InsertStep::Updated { new_pba, replaced } => {
                    if let Some(slot) = internal.children.get_mut(child_idx) {
                        *slot = new_pba;
                    }
                    let my_new_pba = write_internal_node(pager, &internal)?;
                    pager.retire_page(node_pba)?;
                    Ok(InsertStep::Updated { new_pba: my_new_pba, replaced })
                }
                InsertStep::Split { left_pba, sep_key, right_pba, replaced } => {
                    if let Some(slot) = internal.children.get_mut(child_idx) {
                        *slot = left_pba;
                    }
                    internal.keys.insert_shift(child_idx, sep_key);
                    internal.children.insert_shift(child_idx + 1, right_pba);

                    if internal.encoded_body_len() <= NODE_BODY_LEN {
                        let my_new_pba = write_internal_node(pager, &internal)?;
                        pager.retire_page(node_pba)?;
                        return Ok(InsertStep::Updated { new_pba: my_new_pba, replaced });
                    }

                    // Split internal node: promote middle separator key up to parent.
                    let mid = internal.keys.len() / 2;
                    let mut right_keys = internal.keys.split_off(mid);
                    let promoted_key = right_keys.remove_shift(0);
                    let right_children = internal.children.split_off(mid + 1);

                    let right_internal =
                        InternalNode { keys: right_keys, children: right_children };
                    let my_left_pba = write_internal_node(pager, &internal)?;
                    let my_right_pba = match write_internal_node(pager, &right_internal) {
                        Ok(pba) => pba,
                        Err(err) => {
                            let _ = pager.retire_page(my_left_pba);
                            return Err(err);
                        }
                    };
                    pager.retire_page(node_pba)?;
                    Ok(InsertStep::Split {
                        left_pba: my_left_pba,
                        sep_key: promoted_key,
                        right_pba: my_right_pba,
                        replaced,
                    })
                }
            }
        }
    }
}

/// Deletes `key` from the CoW B+Tree rooted at `root_pba`, coalescing or borrowing from siblings
/// on underflow and collapsing the root when empty or single-child.
pub fn delete<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    root_pba: u64,
    key: &[u8],
) -> Result<DeleteOutcome, DbError> {
    if root_pba == 0 {
        return Ok(DeleteOutcome { root_pba: 0, deleted: false });
    }
    let alloc = pager.allocator();
    match delete_recursive(pager, root_pba, key, alloc)? {
        DeleteStep::NotFound => Ok(DeleteOutcome { root_pba, deleted: false }),
        DeleteStep::Deleted { new_pba, empty, .. } => {
            if empty {
                pager.retire_page(new_pba)?;
                return Ok(DeleteOutcome { root_pba: 0, deleted: true });
            }
            // Collapse internal root if it has 0 separator keys (1 child).
            if let DecodedNode::Internal(internal) = read_node(pager, new_pba, alloc)?
                && internal.keys.is_empty()
                && let Some(&only_child) = internal.children.first()
            {
                pager.retire_page(new_pba)?;
                return Ok(DeleteOutcome { root_pba: only_child, deleted: true });
            }
            Ok(DeleteOutcome { root_pba: new_pba, deleted: true })
        }
    }
}

fn delete_recursive<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    node_pba: u64,
    key: &[u8],
    alloc: A,
) -> Result<DeleteStep, DbError> {
    match read_node(pager, node_pba, alloc)? {
        DecodedNode::Leaf(mut leaf) => {
            let Ok(pos) = leaf
                .entries
                .as_slice()
                .binary_search_by(|(k, _)| k.as_slice().cmp(key))
            else {
                return Ok(DeleteStep::NotFound);
            };
            let _ = leaf.entries.remove_shift(pos);
            let body_bytes = leaf.encoded_body_len();
            let empty = leaf.entries.is_empty();
            let new_pba = write_leaf_node(pager, &leaf)?;
            pager.retire_page(node_pba)?;
            Ok(DeleteStep::Deleted { new_pba, body_bytes, empty })
        }
        DecodedNode::Internal(mut internal) => {
            let child_idx = find_child_index(internal.keys.as_slice(), key);
            let Some(&child_pba) = internal.children.get(child_idx) else {
                return Err(DbError::CorruptPage {
                    page: node_pba,
                    reason: "missing internal child pointer",
                });
            };
            let DeleteStep::Deleted { new_pba: new_child_pba, body_bytes, empty } =
                delete_recursive(pager, child_pba, key, alloc)?
            else {
                return Ok(DeleteStep::NotFound);
            };

            if let Some(slot) = internal.children.get_mut(child_idx) {
                *slot = new_child_pba;
            }

            // Rebalance when child is empty or underflowing and we have at least one sibling.
            if (empty || body_bytes < UNDERFLOW_BYTES) && internal.children.len() > 1 {
                rebalance_child(pager, &mut internal, child_idx, alloc)?;
            }

            let my_body = internal.encoded_body_len();
            let my_empty = internal.children.is_empty();
            let my_pba = write_internal_node(pager, &internal)?;
            pager.retire_page(node_pba)?;
            Ok(DeleteStep::Deleted { new_pba: my_pba, body_bytes: my_body, empty: my_empty })
        }
    }
}

/// Attempts to merge (`coalesce`) or borrow entries between `internal.children[child_idx]` and an
/// adjacent sibling so B+Tree pages stay balanced under delete-heavy workloads.
fn rebalance_child<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    internal: &mut InternalNode<A>,
    child_idx: usize,
    alloc: A,
) -> Result<(), DbError> {
    let (left_idx, right_idx) = if child_idx > 0 {
        (child_idx - 1, child_idx)
    } else {
        (0, 1)
    };
    let (Some(&left_pba), Some(&right_pba)) =
        (internal.children.get(left_idx), internal.children.get(right_idx))
    else {
        return Ok(());
    };

    let left_node = read_node(pager, left_pba, alloc)?;
    let right_node = read_node(pager, right_pba, alloc)?;

    match (left_node, right_node) {
        (DecodedNode::Leaf(mut left), DecodedNode::Leaf(mut right)) => {
            let left_bytes = left.encoded_body_len();
            let right_bytes = right.encoded_body_len();
            let combined = left_bytes.saturating_add(right_bytes);
            if combined <= NODE_BODY_LEN {
                // Coalesce right leaf into left leaf and remove separator key.
                for entry in right.entries.as_slice() {
                    left.entries
                        .try_push((
                            Vec::from_slice_in(entry.0.as_slice(), alloc),
                            Vec::from_slice_in(entry.1.as_slice(), alloc),
                        ))
                        .map_err(|_| DbError::AllocFailed)?;
                }
                let merged_pba = write_leaf_node(pager, &left)?;
                pager.retire_page(left_pba)?;
                pager.retire_page(right_pba)?;
                if let Some(slot) = internal.children.get_mut(left_idx) {
                    *slot = merged_pba;
                }
                let _ = internal.children.remove_shift(right_idx);
                let _ = internal.keys.remove_shift(left_idx);
            } else if left_bytes < UNDERFLOW_BYTES && right.entries.len() > 1 {
                // Borrow smallest entry from right sibling if it fits inside left leaf.
                if let Some((rk, rv)) = right.entries.first()
                    && left_bytes + 4 + rk.len() + rv.len() <= NODE_BODY_LEN
                {
                    let borrowed = right.entries.remove_shift(0);
                    left.entries.try_push(borrowed).map_err(|_| DbError::AllocFailed)?;
                    if let Some((new_sep, _)) = right.entries.first()
                        && let Some(sep_slot) = internal.keys.get_mut(left_idx)
                    {
                        *sep_slot = Vec::from_slice_in(new_sep.as_slice(), alloc);
                    }
                    let new_left = write_leaf_node(pager, &left)?;
                    let new_right = write_leaf_node(pager, &right)?;
                    pager.retire_page(left_pba)?;
                    pager.retire_page(right_pba)?;
                    if let Some(slot) = internal.children.get_mut(left_idx) {
                        *slot = new_left;
                    }
                    if let Some(slot) = internal.children.get_mut(right_idx) {
                        *slot = new_right;
                    }
                }
            } else if right_bytes < UNDERFLOW_BYTES && left.entries.len() > 1 {
                // Borrow largest entry from left sibling if it fits inside right leaf.
                if let Some((lk, lv)) = left.entries.last()
                    && right_bytes + 4 + lk.len() + lv.len() <= NODE_BODY_LEN
                    && let Some(borrowed) = left.entries.pop()
                {
                    let new_sep = Vec::from_slice_in(borrowed.0.as_slice(), alloc);
                    right.entries.insert_shift(0, borrowed);
                    if let Some(sep_slot) = internal.keys.get_mut(left_idx) {
                        *sep_slot = new_sep;
                    }
                    let new_left = write_leaf_node(pager, &left)?;
                    let new_right = write_leaf_node(pager, &right)?;
                    pager.retire_page(left_pba)?;
                    pager.retire_page(right_pba)?;
                    if let Some(slot) = internal.children.get_mut(left_idx) {
                        *slot = new_left;
                    }
                    if let Some(slot) = internal.children.get_mut(right_idx) {
                        *slot = new_right;
                    }
                }
            }
        }
        (DecodedNode::Internal(mut left), DecodedNode::Internal(right)) => {
            let Some(sep) = internal.keys.get(left_idx) else {
                return Ok(());
            };
            let sep_cost = 10 + sep.len();
            let combined = left
                .encoded_body_len()
                .saturating_add(right.encoded_body_len().saturating_sub(8))
                .saturating_add(sep_cost);
            if combined <= NODE_BODY_LEN {
                let pulled_sep = internal.keys.remove_shift(left_idx);
                left.keys.try_push(pulled_sep).map_err(|_| DbError::AllocFailed)?;
                for k in right.keys.as_slice() {
                    left.keys
                        .try_push(Vec::from_slice_in(k.as_slice(), alloc))
                        .map_err(|_| DbError::AllocFailed)?;
                }
                for &c in right.children.as_slice() {
                    left.children.try_push(c).map_err(|_| DbError::AllocFailed)?;
                }
                pager.retire_page(left_pba)?;
                pager.retire_page(right_pba)?;
                let merged_pba = write_internal_node(pager, &left)?;
                if let Some(slot) = internal.children.get_mut(left_idx) {
                    *slot = merged_pba;
                }
                let _ = internal.children.remove_shift(right_idx);
            }
        }
        (DecodedNode::Leaf(_), DecodedNode::Internal(_))
        | (DecodedNode::Internal(_), DecodedNode::Leaf(_)) => {
            return Err(DbError::CorruptPage {
                page: left_pba,
                reason: "mismatched B+Tree sibling node heights",
            });
        }
    }
    Ok(())
}

/// Scans all `(key, value)` pairs within `[start, end]` in strictly ascending key order, pruning
/// subtrees outside the requested range in O(height + K).
pub fn scan_range<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    root_pba: u64,
    start: KeyBound<'_>,
    end: KeyBound<'_>,
) -> Result<Vec<(Vec<u8, A>, Vec<u8, A>), A>, DbError> {
    let alloc = pager.allocator();
    let mut out = Vec::new_in(alloc);
    if root_pba == 0 {
        return Ok(out);
    }
    scan_range_recursive(pager, root_pba, start, end, &mut out, alloc)?;
    Ok(out)
}

/// Scans every `(key, value)` pair in the B+Tree in ascending key order.
pub fn scan_all<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    root_pba: u64,
) -> Result<Vec<(Vec<u8, A>, Vec<u8, A>), A>, DbError> {
    scan_range(pager, root_pba, KeyBound::Unbounded, KeyBound::Unbounded)
}

/// Counts total entries in the B+Tree rooted at `root_pba`.
pub fn count<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    root_pba: u64,
) -> Result<u64, DbError> {
    if root_pba == 0 {
        return Ok(0);
    }
    let alloc = pager.allocator();
    count_recursive(pager, root_pba, alloc)
}

/// Collects every live page PBA reachable from `root_pba` (useful for table drops & integrity DST).
pub fn collect_pages<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    root_pba: u64,
) -> Result<Vec<u64, A>, DbError> {
    let alloc = pager.allocator();
    let mut out = Vec::new_in(alloc);
    if root_pba == 0 {
        return Ok(out);
    }
    collect_pages_recursive(pager, root_pba, &mut out, alloc)?;
    Ok(out)
}

fn scan_range_recursive<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    node_pba: u64,
    start: KeyBound<'_>,
    end: KeyBound<'_>,
    out: &mut Vec<(Vec<u8, A>, Vec<u8, A>), A>,
    alloc: A,
) -> Result<(), DbError> {
    match read_node(pager, node_pba, alloc)? {
        DecodedNode::Leaf(leaf) => {
            let start_idx = match start {
                KeyBound::Unbounded => 0,
                KeyBound::Included(k) => leaf.entries.as_slice().partition_point(|(ek, _)| {
                    ek.as_slice().cmp(k) == Ordering::Less
                }),
                KeyBound::Excluded(k) => leaf.entries.as_slice().partition_point(|(ek, _)| {
                    ek.as_slice().cmp(k) != Ordering::Greater
                }),
            };
            for (k, v) in leaf.entries.as_slice().get(start_idx..).unwrap_or(&[]) {
                if !within_upper_bound(k.as_slice(), end) {
                    break;
                }
                out.try_push((
                    Vec::from_slice_in(k.as_slice(), alloc),
                    Vec::from_slice_in(v.as_slice(), alloc),
                ))
                .map_err(|_| DbError::AllocFailed)?;
            }
            Ok(())
        }
        DecodedNode::Internal(internal) => {
            let first_child = match start {
                KeyBound::Unbounded => 0,
                KeyBound::Included(k) | KeyBound::Excluded(k) => {
                    find_child_index(internal.keys.as_slice(), k)
                }
            };
            for ci in first_child..internal.children.len() {
                // Child `ci` holds keys >= internal.keys[ci - 1] (when ci > 0).
                if ci > 0
                    && let Some(min_key) = internal.keys.get(ci - 1)
                    && !within_upper_bound(min_key.as_slice(), end)
                {
                    break;
                }
                if let Some(&child_pba) = internal.children.get(ci) {
                    scan_range_recursive(pager, child_pba, start, end, out, alloc)?;
                }
            }
            Ok(())
        }
    }
}

fn count_recursive<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    node_pba: u64,
    alloc: A,
) -> Result<u64, DbError> {
    match read_node(pager, node_pba, alloc)? {
        DecodedNode::Leaf(leaf) => Ok(u64::try_from(leaf.entries.len()).unwrap_or(u64::MAX)),
        DecodedNode::Internal(internal) => {
            let mut total = 0u64;
            for &child in internal.children.as_slice() {
                total = total.saturating_add(count_recursive(pager, child, alloc)?);
            }
            Ok(total)
        }
    }
}

fn collect_pages_recursive<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    node_pba: u64,
    out: &mut Vec<u64, A>,
    alloc: A,
) -> Result<(), DbError> {
    out.try_push(node_pba).map_err(|_| DbError::AllocFailed)?;
    if let DecodedNode::Internal(internal) = read_node(pager, node_pba, alloc)? {
        for &child in internal.children.as_slice() {
            collect_pages_recursive(pager, child, out, alloc)?;
        }
    }
    Ok(())
}

fn within_upper_bound(key: &[u8], end: KeyBound<'_>) -> bool {
    match end {
        KeyBound::Unbounded => true,
        KeyBound::Included(hi) => key <= hi,
        KeyBound::Excluded(hi) => key < hi,
    }
}

/// Returns child index `i` such that `keys[i - 1] <= key < keys[i]`.
fn find_child_index<A: Allocator>(keys: &[Vec<u8, A>], key: &[u8]) -> usize {
    keys.partition_point(|sep| sep.as_slice() <= key)
}

/// Selects the most balanced split index `1..entries.len()` where BOTH left and right encoded
/// leaf body sizes fit within `NODE_BODY_LEN`.
fn choose_leaf_split_index<A: Allocator>(entries: &[(Vec<u8, A>, Vec<u8, A>)]) -> Option<usize> {
    if entries.len() < 2 {
        return None;
    }
    let total_bytes: usize = entries.iter().map(|(k, v)| 4 + k.len() + v.len()).sum();
    let mut left_bytes = 0usize;
    let mut best: Option<(usize, usize)> = None;
    for idx in 1..entries.len() {
        let Some((k, v)) = entries.get(idx - 1) else {
            break;
        };
        left_bytes = left_bytes.saturating_add(4 + k.len() + v.len());
        let right_bytes = total_bytes.saturating_sub(left_bytes);
        if left_bytes <= NODE_BODY_LEN && right_bytes <= NODE_BODY_LEN {
            let imbalance = left_bytes.abs_diff(right_bytes);
            match best {
                None => best = Some((idx, imbalance)),
                Some((_, best_imb)) if imbalance < best_imb => best = Some((idx, imbalance)),
                Some(_) => {}
            }
        }
    }
    best.map(|(idx, _)| idx)
}

// ============================================================================
// Page Serialization & BLAKE3 Integrity Verification
// ============================================================================

fn compute_btree_tag(header_prefix: &[u8], body: &[u8]) -> u64 {
    let mut hasher = Blake3::new();
    hasher.update(BTREE_HASH_DOMAIN);
    hasher.update(header_prefix);
    hasher.update(body);
    let digest = hasher.finalize();
    read_u64_le(&digest, 0)
}

fn finalize_btree_page(
    block: &mut Block4K,
    kind: u8,
    entry_count: u16,
    pba: u64,
    txg: u64,
) {
    let raw = block.as_bytes_mut();
    copy_into(raw, 0, &BTREE_MAGIC);
    raw[4] = kind;
    raw[5] = 0;
    copy_into(raw, 6, &entry_count.to_le_bytes());
    copy_into(raw, 8, &pba.to_le_bytes());
    copy_into(raw, 16, &txg.to_le_bytes());

    let tag = compute_btree_tag(
        raw.get(0..24).unwrap_or(&[]),
        raw.get(NODE_HEADER_LEN..NODE_HEADER_LEN + NODE_BODY_LEN).unwrap_or(&[]),
    );
    copy_into(raw, 24, &tag.to_le_bytes());
    copy_into(raw, 4080, &BTREE_TRAILER_MAGIC);
    copy_into(raw, 4084, &0u32.to_le_bytes());
    copy_into(raw, 4088, &tag.to_le_bytes());
}

fn write_leaf_node<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    leaf: &LeafNode<A>,
) -> Result<u64, DbError> {
    let pba = pager.alloc_page()?;
    let txg = pager.active_txg();
    let count = u16::try_from(leaf.entries.len()).map_err(|_| DbError::RowTooLarge {
        len: leaf.entries.len(),
        max: usize::from(u16::MAX),
    })?;
    let mut block = Block4K::ZERO;
    let raw = block.as_bytes_mut();
    let mut cursor = NODE_HEADER_LEN;

    for (k, v) in leaf.entries.as_slice() {
        let klen = u16::try_from(k.len())
            .map_err(|_| DbError::KeyTooLarge { len: k.len(), max: MAX_KEY_BYTES })?;
        let vlen = u16::try_from(v.len())
            .map_err(|_| DbError::ValueTooLarge { len: v.len(), max: MAX_ROW_BYTES })?;
        if cursor + 4 + k.len() + v.len() > NODE_HEADER_LEN + NODE_BODY_LEN {
            return Err(DbError::RowTooLarge {
                len: cursor + 4 + k.len() + v.len() - NODE_HEADER_LEN,
                max: NODE_BODY_LEN,
            });
        }
        copy_into(raw, cursor, &klen.to_le_bytes());
        copy_into(raw, cursor + 2, &vlen.to_le_bytes());
        cursor += 4;
        copy_into(raw, cursor, k.as_slice());
        cursor += k.len();
        copy_into(raw, cursor, v.as_slice());
        cursor += v.len();
    }

    finalize_btree_page(&mut block, KIND_LEAF, count, pba, txg);
    pager.write_page(pba, block)?;
    Ok(pba)
}

fn write_internal_node<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    internal: &InternalNode<A>,
) -> Result<u64, DbError> {
    if internal.children.len() != internal.keys.len() + 1 {
        return Err(DbError::CorruptPage {
            page: 0,
            reason: "internal node children count mismatch",
        });
    }
    let pba = pager.alloc_page()?;
    let txg = pager.active_txg();
    let count = u16::try_from(internal.keys.len()).map_err(|_| DbError::KeyTooLarge {
        len: internal.keys.len(),
        max: usize::from(u16::MAX),
    })?;
    let mut block = Block4K::ZERO;
    let raw = block.as_bytes_mut();
    let mut cursor = NODE_HEADER_LEN;

    let leftmost = *internal.children.first().ok_or(DbError::CorruptPage {
        page: pba,
        reason: "internal node missing leftmost child",
    })?;
    copy_into(raw, cursor, &leftmost.to_le_bytes());
    cursor += 8;

    for (i, k) in internal.keys.as_slice().iter().enumerate() {
        let klen = u16::try_from(k.len())
            .map_err(|_| DbError::KeyTooLarge { len: k.len(), max: MAX_KEY_BYTES })?;
        let child_pba = *internal.children.get(i + 1).ok_or(DbError::CorruptPage {
            page: pba,
            reason: "internal node missing right child",
        })?;
        if cursor + 10 + k.len() > NODE_HEADER_LEN + NODE_BODY_LEN {
            return Err(DbError::KeyTooLarge {
                len: cursor + 10 + k.len() - NODE_HEADER_LEN,
                max: NODE_BODY_LEN,
            });
        }
        copy_into(raw, cursor, &klen.to_le_bytes());
        copy_into(raw, cursor + 2, &child_pba.to_le_bytes());
        cursor += 10;
        copy_into(raw, cursor, k.as_slice());
        cursor += k.len();
    }

    finalize_btree_page(&mut block, KIND_INTERNAL, count, pba, txg);
    pager.write_page(pba, block)?;
    Ok(pba)
}

fn read_node<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    expected_pba: u64,
    alloc: A,
) -> Result<DecodedNode<A>, DbError> {
    let block = pager.read_page(expected_pba)?;
    let raw = block.as_bytes();
    if raw.get(0..4).unwrap_or(&[]) != BTREE_MAGIC {
        return Err(DbError::CorruptPage { page: expected_pba, reason: "invalid B+Tree magic" });
    }
    if raw.get(4080..4084).unwrap_or(&[]) != BTREE_TRAILER_MAGIC {
        return Err(DbError::CorruptPage { page: expected_pba, reason: "torn B+Tree trailer" });
    }
    let page_pba = read_u64_le(raw, 8);
    if page_pba != expected_pba {
        return Err(DbError::CorruptPage { page: expected_pba, reason: "misdirected B+Tree LBA" });
    }
    let stored_tag = read_u64_le(raw, 24);
    let trailer_tag = read_u64_le(raw, 4088);
    if stored_tag != trailer_tag {
        return Err(DbError::CorruptPage {
            page: expected_pba,
            reason: "torn B+Tree checksum mirror",
        });
    }
    let actual_tag = compute_btree_tag(
        raw.get(0..24).unwrap_or(&[]),
        raw.get(NODE_HEADER_LEN..NODE_HEADER_LEN + NODE_BODY_LEN).unwrap_or(&[]),
    );
    if stored_tag != actual_tag {
        return Err(DbError::CorruptPage {
            page: expected_pba,
            reason: "B+Tree BLAKE3 checksum mismatch",
        });
    }

    let kind = raw[4];
    let entry_count = usize::from(read_u16_le(raw, 6));
    let mut cursor = NODE_HEADER_LEN;
    let body_end = NODE_HEADER_LEN + NODE_BODY_LEN;

    match kind {
        KIND_LEAF => {
            let mut entries = Vec::try_with_capacity_in(entry_count, alloc)?;
            for _ in 0..entry_count {
                if cursor + 4 > body_end {
                    return Err(DbError::CorruptPage {
                        page: expected_pba,
                        reason: "truncated leaf entry header",
                    });
                }
                let klen = usize::from(read_u16_le(raw, cursor));
                let vlen = usize::from(read_u16_le(raw, cursor + 2));
                cursor += 4;
                let Some(k_end) = cursor.checked_add(klen) else {
                    return Err(DbError::CorruptPage {
                        page: expected_pba,
                        reason: "leaf key length overflow",
                    });
                };
                let Some(v_end) = k_end.checked_add(vlen) else {
                    return Err(DbError::CorruptPage {
                        page: expected_pba,
                        reason: "leaf val length overflow",
                    });
                };
                if v_end > body_end {
                    return Err(DbError::CorruptPage {
                        page: expected_pba,
                        reason: "leaf entry exceeds page body",
                    });
                }
                let k_slice = raw.get(cursor..k_end).ok_or(DbError::CorruptPage {
                    page: expected_pba,
                    reason: "leaf key slice out of bounds",
                })?;
                let v_slice = raw.get(k_end..v_end).ok_or(DbError::CorruptPage {
                    page: expected_pba,
                    reason: "leaf value slice out of bounds",
                })?;
                entries
                    .try_push((Vec::from_slice_in(k_slice, alloc), Vec::from_slice_in(v_slice, alloc)))
                    .map_err(|_| DbError::AllocFailed)?;
                cursor = v_end;
            }
            Ok(DecodedNode::Leaf(LeafNode { entries }))
        }
        KIND_INTERNAL => {
            if cursor + 8 > body_end {
                return Err(DbError::CorruptPage {
                    page: expected_pba,
                    reason: "truncated internal leftmost child",
                });
            }
            let leftmost = read_u64_le(raw, cursor);
            cursor += 8;
            let mut keys = Vec::try_with_capacity_in(entry_count, alloc)?;
            let mut children = Vec::try_with_capacity_in(entry_count + 1, alloc)?;
            children.try_push(leftmost).map_err(|_| DbError::AllocFailed)?;
            for _ in 0..entry_count {
                if cursor + 10 > body_end {
                    return Err(DbError::CorruptPage {
                        page: expected_pba,
                        reason: "truncated internal entry header",
                    });
                }
                let klen = usize::from(read_u16_le(raw, cursor));
                let child_pba = read_u64_le(raw, cursor + 2);
                cursor += 10;
                let Some(k_end) = cursor.checked_add(klen) else {
                    return Err(DbError::CorruptPage {
                        page: expected_pba,
                        reason: "internal key length overflow",
                    });
                };
                if k_end > body_end {
                    return Err(DbError::CorruptPage {
                        page: expected_pba,
                        reason: "internal key exceeds page body",
                    });
                }
                let k_slice = raw.get(cursor..k_end).ok_or(DbError::CorruptPage {
                    page: expected_pba,
                    reason: "internal key slice out of bounds",
                })?;
                keys.try_push(Vec::from_slice_in(k_slice, alloc))
                    .map_err(|_| DbError::AllocFailed)?;
                children.try_push(child_pba).map_err(|_| DbError::AllocFailed)?;
                cursor = k_end;
            }
            Ok(DecodedNode::Internal(InternalNode { keys, children }))
        }
        _ => Err(DbError::CorruptPage { page: expected_pba, reason: "unknown B+Tree node kind" }),
    }
}

fn copy_into(dst: &mut [u8], off: usize, src: &[u8]) {
    if let Some(target) = dst.get_mut(off..off + src.len()) {
        target.copy_from_slice(src);
    }
}

fn read_u16_le(src: &[u8], off: usize) -> u16 {
    let Some(slice) = src.get(off..off + 2) else {
        return 0;
    };
    let Ok(arr) = <[u8; 2]>::try_from(slice) else {
        return 0;
    };
    u16::from_le_bytes(arr)
}

fn read_u64_le(src: &[u8], off: usize) -> u64 {
    let Some(slice) = src.get(off..off + 8) else {
        return 0;
    };
    let Ok(arr) = <[u8; 8]>::try_from(slice) else {
        return 0;
    };
    u64::from_le_bytes(arr)
}
