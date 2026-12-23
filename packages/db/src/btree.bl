//! Copy-on-Write 4 KiB page B+Tree with per-page 64-bit BLAKE3 integrity tags.
//!
//! - Leaf and internal 4 KiB pages carry a 32-byte header (`BZBT` magic, kind, version, entry count,
//!   self-identifying PBA, `txg`, 64-bit BLAKE3 tag) and a 16-byte end-of-page trailer (`TBZB`
//!   magic + mirrored 64-bit BLAKE3 tag) verified on load.
//! - Supports `get`, `insert` (CoW path copy + balanced byte-midpoint leaf/internal splits),
//!   `delete` (with sibling borrowing, coalescing/rebalancing, and root collapse), `scan_range`,
//!   `scan_all`, `count`, and `collect_pages`.
//! - Serves both primary table B+Trees (`pk_sort_key -> BZRW01 row bytes`) and secondary index
//!   B+Trees (`(indexed_col_sort_key, pk_sort_key) -> empty`).

#![blaze::sans_io]

use core::alloc::Allocator;
use core::cell::Cell;
use core::cmp::Ordering;

use blaze_own::{Alloc, DropWith, Erased, LinearGuard, cap::Vec, replace_linear};
use bstd::digest::Blake3;
use bstd::storage::{BLOCK_SIZE, Block4K, BlockDriver};

use crate::error::DbError;
use crate::pager::{PageRef, Pager};
use crate::record::{MAX_KEY_BYTES, MAX_ROW_BYTES};

const BTREE_MAGIC: [u8; 4] = *b"BZBT";
const BTREE_TRAILER_MAGIC: [u8; 8] = *b"TBZB\0\0\0\0";
const BTREE_HASH_DOMAIN: &[u8; 32] = b"blaze-db.btree_page.v2\0\0\0\0\0\0\0\0\0\0";

const BTREE_VERSION: u8 = 2;
const SEPARATOR_HEADER_LEN: usize = 2 + PageRef::LEN;
const NODE_HEADER_LEN: usize = 32;
const NODE_TRAILER_LEN: usize = 16;
const NODE_BODY_LEN: usize = BLOCK_SIZE - NODE_HEADER_LEN - NODE_TRAILER_LEN;

/// Underflow threshold in encoded body bytes (~35% of usable page body) triggering sibling borrow
/// or coalescing during [`delete`].
const UNDERFLOW_BYTES: usize = NODE_BODY_LEN / 3;

const KIND_LEAF: u8 = 1;
const KIND_INTERNAL: u8 = 2;

type Entries = Vec<(Vec<u8>, Vec<u8>)>;

// Reserve before moving any linear element. Both vectors belong to nodes in
// this traversal, so either owner can tear down its portion after an error.
fn move_suffix<T>(from: &mut Vec<T>, at: usize, to: &mut Vec<T>) -> Result<(), DbError> using alloc: Alloc<'_> {
    let len = from.len().checked_sub(at).ok_or(DbError::IntegerOverflow)?;
    let start = to.len();
    to.try_reserve_exact(len)?;
    while from.len() > at {
        to.push(from.pop().ok_or(DbError::IntegerOverflow)?);
    }
    to.as_mut_slice().get_mut(start..).ok_or(DbError::IntegerOverflow)?.reverse();
    Ok(())
}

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
    pub root_pba: PageRef,
    pub replaced: bool,
}

/// Outcome of a CoW B+Tree [`delete`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DeleteOutcome {
    pub root_pba: PageRef,
    pub deleted: bool,
}

// A traversal borrows one allocator for all decoded pages, including keys
// transferred to siblings or promoted to a parent during a split.
struct LeafNode<'a> {
    alloc: Alloc<'a>,
    entries: Entries,
}

impl Drop for LeafNode<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.entries, Vec::new()).drop_with_alloc_elems(self.alloc);
    }
}

struct InternalNode<'a> {
    alloc: Alloc<'a>,
    /// `children.len() == keys.len() + 1` always.
    keys: Vec<Vec<u8>>,
    children: Vec<PageRef>,
}

impl Drop for InternalNode<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.keys, Vec::new()).drop_with_alloc_elems(self.alloc);
        replace_linear(&mut self.children, Vec::new()).drop_with(self.alloc);
    }
}

const MAX_HEIGHT: usize = 32;

// Depth-first traversal only reads the prefix through the current parent.
// Visiting a sibling overwrites the previous branch's suffix.
struct Walk {
    ancestors: Cell<[u64; MAX_HEIGHT]>,
    leaf_depth: Cell<Option<u8>>,
}

impl Walk {
    fn new() -> Self {
        Self { ancestors: Cell::new([0; MAX_HEIGHT]), leaf_depth: Cell::new(None) }
    }
}

// Carry ancestor fences down the path so even an internally sorted, checksummed
// page cannot silently contribute keys from a different subtree.
#[derive(Clone, Copy)]
struct Path<'a> {
    lower: Option<&'a [u8]>,
    upper: Option<&'a [u8]>,
    // All branches visited by this walk must terminate at the same level.
    walk: &'a Walk,
    depth: u8,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Path<'static>>() == 48);

impl<'a> Path<'a> {
    fn root(walk: &'a Walk) -> Self {
        Self { lower: None, upper: None, depth: 0, walk }
    }

    fn child<'b>(self, keys: &'b [Vec<u8>], index: usize) -> Path<'b>
    where
        'a: 'b,
    {
        let lower = index.checked_sub(1).and_then(|i| keys.get(i)).map(|k| k.as_slice());
        let upper = keys.get(index).map(|k| k.as_slice());
        Path {
            lower: lower.or(self.lower),
            upper: upper.or(self.upper),
            depth: self.depth,
            walk: self.walk,
        }
    }

    fn contains(self, key: &[u8]) -> bool {
        self.lower.map_or(true, |lo| key >= lo) && self.upper.map_or(true, |hi| key < hi)
    }
}

// Only read_node seals decoded contents. Destructuring consumes the proof
// before a mutation can turn the page into an unverified CoW draft.
struct VerifiedLeafPage<'a>(LeafNode<'a>);
struct VerifiedInteriorPage<'a>(InternalNode<'a>);

enum VerifiedPage<'a> {
    Leaf(VerifiedLeafPage<'a>),
    Internal(VerifiedInteriorPage<'a>),
}

#[blaze::linear]
enum InsertStep {
    Updated { new_pba: PageRef, replaced: bool },
    Split {
        left_pba: PageRef,
        // A singleton middle leaf is always separated by the inserted key.
        middle: Option<PageRef>,
        sep_key: Vec<u8>,
        right_pba: PageRef,
        replaced: bool,
    },
}

enum DeleteStep {
    NotFound,
    Empty,
    Deleted { new_pba: PageRef, underfull: bool },
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<DeleteStep>() == 32);

impl<'a> LeafNode<'a> {
    fn insert(&mut self, pos: usize, key: &[u8], value: &[u8]) -> Result<(), DbError> {
        with (alloc = self.alloc) {
            self.entries.try_reserve(1)?;
            let key = LinearGuard::new(Vec::try_from_slice(key)?, |k: Vec<u8>| k.drop_with(self.alloc));
            let value = Vec::try_from_slice(value)?;
            self.entries.insert_shift(pos, (LinearGuard::dismiss(key), value));
        }
        Ok(())
    }

    fn split(&mut self, at: usize) -> Result<Self, DbError> {
        let mut right = Self { alloc: self.alloc, entries: Vec::new() };
        with (alloc = self.alloc) { move_suffix(&mut self.entries, at, &mut right.entries)?; }
        Ok(right)
    }

    fn encoded_body_len(&self) -> usize {
        let mut total = 0usize;
        for (k, v) in self.entries.as_slice() {
            total = total.saturating_add(4 + k.len() + v.len());
        }
        total
    }
}

impl<'a> InternalNode<'a> {
    fn new(count: usize) -> Result<Self, DbError> using alloc: Alloc<'a> {
        let mut node = Self { alloc, keys: Vec::new(), children: Vec::new() };
        node.keys.try_reserve_exact(count)?;
        node.children.try_reserve_exact(count + 1)?;
        Ok(node)
    }

    fn insert_split(
        &mut self,
        index: usize,
        key: &[u8],
        middle: Option<PageRef>,
        #[blaze::consumes] sep_key: Vec<u8>,
        right: PageRef,
    ) -> Result<(), DbError> using alloc: Alloc<'a> {
        let sep_key = LinearGuard::new(sep_key, |k: Vec<u8>| k.drop_with(alloc));
        let added = if middle.is_some() { 2 } else { 1 };
        self.keys.try_reserve(added)?;
        self.children.try_reserve(added)?;
        self.keys.insert_shift(index, LinearGuard::dismiss(sep_key));
        self.children.insert_shift(index + 1, right);
        if let Some(mid) = middle {
            self.keys.insert_shift(index, Vec::try_from_slice(key)?);
            self.children.insert_shift(index + 1, mid);
        }
        Ok(())
    }

    // Promote the separator straddling the byte midpoint. A child can add at most
    // two separators, so even the overflow body is smaller than two full pages.
    fn split_index(&self) -> usize {
        let half = (self.encoded_body_len() - PageRef::LEN) / 2;
        let mut bytes = 0;
        for (index, key) in self.keys.as_slice().iter().enumerate() {
            bytes += SEPARATOR_HEADER_LEN + key.len();
            if bytes >= half {
                return index;
            }
        }
        self.keys.len()
    }

    fn encoded_body_len(&self) -> usize {
        let mut total = PageRef::LEN;
        for k in self.keys.as_slice() {
            total = total.saturating_add(SEPARATOR_HEADER_LEN + k.len());
        }
        total
    }
}

/// Point lookup for exact `key` in the B+Tree rooted at `root_pba` (`PageRef::EMPTY` = empty tree).
pub fn get<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    root_pba: PageRef,
    key: &[u8],
) -> Result<Option<Vec<u8>>, DbError> using alloc: Alloc<'_> {
    if root_pba == PageRef::EMPTY {
        pager.require_readable()?;
        return Ok(None);
    }
    get_recursive(pager, root_pba, key, Path::root(&Walk::new()))
}

fn get_recursive<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    node_pba: PageRef,
    key: &[u8],
    mut path: Path<'_>,
) -> Result<Option<Vec<u8>>, DbError> using alloc: Alloc<'_> {
    match read_node(pager, node_pba, &mut path)? {
        VerifiedPage::Leaf(VerifiedLeafPage(mut leaf)) => {
            let Ok(pos) = leaf.entries.as_slice().binary_search_by(|(k, _)| k.as_slice().cmp(key))
            else {
                return Ok(None);
            };
            let (_, val) = leaf.entries.get_mut(pos).ok_or(DbError::CorruptPage {
                page: node_pba.pba,
                reason: "missing leaf entry",
            })?;
            Ok(Some(replace_linear(val, Vec::new())))
        }
        VerifiedPage::Internal(VerifiedInteriorPage(internal)) => {
            let keys = internal.keys.as_slice();
            let index = find_child_index(keys, key);
            let child = *internal.children.get(index).ok_or(DbError::CorruptPage {
                page: node_pba.pba,
                reason: "missing internal child pointer",
            })?;
            get_recursive(pager, child, key, path.child(keys, index))
        }
    }
}

/// Inserts or updates `(key, value)` in the CoW B+Tree rooted at `root_pba`.
///
/// Allocates fresh pages along the root-to-leaf path, retires superseded pages, and splits
/// overflowing leaf/internal nodes cleanly. A failure during path copying
/// requires rollback because a child may already have been retired.
pub fn insert<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    root_pba: PageRef,
    key: &[u8],
    value: &[u8],
) -> Result<InsertOutcome, DbError> {
    if key.len() > MAX_KEY_BYTES {
        return Err(DbError::KeyTooLarge { len: key.len(), max: MAX_KEY_BYTES });
    }
    if value.len() > MAX_ROW_BYTES {
        return Err(DbError::ValueTooLarge { len: value.len(), max: MAX_ROW_BYTES });
    }
    let entry_len = 4 + key.len() + value.len();
    if entry_len > NODE_BODY_LEN {
        return Err(DbError::RowTooLarge { len: entry_len, max: NODE_BODY_LEN });
    }
    pager.require_active()?;
    let erased = Erased::new(pager.allocator());
    let result = with (alloc = erased.handle()) { insert_active(pager, root_pba, key, value) };
    if let Err(err) = result {
        pager.mark_rollback_only(err);
    }
    result
}

fn insert_active<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    root_pba: PageRef,
    key: &[u8],
    value: &[u8],
) -> Result<InsertOutcome, DbError> using alloc: Alloc<'_> {
    if root_pba == PageRef::EMPTY {
        let mut leaf = LeafNode { alloc, entries: Vec::new() };
        leaf.insert(0, key, value)?;
        let new_pba = write_leaf_node(pager, &leaf)?;
        return Ok(InsertOutcome { root_pba: new_pba, replaced: false });
    }

    let walk = Walk::new();
    match insert_recursive(pager, root_pba, key, value, Path::root(&walk))? {
        InsertStep::Updated { new_pba, replaced } => {
            Ok(InsertOutcome { root_pba: new_pba, replaced })
        }
        InsertStep::Split { left_pba, middle, sep_key, right_pba, replaced } => {
            let sep_key = LinearGuard::new(sep_key, |k: Vec<u8>| k.drop_with(alloc));
            if walk.leaf_depth.get().map(usize::from) == Some(MAX_HEIGHT) {
                return Err(DbError::CorruptPage { page: root_pba.pba, reason: "excessive B+Tree depth" });
            }
            let mut root = InternalNode::new(if middle.is_some() { 2 } else { 1 })?;
            root.children.push(left_pba);
            root.insert_split(0, key, middle, LinearGuard::dismiss(sep_key), right_pba)?;
            let new_root = write_internal_node(pager, &root)?;
            Ok(InsertOutcome { root_pba: new_root, replaced })
        }
    }
}

fn insert_recursive<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    node_pba: PageRef,
    key: &[u8],
    value: &[u8],
    mut path: Path<'_>,
) -> Result<InsertStep, DbError> using alloc: Alloc<'_> {
    match read_node(pager, node_pba, &mut path)? {
        VerifiedPage::Leaf(VerifiedLeafPage(mut leaf)) => {
            let (pos, replaced) = match leaf
                .entries
                .as_slice()
                .binary_search_by(|(k, _)| k.as_slice().cmp(key))
            {
                Ok(pos) => {
                    if let Some((_, existing_val)) = leaf.entries.get_mut(pos) {
                        replace_linear(existing_val, Vec::try_from_slice(value)?).drop_with(alloc);
                    }
                    (pos, true)
                }
                Err(pos) => {
                    leaf.insert(pos, key, value)?;
                    (pos, false)
                }
            };

            if leaf.encoded_body_len() <= NODE_BODY_LEN {
                let new_pba = write_leaf_node(pager, &leaf)?;
                pager.retire_page(node_pba.pba)?;
                return Ok(InsertStep::Updated { new_pba, replaced });
            }

            // Balanced split verifying that BOTH halves fit within NODE_BODY_LEN.
            let (mut right_leaf, middle) = match choose_leaf_split_index(leaf.entries.as_slice()) {
                Some(split_idx) => (leaf.split(split_idx)?, None),
                None => {
                    // A large interior entry may fit on neither side. The original page
                    // fit, so its prefix and suffix each fit around a singleton leaf.
                    let right = leaf.split(pos + 1)?;
                    let mid = leaf.split(pos)?;
                    let mid_pba = write_leaf_node(pager, &mid)?;
                    (right, Some(mid_pba))
                }
            };
            let left_pba = write_leaf_node(pager, &leaf)?;
            let right_pba = write_leaf_node(pager, &right_leaf)?;
            // The page is serialized. Transfer its separator directly to the parent.
            let Some((first_right_key, _)) = right_leaf.entries.first_mut() else {
                return Err(DbError::RowTooLarge { len: value.len(), max: MAX_ROW_BYTES });
            };
            pager.retire_page(node_pba.pba)?;
            let sep_key = replace_linear(first_right_key, Vec::new());
            Ok(InsertStep::Split { left_pba, middle, sep_key, right_pba, replaced })
        }
        VerifiedPage::Internal(VerifiedInteriorPage(mut internal)) => {
            let child_idx = find_child_index(internal.keys.as_slice(), key);
            let Some(&child_pba) = internal.children.get(child_idx) else {
                return Err(DbError::CorruptPage {
                    page: node_pba.pba,
                    reason: "missing internal child pointer",
                });
            };
            let child_path = path.child(internal.keys.as_slice(), child_idx);
            let child_step = insert_recursive(pager, child_pba, key, value, child_path)?;

            match child_step {
                InsertStep::Updated { new_pba, replaced } => {
                    if let Some(slot) = internal.children.get_mut(child_idx) {
                        *slot = new_pba;
                    }
                    let my_new_pba = write_internal_node(pager, &internal)?;
                    pager.retire_page(node_pba.pba)?;
                    Ok(InsertStep::Updated { new_pba: my_new_pba, replaced })
                }
                InsertStep::Split { left_pba, middle, sep_key, right_pba, replaced } => {
                    if let Some(slot) = internal.children.get_mut(child_idx) {
                        *slot = left_pba;
                    }
                    internal.insert_split(child_idx, key, middle, sep_key, right_pba)?;

                    if internal.encoded_body_len() <= NODE_BODY_LEN {
                        let my_new_pba = write_internal_node(pager, &internal)?;
                        pager.retire_page(node_pba.pba)?;
                        return Ok(InsertStep::Updated { new_pba: my_new_pba, replaced });
                    }

                    // Split internal node: promote middle separator key up to parent.
                    let mid = internal.split_index();
                    let right_len = internal.keys.len().checked_sub(mid + 1).ok_or(DbError::IntegerOverflow)?;
                    let mut right_internal = InternalNode::new(right_len)?;
                    move_suffix(&mut internal.keys, mid + 1, &mut right_internal.keys)?;
                    move_suffix(&mut internal.children, mid + 1, &mut right_internal.children)?;
                    let promoted_key = internal.keys.pop().ok_or(DbError::CorruptPage {
                        page: node_pba.pba,
                        reason: "missing promoted separator",
                    })?;
                    let promoted_key = LinearGuard::new(promoted_key, |k: Vec<u8>| k.drop_with(alloc));
                    let my_left_pba = write_internal_node(pager, &internal)?;
                    let my_right_pba = write_internal_node(pager, &right_internal)?;
                    pager.retire_page(node_pba.pba)?;
                    Ok(InsertStep::Split {
                        left_pba: my_left_pba,
                        middle: None,
                        sep_key: LinearGuard::dismiss(promoted_key),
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
    root_pba: PageRef,
    key: &[u8],
) -> Result<DeleteOutcome, DbError> {
    pager.require_active()?;
    if root_pba == PageRef::EMPTY {
        return Ok(DeleteOutcome { root_pba: PageRef::EMPTY, deleted: false });
    }
    let erased = Erased::new(pager.allocator());
    let result = with (alloc = erased.handle()) { delete_active(pager, root_pba, key) };
    if let Err(err) = result {
        pager.mark_rollback_only(err);
    }
    result
}

fn delete_active<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    root_pba: PageRef,
    key: &[u8],
) -> Result<DeleteOutcome, DbError> using alloc: Alloc<'_> {
    match delete_recursive(pager, root_pba, key, Path::root(&Walk::new()))? {
        DeleteStep::NotFound => Ok(DeleteOutcome { root_pba, deleted: false }),
        DeleteStep::Empty => Ok(DeleteOutcome { root_pba: PageRef::EMPTY, deleted: true }),
        DeleteStep::Deleted { new_pba, .. } => {
            let mut root = new_pba;
            let walk = Walk::new();
            let mut path = Path::root(&walk);
            while let VerifiedPage::Internal(VerifiedInteriorPage(internal)) = read_node(pager, root, &mut path)? {
                if !internal.keys.is_empty() {
                    break;
                }
                let only_child = *internal.children.first().ok_or(DbError::CorruptPage {
                    page: root.pba,
                    reason: "internal root missing child",
                })?;
                pager.retire_page(root.pba)?;
                root = only_child;
            }
            Ok(DeleteOutcome { root_pba: root, deleted: true })
        }
    }
}

fn delete_recursive<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    node_pba: PageRef,
    key: &[u8],
    mut path: Path<'_>,
) -> Result<DeleteStep, DbError> using alloc: Alloc<'_> {
    match read_node(pager, node_pba, &mut path)? {
        VerifiedPage::Leaf(VerifiedLeafPage(mut leaf)) => {
            let Ok(pos) = leaf
                .entries
                .as_slice()
                .binary_search_by(|(k, _)| k.as_slice().cmp(key))
            else {
                return Ok(DeleteStep::NotFound);
            };
            leaf.entries.remove_shift(pos).drop_with(alloc);
            if leaf.entries.is_empty() {
                pager.retire_page(node_pba.pba)?;
                return Ok(DeleteStep::Empty);
            }
            let underfull = leaf.encoded_body_len() < UNDERFLOW_BYTES;
            let new_pba = write_leaf_node(pager, &leaf)?;
            pager.retire_page(node_pba.pba)?;
            Ok(DeleteStep::Deleted { new_pba, underfull })
        }
        VerifiedPage::Internal(VerifiedInteriorPage(mut internal)) => {
            let child_idx = find_child_index(internal.keys.as_slice(), key);
            let Some(&child_pba) = internal.children.get(child_idx) else {
                return Err(DbError::CorruptPage {
                    page: node_pba.pba,
                    reason: "missing internal child pointer",
                });
            };
            let child_path = path.child(internal.keys.as_slice(), child_idx);
            match delete_recursive(pager, child_pba, key, child_path)? {
                DeleteStep::NotFound => return Ok(DeleteStep::NotFound),
                DeleteStep::Empty => {
                    // Removing a separator widens the adjacent subtree's range.
                    // Follow its exposed edge under the original fences first,
                    // or a hidden duplicate could reappear after root collapse.
                    if internal.children.len() > 1 {
                        let sibling_idx = if child_idx == 0 { 1 } else { child_idx - 1 };
                        let sibling = *internal.children.get(sibling_idx).ok_or(DbError::CorruptPage {
                            page: node_pba.pba,
                            reason: "missing internal sibling",
                        })?;
                        let edge = path.child(internal.keys.as_slice(), sibling_idx);
                        if let Some(value) = get_recursive(pager, sibling, key, edge)? {
                            value.drop_with(alloc);
                            return Err(DbError::CorruptPage {
                                page: sibling.pba,
                                reason: "duplicate key across B+Tree siblings",
                            });
                        }
                    }
                    internal.children.remove_shift(child_idx);
                    if internal.children.is_empty() {
                        pager.retire_page(node_pba.pba)?;
                        return Ok(DeleteStep::Empty);
                    }
                    internal.keys.remove_shift(child_idx.saturating_sub(1)).drop_with(alloc);
                }
                DeleteStep::Deleted { new_pba, underfull } => {
                    if let Some(slot) = internal.children.get_mut(child_idx) {
                        *slot = new_pba;
                    }
                    if underfull && internal.children.len() > 1 {
                        rebalance_child(pager, &mut internal, child_idx, path)?;
                    }
                }
            }
            let underfull = internal.encoded_body_len() < UNDERFLOW_BYTES;
            let new_pba = write_internal_node(pager, &internal)?;
            pager.retire_page(node_pba.pba)?;
            Ok(DeleteStep::Deleted { new_pba, underfull })
        }
    }
}

/// Attempts to merge (`coalesce`) or borrow entries between `internal.children[child_idx]` and an
/// adjacent sibling so B+Tree pages stay balanced under delete-heavy workloads.
fn rebalance_child<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    internal: &mut InternalNode<'_>,
    child_idx: usize,
    path: Path<'_>,
) -> Result<(), DbError> using alloc: Alloc<'_> {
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

    let mut left_path = path.child(internal.keys.as_slice(), left_idx);
    let mut right_path = path.child(internal.keys.as_slice(), right_idx);
    let left_node = read_node(pager, left_pba, &mut left_path)?;
    let right_node = read_node(pager, right_pba, &mut right_path)?;

    match (left_node, right_node) {
        (VerifiedPage::Leaf(VerifiedLeafPage(mut left)), VerifiedPage::Leaf(VerifiedLeafPage(mut right))) => {
            let left_bytes = left.encoded_body_len();
            let right_bytes = right.encoded_body_len();
            let combined = left_bytes.saturating_add(right_bytes);
            if combined <= NODE_BODY_LEN {
                // Coalesce right leaf into left leaf and remove separator key.
                move_suffix(&mut right.entries, 0, &mut left.entries)?;
                let merged_pba = write_leaf_node(pager, &left)?;
                pager.retire_page(left_pba.pba)?;
                pager.retire_page(right_pba.pba)?;
                if let Some(slot) = internal.children.get_mut(left_idx) {
                    *slot = merged_pba;
                }
                internal.children.remove_shift(right_idx);
                internal.keys.remove_shift(left_idx).drop_with(alloc);
                return Ok(());
            }

            // Borrow only when both the receiving leaf and the replacement
            // separator fit. A longer separator could otherwise overflow the parent.
            let parent_bytes = internal.encoded_body_len();
            let sep = internal.keys.get_mut(left_idx).ok_or(DbError::CorruptPage {
                page: left_pba.pba,
                reason: "missing sibling separator",
            })?;
            let available = NODE_BODY_LEN - parent_bytes + sep.len();
            if left_bytes < UNDERFLOW_BYTES {
                let [(rk, rv), (new_sep, _), ..] = right.entries.as_slice() else {
                    return Ok(());
                };
                if left_bytes + 4 + rk.len() + rv.len() > NODE_BODY_LEN || new_sep.len() > available {
                    return Ok(());
                }
                left.entries.try_reserve(1)?;
                replace_linear(sep, Vec::try_from_slice(new_sep.as_slice())?).drop_with(alloc);
                let borrowed = right.entries.remove_shift(0);
                left.entries.push(borrowed);
            } else if right_bytes < UNDERFLOW_BYTES && left.entries.len() > 1 {
                let Some((lk, lv)) = left.entries.last() else {
                    return Ok(());
                };
                if right_bytes + 4 + lk.len() + lv.len() > NODE_BODY_LEN || lk.len() > available {
                    return Ok(());
                }
                right.entries.try_reserve(1)?;
                replace_linear(sep, Vec::try_from_slice(lk.as_slice())?).drop_with(alloc);
                let borrowed = left.entries.pop().ok_or(DbError::CorruptPage {
                    page: left_pba.pba,
                    reason: "missing left sibling entry",
                })?;
                right.entries.insert_shift(0, borrowed);
            } else {
                return Ok(());
            }
            let new_left = write_leaf_node(pager, &left)?;
            let new_right = write_leaf_node(pager, &right)?;
            pager.retire_page(left_pba.pba)?;
            pager.retire_page(right_pba.pba)?;
            if let Some(slot) = internal.children.get_mut(left_idx) {
                *slot = new_left;
            }
            if let Some(slot) = internal.children.get_mut(right_idx) {
                *slot = new_right;
            }
        }
        (VerifiedPage::Internal(VerifiedInteriorPage(mut left)), VerifiedPage::Internal(VerifiedInteriorPage(mut right))) => {
            let Some(sep) = internal.keys.get(left_idx) else {
                return Ok(());
            };
            let sep_cost = SEPARATOR_HEADER_LEN + sep.len();
            let combined = left
                .encoded_body_len()
                .saturating_add(right.encoded_body_len().saturating_sub(PageRef::LEN))
                .saturating_add(sep_cost);
            if combined <= NODE_BODY_LEN {
                left.keys.try_reserve(right.keys.len() + 1)?;
                left.keys.push(internal.keys.remove_shift(left_idx));
                move_suffix(&mut right.keys, 0, &mut left.keys)?;
                move_suffix(&mut right.children, 0, &mut left.children)?;
                pager.retire_page(left_pba.pba)?;
                pager.retire_page(right_pba.pba)?;
                let merged_pba = write_internal_node(pager, &left)?;
                if let Some(slot) = internal.children.get_mut(left_idx) {
                    *slot = merged_pba;
                }
                internal.children.remove_shift(right_idx);
            }
        }
        (VerifiedPage::Leaf(VerifiedLeafPage(_)), VerifiedPage::Internal(VerifiedInteriorPage(_)))
        | (VerifiedPage::Internal(VerifiedInteriorPage(_)), VerifiedPage::Leaf(VerifiedLeafPage(_))) => {
            return Err(DbError::CorruptPage {
                page: left_pba.pba,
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
    root_pba: PageRef,
    start: KeyBound<'_>,
    end: KeyBound<'_>,
) -> Result<LinearGuard<Entries, impl FnOnce(Entries) + use<D, A>>, DbError> {
    let mut out = scan_buffer(pager.allocator());
    scan_into(pager, root_pba, start, end, &mut out)?;
    Ok(out)
}

// The executor needs to query the pager while it holds index entries.
// Keep their teardown independent of the lifetime of the scan's mutable borrow.
pub(crate) fn scan_buffer<A: Allocator + Copy>(alloc: A) -> LinearGuard<Entries, impl FnOnce(Entries)> {
    LinearGuard::new(Vec::new(), move |entries: Entries| {
        entries.drop_with_alloc_elems(Erased::new(alloc).handle());
    })
}

pub(crate) fn scan_into<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    root_pba: PageRef,
    start: KeyBound<'_>,
    end: KeyBound<'_>,
    out: &mut Entries,
) -> Result<(), DbError> {
    if root_pba == PageRef::EMPTY {
        return pager.require_readable();
    }
    let erased = Erased::new(pager.allocator());
    with (alloc = erased.handle()) {
        scan_range_recursive(pager, root_pba, start, end, out, Path::root(&Walk::new()))
    }
}

/// Scans every `(key, value)` pair in the B+Tree in ascending key order.
pub fn scan_all<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    root_pba: PageRef,
) -> Result<LinearGuard<Entries, impl FnOnce(Entries) + use<D, A>>, DbError> {
    scan_range(pager, root_pba, KeyBound::Unbounded, KeyBound::Unbounded)
}

/// Counts total entries in the B+Tree rooted at `root_pba`.
pub fn count<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    root_pba: PageRef,
) -> Result<u64, DbError> {
    if root_pba == PageRef::EMPTY {
        pager.require_readable()?;
        return Ok(0);
    }
    let erased = Erased::new(pager.allocator());
    with (alloc = erased.handle()) { count_recursive(pager, root_pba, Path::root(&Walk::new())) }
}

/// Collects every live page PBA reachable from `root_pba` (useful for table drops & integrity DST).
pub fn collect_pages<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    root_pba: PageRef,
) -> Result<Vec<u64>, DbError> using alloc: Alloc<'_> {
    if root_pba == PageRef::EMPTY {
        pager.require_readable()?;
        return Ok(Vec::new());
    }
    let mut out = LinearGuard::new(Vec::new(), |pages: Vec<u64>| pages.drop_with(alloc));
    collect_pages_recursive(pager, root_pba, &mut out, Path::root(&Walk::new()))?;
    Ok(LinearGuard::dismiss(out))
}

fn scan_range_recursive<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    node_pba: PageRef,
    start: KeyBound<'_>,
    end: KeyBound<'_>,
    out: &mut Entries,
    mut path: Path<'_>,
) -> Result<(), DbError> using alloc: Alloc<'_> {
    match read_node(pager, node_pba, &mut path)? {
        VerifiedPage::Leaf(VerifiedLeafPage(mut leaf)) => {
            let start_idx = match start {
                KeyBound::Unbounded => 0,
                KeyBound::Included(k) => leaf.entries.as_slice().partition_point(|(ek, _)| {
                    ek.as_slice().cmp(k) == Ordering::Less
                }),
                KeyBound::Excluded(k) => leaf.entries.as_slice().partition_point(|(ek, _)| {
                    ek.as_slice().cmp(k) != Ordering::Greater
                }),
            };
            for entry in leaf.entries.as_mut_slice().iter_mut().skip(start_idx) {
                if !within_upper_bound(entry.0.as_slice(), end) {
                    break;
                }
                // Move decoded buffers into the guarded scan only after reserving.
                out.try_reserve(1)?;
                out.push(replace_linear(entry, (Vec::new(), Vec::new())));
            }
            Ok(())
        }
        VerifiedPage::Internal(VerifiedInteriorPage(internal)) => {
            let first_child = match start {
                KeyBound::Unbounded => 0,
                KeyBound::Included(k) | KeyBound::Excluded(k) => {
                    find_child_index(internal.keys.as_slice(), k)
                }
            };
            for ci in first_child..internal.children.len() {
                // Child `ci` holds keys >= internal.keys[ci - 1] (when ci > 0).
                if ci > 0 {
                    let min_key = internal.keys.get(ci - 1).ok_or(DbError::CorruptPage {
                        page: node_pba.pba,
                        reason: "missing range separator",
                    })?;
                    if !within_upper_bound(min_key.as_slice(), end) {
                        break;
                    }
                }
                if let Some(&child_pba) = internal.children.get(ci) {
                    let child_path = path.child(internal.keys.as_slice(), ci);
                    scan_range_recursive(pager, child_pba, start, end, out, child_path)?;
                }
            }
            Ok(())
        }
    }
}

fn count_recursive<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    node_pba: PageRef,
    mut path: Path<'_>,
) -> Result<u64, DbError> using alloc: Alloc<'_> {
    match read_node(pager, node_pba, &mut path)? {
        VerifiedPage::Leaf(VerifiedLeafPage(leaf)) => {
            Ok(u64::try_from(leaf.entries.len())?)
        }
        VerifiedPage::Internal(VerifiedInteriorPage(internal)) => {
            let mut total = 0u64;
            for (index, &child) in internal.children.as_slice().iter().enumerate() {
                let child_path = path.child(internal.keys.as_slice(), index);
                total = total.checked_add(count_recursive(pager, child, child_path)?)
                    .ok_or(DbError::IntegerOverflow)?;
            }
            Ok(total)
        }
    }
}

fn collect_pages_recursive<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    node_pba: PageRef,
    out: &mut Vec<u64>,
    mut path: Path<'_>,
) -> Result<(), DbError> using alloc: Alloc<'_> {
    out.try_push(node_pba.pba)?;
    if let VerifiedPage::Internal(VerifiedInteriorPage(internal)) = read_node(pager, node_pba, &mut path)? {
        for (index, &child) in internal.children.as_slice().iter().enumerate() {
            let child_path = path.child(internal.keys.as_slice(), index);
            collect_pages_recursive(pager, child, out, child_path)?;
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
fn find_child_index(keys: &[Vec<u8>], key: &[u8]) -> usize {
    keys.partition_point(|sep| sep.as_slice() <= key)
}

/// Selects the most balanced split index `1..entries.len()` where BOTH left and right encoded
/// leaf body sizes fit within `NODE_BODY_LEN`.
fn choose_leaf_split_index(entries: &[(Vec<u8>, Vec<u8>)]) -> Option<usize> {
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

pub(crate) fn finalize_btree_page(
    block: &mut Block4K,
    kind: u8,
    entry_count: u16,
    pba: u64,
    txg: u64,
) -> PageRef {
    let raw = block.as_bytes_mut();
    copy_into(raw, 0, &BTREE_MAGIC);
    copy_into(raw, 4, &[kind, BTREE_VERSION]);
    copy_into(raw, 6, &entry_count.to_le_bytes());
    copy_into(raw, 8, &pba.to_le_bytes());
    copy_into(raw, 16, &txg.to_le_bytes());

    let tag = compute_btree_tag(
        raw.get(0..24).unwrap_or(&[]),
        raw.get(NODE_HEADER_LEN..NODE_HEADER_LEN + NODE_BODY_LEN).unwrap_or(&[]),
    );
    copy_into(raw, 24, &tag.to_le_bytes());
    copy_into(raw, 4080, &BTREE_TRAILER_MAGIC);
    copy_into(raw, 4088, &tag.to_le_bytes());
    PageRef { pba, txg, tag }
}

fn write_leaf_node<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    leaf: &LeafNode<'_>,
) -> Result<PageRef, DbError> {
    let pba = pager.alloc_page()?;
    let txg = pager.active_txg();
    let count = u16::try_from(leaf.entries.len())?;
    let mut block = Block4K::ZERO;
    let raw = block.as_bytes_mut();
    let mut cursor = NODE_HEADER_LEN;

    for (k, v) in leaf.entries.as_slice() {
        let klen = u16::try_from(k.len())?;
        let vlen = u16::try_from(v.len())?;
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

    let page = finalize_btree_page(&mut block, KIND_LEAF, count, pba, txg);
    pager.write_page(page, block)?;
    Ok(page)
}

fn write_internal_node<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    internal: &InternalNode<'_>,
) -> Result<PageRef, DbError> {
    if internal.children.len() != internal.keys.len() + 1 {
        return Err(DbError::CorruptPage {
            page: 0,
            reason: "internal node children count mismatch",
        });
    }
    let pba = pager.alloc_page()?;
    let txg = pager.active_txg();
    let count = u16::try_from(internal.keys.len())?;
    let mut block = Block4K::ZERO;
    let raw = block.as_bytes_mut();
    let mut cursor = NODE_HEADER_LEN;

    let leftmost = *internal.children.first().ok_or(DbError::CorruptPage {
        page: pba,
        reason: "internal node missing leftmost child",
    })?;
    copy_into(raw, cursor, &leftmost.to_le_bytes());
    cursor += PageRef::LEN;

    for (i, k) in internal.keys.as_slice().iter().enumerate() {
        let klen = u16::try_from(k.len())?;
        let child_pba = *internal.children.get(i + 1).ok_or(DbError::CorruptPage {
            page: pba,
            reason: "internal node missing right child",
        })?;
        if cursor + SEPARATOR_HEADER_LEN + k.len() > NODE_HEADER_LEN + NODE_BODY_LEN {
            return Err(DbError::KeyTooLarge {
                len: cursor + SEPARATOR_HEADER_LEN + k.len() - NODE_HEADER_LEN,
                max: NODE_BODY_LEN,
            });
        }
        copy_into(raw, cursor, &klen.to_le_bytes());
        copy_into(raw, cursor + 2, &child_pba.to_le_bytes());
        cursor += SEPARATOR_HEADER_LEN;
        copy_into(raw, cursor, k.as_slice());
        cursor += k.len();
    }

    let page = finalize_btree_page(&mut block, KIND_INTERNAL, count, pba, txg);
    pager.write_page(page, block)?;
    Ok(page)
}

/// A catalog may only publish roots that pass the same local checks as traversal.
pub(crate) fn read_verified_page<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    expected: PageRef,
) -> Result<(), DbError> {
    let walk = Walk::new();
    let mut path = Path::root(&walk);
    let erased = Erased::new(pager.allocator());
    with (alloc = erased.handle()) { read_node(pager, expected, &mut path).map(|_| ()) }
}

fn read_authenticated_page<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    expected: PageRef,
) -> Result<Block4K, DbError> {
    let expected_pba = expected.pba;
    let block = pager.read_ref(expected)?;
    let raw = block.as_bytes();
    if raw.get(0..4).unwrap_or(&[]) != BTREE_MAGIC || raw.get(5) != Some(&BTREE_VERSION) {
        return Err(DbError::CorruptPage { page: expected_pba, reason: "invalid B+Tree magic or version" });
    }
    if raw.get(4080..4088).unwrap_or(&[]) != BTREE_TRAILER_MAGIC {
        return Err(DbError::CorruptPage { page: expected_pba, reason: "torn B+Tree trailer" });
    }
    let stored_tag = expected.tag;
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

    Ok(block)
}

fn read_node<'a, D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    expected: PageRef,
    path: &mut Path<'_>,
) -> Result<VerifiedPage<'a>, DbError> using alloc: Alloc<'a> {
    let expected_pba = expected.pba;
    // Even a binary tree on this single-bitmap volume needs fewer than
    // 16 levels at full fanout. Bound recursion through malformed cycles.
    let mut ancestors = path.walk.ancestors.get();
    let slot = ancestors.get_mut(usize::from(path.depth)).ok_or(DbError::CorruptPage {
        page: expected_pba, reason: "excessive B+Tree depth",
    })?;
    *slot = expected_pba;
    path.walk.ancestors.set(ancestors);
    let block = read_authenticated_page(pager, expected)?;
    let raw = block.as_bytes();
    path.depth += 1;
    let kind = *raw.get(4).ok_or(DbError::CorruptPage {
        page: expected_pba,
        reason: "missing B+Tree node kind",
    })?;
    let entry_count = usize::from(read_u16_le(raw, 6));
    let mut cursor = NODE_HEADER_LEN;
    let body_end = NODE_HEADER_LEN + NODE_BODY_LEN;

    // The v2 body is packed. Each checked end becomes the next cell start,
    // proving monotonicity and non-overlap without a second offset pass.
    let finish = |end: usize| {
        let padding = raw.get(end..body_end).ok_or(DbError::CorruptPage {
            page: expected_pba,
            reason: "B+Tree cursor outside page body",
        })?;
        if padding.iter().any(|&byte| byte != 0) {
            return Err(DbError::CorruptPage { page: expected_pba, reason: "nonzero B+Tree padding" });
        }
        Ok(())
    };
    match kind {
        KIND_LEAF => {
            if path.walk.leaf_depth.get().is_some_and(|depth| depth != path.depth) {
                return Err(DbError::CorruptPage { page: expected_pba, reason: "unequal B+Tree leaf depths" });
            }
            path.walk.leaf_depth.set(Some(path.depth));
            // Deleting the last entry retires the leaf. Only PageRef::EMPTY
            // denotes an empty tree, never an allocated zero-entry leaf.
            if entry_count == 0 {
                return Err(DbError::CorruptPage { page: expected_pba, reason: "empty B+Tree leaf" });
            }
            if entry_count > NODE_BODY_LEN / 4 {
                return Err(DbError::CorruptPage { page: expected_pba, reason: "excess leaf entries" });
            }
            let mut previous: Option<&[u8]> = None;
            let mut leaf = LeafNode { alloc, entries: Vec::try_with_capacity(entry_count)? };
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
                if v_end > body_end || klen > MAX_KEY_BYTES || vlen > MAX_ROW_BYTES {
                    return Err(DbError::CorruptPage {
                        page: expected_pba,
                        reason: "leaf entry exceeds page body",
                    });
                }
                let k_slice = raw.get(cursor..k_end).ok_or(DbError::CorruptPage {
                    page: expected_pba,
                    reason: "leaf key slice out of bounds",
                })?;
                if !path.contains(k_slice) || previous.is_some_and(|k| k >= k_slice) {
                    return Err(DbError::CorruptPage { page: expected_pba, reason: "invalid leaf key order" });
                }
                previous = Some(k_slice);
                let v_slice = raw.get(k_end..v_end).ok_or(DbError::CorruptPage {
                    page: expected_pba,
                    reason: "leaf value slice out of bounds",
                })?;
                leaf.insert(leaf.entries.len(), k_slice, v_slice)?;
                cursor = v_end;
            }
            finish(cursor)?;
            Ok(VerifiedPage::Leaf(VerifiedLeafPage(leaf)))
        }
        KIND_INTERNAL => {
            if usize::from(path.depth) >= MAX_HEIGHT {
                return Err(DbError::CorruptPage { page: expected_pba, reason: "excessive B+Tree depth" });
            }
            if path.walk.leaf_depth.get().is_some_and(|depth| depth <= path.depth) {
                return Err(DbError::CorruptPage { page: expected_pba, reason: "unequal B+Tree leaf depths" });
            }
            if entry_count > (NODE_BODY_LEN - PageRef::LEN) / SEPARATOR_HEADER_LEN {
                return Err(DbError::CorruptPage {
                    page: expected_pba,
                    reason: "excess internal separators",
                });
            }
            let body = raw.get(cursor..body_end).ok_or(DbError::CorruptPage {
                page: expected_pba,
                reason: "missing internal page body",
            })?;
            let leftmost = PageRef::decode(body)?;
            let mut previous: Option<&[u8]> = None;
            // CoW can retain older children. Check every edge here, including
            // subtrees that a point lookup or path copy will never descend.
            let require_child = |child: PageRef| {
                if child == PageRef::EMPTY || child.txg > expected.txg
                    || ancestors.iter().take(usize::from(path.depth)).any(|&pba| pba == child.pba)
                {
                    return Err(DbError::CorruptPage { page: expected_pba, reason: "invalid internal child" });
                }
                pager.require_live(child)
            };
            require_child(leftmost)?;
            cursor += PageRef::LEN;
            let mut node = InternalNode::new(entry_count)?;
            node.children.push(leftmost);
            for _ in 0..entry_count {
                if cursor + SEPARATOR_HEADER_LEN > body_end {
                    return Err(DbError::CorruptPage {
                        page: expected_pba,
                        reason: "truncated internal entry header",
                    });
                }
                let klen = usize::from(read_u16_le(raw, cursor));
                let child_bytes = raw.get(cursor + 2..body_end).ok_or(DbError::CorruptPage {
                    page: expected_pba,
                    reason: "truncated internal child reference",
                })?;
                let child_pba = PageRef::decode(child_bytes)?;
                cursor += SEPARATOR_HEADER_LEN;
                let Some(k_end) = cursor.checked_add(klen) else {
                    return Err(DbError::CorruptPage {
                        page: expected_pba,
                        reason: "internal key length overflow",
                    });
                };
                if k_end > body_end || klen > MAX_KEY_BYTES {
                    return Err(DbError::CorruptPage {
                        page: expected_pba,
                        reason: "internal key exceeds page body",
                    });
                }
                let k_slice = raw.get(cursor..k_end).ok_or(DbError::CorruptPage {
                    page: expected_pba,
                    reason: "internal key slice out of bounds",
                })?;
                // Even a stale separator left by deletion must leave room for
                // a nonempty left child in the inherited key interval.
                if k_slice <= path.lower.unwrap_or(&[])
                    || path.upper.is_some_and(|hi| k_slice >= hi)
                    || previous.is_some_and(|k| k >= k_slice)
                {
                    return Err(DbError::CorruptPage { page: expected_pba, reason: "invalid separator order" });
                }
                previous = Some(k_slice);
                require_child(child_pba)?;
                if node.children.iter().any(|child| child.pba == child_pba.pba) {
                    return Err(DbError::CorruptPage { page: expected_pba, reason: "duplicate internal child" });
                }
                node.keys.push(Vec::try_from_slice(k_slice)?);
                node.children.push(child_pba);
                cursor = k_end;
            }
            finish(cursor)?;
            Ok(VerifiedPage::Internal(VerifiedInteriorPage(node)))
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

#[cfg(test)]
mod tests {
    use super::{
        InternalNode, KIND_INTERNAL, KIND_LEAF, NODE_BODY_LEN, NODE_HEADER_LEN, SEPARATOR_HEADER_LEN,
        collect_pages, copy_into, count, delete, finalize_btree_page, get, insert, read_verified_page,
        scan_all, write_internal_node,
    };
    use blaze_own::{Erased, cap::Vec, testing::{TestHeap, heap}};
    use bstd::storage::{Block4K, SimBlockVol};
    use crate::{DbError, DriverRef, PageRef, Pager, must_ok};

    #[test]
    fn deleting_a_singleton_cannot_expose_a_hidden_duplicate() {
        let mut sim = SimBlockVol::<12, 8>::new();
        let mut pager = must_ok(Pager::format(DriverRef(&mut sim), TestHeap), "format pager");
        for key in [b"a", b"b"] {
            must_ok(pager.begin_tx(), "begin transaction");
            let left =
                must_ok(insert(&mut pager, PageRef::EMPTY, key, b"left"), "insert key").root_pba;
            let right =
                must_ok(insert(&mut pager, PageRef::EMPTY, key, b"right"), "insert key").root_pba;
            let erased = Erased::new(TestHeap);
            let root = with (alloc = erased.handle()) {
                let mut node = must_ok(InternalNode::new(1), "create internal node");
                node.children.push(left);
                node.children.push(right);
                node.keys.push(must_ok(Vec::try_from_slice(b"b"), "copy separator"));
                must_ok(write_internal_node(&mut pager, &node), "write internal node")
            };
            let hidden = if key == b"a" { right } else { left };
            let expected = DbError::CorruptPage { page: hidden.pba, reason: "invalid leaf key order" };
            assert_eq!(delete(&mut pager, root, key), Err(expected));
            assert_eq!(pager.commit_tx(), Err(expected));
            must_ok(pager.rollback_tx(), "roll back transaction");
        }
    }

    #[test]
    fn walks_reject_an_extra_internal_level_under_one_sibling() {
        let mut sim = SimBlockVol::<12, 8>::new();
        let mut pager = must_ok(Pager::format(DriverRef(&mut sim), TestHeap), "format pager");
        must_ok(pager.begin_tx(), "begin transaction");
        let left = must_ok(insert(&mut pager, PageRef::EMPTY, b"a", b"x"), "insert key").root_pba;
        let right = must_ok(insert(&mut pager, PageRef::EMPTY, b"b", b"y"), "insert key").root_pba;
        let erased = Erased::new(TestHeap);
        let (root, extra) = with (alloc = erased.handle()) {
            let mut child = must_ok(InternalNode::new(0), "create internal node");
            child.children.push(right);
            let extra = must_ok(write_internal_node(&mut pager, &child), "write internal node");
            let mut node = must_ok(InternalNode::new(1), "create internal node");
            node.children.push(left);
            node.children.push(extra);
            node.keys.push(must_ok(Vec::try_from_slice(b"b"), "copy separator"));
            (must_ok(write_internal_node(&mut pager, &node), "write internal node"), extra)
        };
        let expected = DbError::CorruptPage { page: extra.pba, reason: "unequal B+Tree leaf depths" };
        assert_eq!(scan_all(&mut pager, root).err(), Some(expected));
        assert_eq!(count(&mut pager, root), Err(expected));
        with (alloc = erased.handle()) {
            assert!(matches!(collect_pages(&mut pager, root), Err(err) if err == expected));
        }
        assert_eq!(delete(&mut pager, root, b"a"), Err(expected));
        must_ok(pager.rollback_tx(), "roll back transaction");
    }

    #[test]
    fn path_copy_rejects_a_retired_sibling_before_reusing_its_address() {
        let mut sim = SimBlockVol::<12, 8>::new();
        let mut pager = must_ok(Pager::format(DriverRef(&mut sim), TestHeap), "format pager");
        for (sibling, key) in [(1, b"b"), (2, b"a")] {
            must_ok(pager.begin_tx(), "begin transaction");
            let leaf =
                must_ok(insert(&mut pager, PageRef::EMPTY, b"a", &[1; 2500]), "insert key").root_pba;
            let root = must_ok(insert(&mut pager, leaf, b"b", &[2; 2500]), "insert key").root_pba;
            with (alloc = heap().alloc()) {
                let pages = must_ok(collect_pages(&mut pager, root), "collect tree pages");
                let page = pages.as_slice()[sibling];
                must_ok(pager.retire_page(page), "retire page");
                let expected = DbError::CorruptPage { page, reason: "free or unstaged page" };
                assert!(matches!(get(&mut pager, root, key), Err(err) if err == expected));
                assert_eq!(insert(&mut pager, root, key, b"new").err(), Some(expected));
            }
            must_ok(pager.rollback_tx(), "roll back transaction");
        }
    }

    #[test]
    fn rechecksummed_noncanonical_nodes_cannot_hide_entries_or_be_published() {
        let mut sim = SimBlockVol::<12, 8>::new();
        let mut pager = must_ok(Pager::format(DriverRef(&mut sim), TestHeap), "format pager");
        must_ok(pager.begin_tx(), "begin transaction");
        let left = must_ok(insert(&mut pager, PageRef::EMPTY, b"a", b"x"), "insert key").root_pba;
        let right = must_ok(insert(&mut pager, PageRef::EMPTY, b"b", b"y"), "insert key").root_pba;

        for (kind, count, padding, reason) in [
            (KIND_LEAF, 0, 0, "empty B+Tree leaf"),
            (KIND_LEAF, 1, 1, "nonzero B+Tree padding"),
            (KIND_INTERNAL, 1, 1, "nonzero B+Tree padding"),
            (KIND_INTERNAL, 1, 0, "invalid separator order"),
        ] {
            let pba = must_ok(pager.alloc_page(), "allocate page");
            let mut block = Block4K::ZERO;
            let body = &mut block.as_bytes_mut()[NODE_HEADER_LEN..NODE_HEADER_LEN + NODE_BODY_LEN];
            if kind == KIND_INTERNAL {
                copy_into(body, 0, &left.to_le_bytes());
                copy_into(body, PageRef::LEN + 2, &right.to_le_bytes());
                // The other case leaves an empty separator, making "a" unreachable.
                if padding != 0 {
                    copy_into(body, PageRef::LEN, &1u16.to_le_bytes());
                    copy_into(body, PageRef::LEN + SEPARATOR_HEADER_LEN, b"b");
                }
            }
            body[NODE_BODY_LEN - 1] = padding;
            let root = finalize_btree_page(&mut block, kind, count, pba, pager.active_txg());
            must_ok(pager.write_page(root, block), "write page");
            let expected = DbError::CorruptPage { page: pba, reason };
            with (alloc = heap().alloc()) {
                assert!(matches!(get(&mut pager, root, b"a"), Err(err) if err == expected));
            }
            assert_eq!(read_verified_page(&mut pager, root), Err(expected));
        }
    }
}
