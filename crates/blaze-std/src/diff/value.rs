//! Structured semantic diff & RFC 6902 JSON Patch over [`blaze_data::Value`].
//!
//! - Uses RFC 6901 JSON Pointer paths (`/a/b/0`, escaping `~` as `~0` and `/` as `~1`).
//! - 100% iterative (explicit worklist stack — zero recursion, zero stack overflow risk on deeply
//!   nested JSON/TOML/YAML/CBOR documents).
//! - Deterministic order: map keys are visited in sorted byte order (`Map::sorted`).

use core::alloc::Allocator;
use core::fmt::{self, Write as _};

use blaze_data::Value;
use blaze_own::{Alloc, AllocFailure, DropWith, Erased, LinearGuard, String, Vec, cap};

/// One RFC 6902 JSON Patch operation over [`blaze_data::Value`].
#[derive(Debug, PartialEq, Eq)]
pub enum ValuePatchOp<A: Allocator> {
    Add { path: String<A>, value: Value<A> },
    Remove { path: String<A> },
    Replace { path: String<A>, value: Value<A> },
}

/// Why applying a [`ValuePatchOp`] failed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ValuePatchError {
    /// A JSON Pointer did not start with `/` (and was not empty `""` for root).
    InvalidPointer { op_index: usize },
    /// A parent container along the pointer did not exist or was not indexable.
    MissingParent { op_index: usize },
    /// A list index segment was not a valid index or `-`.
    InvalidIndex { op_index: usize },
    /// Target key or index did not exist for `Remove` or `Replace`.
    TargetNotFound { op_index: usize },
    /// Allocator refused an allocation.
    Alloc(AllocFailure),
}

impl fmt::Display for ValuePatchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            ValuePatchError::InvalidPointer { op_index } => {
                write!(f, "bstd::diff: patch op #{op_index} has an invalid RFC 6901 JSON pointer")
            }
            ValuePatchError::MissingParent { op_index } => {
                write!(f, "bstd::diff: patch op #{op_index} references a missing parent container")
            }
            ValuePatchError::InvalidIndex { op_index } => {
                write!(f, "bstd::diff: patch op #{op_index} has an invalid list index")
            }
            ValuePatchError::TargetNotFound { op_index } => {
                write!(f, "bstd::diff: patch op #{op_index} target does not exist")
            }
            ValuePatchError::Alloc(err) => write!(f, "bstd::diff: allocation failed ({err})"),
        }
    }
}

impl core::error::Error for ValuePatchError {}

/// Escape a single RFC 6901 JSON Pointer segment (`~` -> `~0`, `/` -> `~1`) and append `/segment`.
fn append_pointer_segment<A: Allocator>(
    base: &str,
    segment: &str,
    alloc: A,
) -> Result<String<A>, AllocFailure> {
    let mut out = String::try_with_capacity_in(base.len() + 1 + segment.len(), alloc)?;
    out.try_push_str(base)?;
    out.try_push('/')?;
    for ch in segment.chars() {
        match ch {
            '~' => out.try_push_str("~0")?,
            '/' => out.try_push_str("~1")?,
            other => out.try_push(other)?,
        }
    }
    Ok(out)
}

fn append_pointer_index<A: Allocator>(
    base: &str,
    index: usize,
    alloc: A,
) -> Result<String<A>, AllocFailure> {
    let mut out = String::try_with_capacity_in(base.len() + 21, alloc)?;
    out.try_push_str(base)?;
    let _ = write!(&mut out, "/{index}");
    Ok(out)
}

fn unescape_pointer_segment<A: Allocator>(
    seg: &str,
    alloc: A,
) -> Result<Option<String<A>>, AllocFailure> {
    let mut out = String::try_with_capacity_in(seg.len(), alloc)?;
    let mut chars = seg.chars();
    while let Some(ch) = chars.next() {
        if ch == '~' {
            match chars.next() {
                Some('0') => out.try_push('~')?,
                Some('1') => out.try_push('/')?,
                Some(_) | None => return Ok(None),
            }
        } else {
            out.try_push(ch)?;
        }
    }
    Ok(Some(out))
}

struct DiffTask<'a, A: Allocator> {
    path: String<A>,
    old: &'a Value<A>,
    new: &'a Value<A>,
}

/// Compute a deterministic RFC 6902 patch transforming `old` into `new` (iterative, zero recursion).
pub fn diff_values<A: Allocator + Copy>(
    old: &Value<A>,
    new: &Value<A>,
    alloc: A,
) -> Result<Vec<ValuePatchOp<A>, A>, AllocFailure> {
    let mut ops = Vec::new_in(alloc);
    let scratch = Erased::new(alloc);
    let grant = scratch.handle();
    let mut stack = LinearGuard::new(cap::Vec::<DiffTask<'_, A>>::new(), move |v| v.drop_with(grant));
    let initial = DiffTask { path: String::new_in(alloc), old, new };
    with alloc = grant { stack.try_push(initial) }.map_err(|r| r.why)?;

    while let Some(task) = stack.pop() {
        if task.old == task.new {
            continue;
        }
        match (task.old, task.new) {
            (Value::Map(om), Value::Map(nm)) => {
                // First emit removals in sorted key order.
                for (k, _) in om.sorted() {
                    if !nm.contains_key(k) {
                        let child_path = append_pointer_segment(task.path.as_str(), k, alloc)?;
                        ops.try_push(ValuePatchOp::Remove { path: child_path })
                            .map_err(|r| r.why)?;
                    }
                }
                // Reverse only the newly appended tasks so the LIFO walk visits keys in order.
                let start = stack.len();
                for (k, nv) in nm.sorted() {
                    let child_path = append_pointer_segment(task.path.as_str(), k, alloc)?;
                    match om.get(k) {
                        None => {
                            ops.try_push(ValuePatchOp::Add {
                                path: child_path,
                                value: nv.copy_in(alloc),
                            })
                            .map_err(|r| r.why)?;
                        }
                        Some(ov) if ov != nv => {
                            let child = DiffTask { path: child_path, old: ov, new: nv };
                            with alloc = grant { stack.try_push(child) }.map_err(|r| r.why)?;
                        }
                        Some(_) => {}
                    }
                }
                if let Some(children) = stack.as_mut_slice().get_mut(start..) {
                    children.reverse();
                }
            }
            (Value::List(ol), Value::List(nl)) => {
                let common = ol.len().min(nl.len());
                // Remove excess trailing elements from the end backwards so indices stay valid.
                if ol.len() > nl.len() {
                    let mut idx = ol.len();
                    while idx > nl.len() {
                        idx -= 1;
                        let child_path = append_pointer_index(task.path.as_str(), idx, alloc)?;
                        ops.try_push(ValuePatchOp::Remove { path: child_path })
                            .map_err(|r| r.why)?;
                    }
                }
                // Append new elements beyond `ol.len()`.
                if nl.len() > ol.len() {
                    for (offset, nv) in nl.as_slice().get(ol.len()..).unwrap_or(&[]).iter().enumerate()
                    {
                        let child_path =
                            append_pointer_index(task.path.as_str(), ol.len() + offset, alloc)?;
                        ops.try_push(ValuePatchOp::Add {
                            path: child_path,
                            value: nv.copy_in(alloc),
                        })
                        .map_err(|r| r.why)?;
                    }
                }
                // Diff shared index positions (push in reverse onto LIFO stack for ascending order).
                let mut i = common;
                while i > 0 {
                    i -= 1;
                    if let (Some(ov), Some(nv)) = (ol.get(i), nl.get(i)) {
                        if ov != nv {
                            let child_path = append_pointer_index(task.path.as_str(), i, alloc)?;
                            let child = DiffTask { path: child_path, old: ov, new: nv };
                            with alloc = grant { stack.try_push(child) }.map_err(|r| r.why)?;
                        }
                    }
                }
            }
            (Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::Text(_) | Value::Bytes(_), _)
            | (Value::Map(_), Value::List(_))
            | (Value::List(_), Value::Map(_))
            | (Value::Map(_) | Value::List(_), Value::Null | Value::Bool(_) | Value::Int(_)
            | Value::Float(_) | Value::Text(_) | Value::Bytes(_)) => {
                ops.try_push(ValuePatchOp::Replace {
                    path: task.path,
                    value: task.new.copy_in(alloc),
                })
                .map_err(|r| r.why)?;
            }
        }
    }

    Ok(ops)
}

// Physical list slots never shift during a patch. This implicit splay tree
// indexes them by live rank in amortized logarithmic time. All links are
// indices so neither a skew tree nor deeply nested input consumes call stack.
const NO_SLOT: usize = usize::MAX;

struct PatchSlot {
    parent: usize,
    child: [usize; 2],
    count: usize,
    live: bool,
    nested: usize,
}

struct PatchEdits<A: Allocator> {
    fields: blaze_own::BTreeMap<String<A>, usize, A>,
    slots: Vec<PatchSlot, A>,
    root: usize,
}

impl<A: Allocator + Copy> PatchEdits<A> {
    fn new(alloc: A) -> Self {
        Self { fields: blaze_own::BTreeMap::new_in(alloc), slots: Vec::new_in(alloc), root: NO_SLOT }
    }

    fn count(&self, at: usize) -> usize {
        self.slots.get(at).map_or(0, |node| node.count)
    }

    fn refresh(&mut self, at: usize) {
        let [left, right] = self.slots[at].child;
        self.slots[at].count = self.count(left) + self.count(right) + usize::from(self.slots[at].live);
    }

    fn link(&mut self, parent: usize, side: usize, at: usize) {
        if parent == NO_SLOT {
            self.root = at;
        } else {
            self.slots[parent].child[side] = at;
        }
        if at != NO_SLOT {
            self.slots[at].parent = parent;
        }
    }

    fn side(&self, at: usize) -> usize {
        usize::from(self.slots[self.slots[at].parent].child[1] == at)
    }

    fn rotate(&mut self, at: usize) {
        let parent = self.slots[at].parent;
        let grand = self.slots[parent].parent;
        let side = self.side(at);
        let branch = if grand == NO_SLOT { 0 } else { self.side(parent) };
        let middle = self.slots[at].child[1 - side];
        self.link(grand, branch, at);
        self.link(parent, side, middle);
        self.link(at, 1 - side, parent);
        self.refresh(parent);
        self.refresh(at);
    }

    fn select(&mut self, mut rank: usize) -> Option<usize> {
        let mut at = self.root;
        if rank >= self.count(at) {
            return None;
        }
        loop {
            let [left, right] = self.slots[at].child;
            let before = self.count(left);
            if rank < before {
                at = left;
            } else if rank == before && self.slots[at].live {
                break;
            } else {
                rank -= before + usize::from(self.slots[at].live);
                at = right;
            }
        }
        while self.slots[at].parent != NO_SLOT {
            let parent = self.slots[at].parent;
            if self.slots[parent].parent != NO_SLOT {
                let same_side = self.side(at) == self.side(parent);
                self.rotate(if same_side { parent } else { at });
            }
            self.rotate(at);
        }
        Some(at)
    }

    fn add_slot(&mut self, rank: usize) -> Result<(), ValuePatchError> {
        // Split just before the selected slot. Appending keeps the whole tree on the left.
        let [left, right] = if let Some(right) = self.select(rank) {
            let left = self.slots[right].child[0];
            self.link(right, 0, NO_SLOT);
            self.refresh(right);
            [left, right]
        } else {
            [self.root, NO_SLOT]
        };
        let at = self.slots.len();
        self.slots.try_push(PatchSlot {
            parent: NO_SLOT, child: [left, right], count: 1, live: true, nested: NO_SLOT,
        }).map_err(|r| ValuePatchError::Alloc(r.why))?;
        self.root = at;
        self.link(at, 0, left);
        self.link(at, 1, right);
        self.refresh(at);
        Ok(())
    }

    fn index_list(&mut self, len: usize) -> Result<(), ValuePatchError> {
        if self.slots.is_empty() {
            self.slots.try_reserve(len).map_err(ValuePatchError::Alloc)?;
            for i in 0..len {
                self.add_slot(i)?;
            }
        }
        Ok(())
    }
}

// Each visited container is materialized once, after all pointer lookups.
fn finish_patch<A: Allocator + Copy>(
    root: &mut Value<A>,
    edits: &mut [PatchEdits<A>],
    storage: A,
) -> Result<(), ValuePatchError> using alloc: Alloc<'_> {
    let mut pending = LinearGuard::new(cap::Vec::<(&mut Value<A>, usize)>::new(), move |v| v.drop_with(alloc));
    pending.try_push((root, 0usize)).map_err(|r| ValuePatchError::Alloc(r.why))?;
    while let Some((value, id)) = pending.pop() {
        let edit = &mut edits[id];
        match value {
            Value::Map(map) => {
                for (name, child) in map.values_mut() {
                    if let Some(&nested) = edit.fields.get(name) {
                        pending.try_push((child, nested)).map_err(|r| ValuePatchError::Alloc(r.why))?;
                    }
                }
            }
            Value::List(list) => {
                if edit.slots.is_empty() {
                    continue;
                }
                let len = edit.count(edit.root);
                let mut ordered = Vec::try_with_capacity_in(len, storage).map_err(ValuePatchError::Alloc)?;
                for rank in 0..len {
                    let at = edit.select(rank).expect("live list rank");
                    ordered.push(core::mem::replace(&mut list[at], Value::Null));
                }
                *list = ordered;
                for (rank, child) in list.iter_mut().enumerate() {
                    let at = edit.select(rank).expect("live list rank");
                    let nested = edit.slots[at].nested;
                    if nested != NO_SLOT {
                        pending.try_push((child, nested)).map_err(|r| ValuePatchError::Alloc(r.why))?;
                    }
                }
            }
            Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::Text(_) | Value::Bytes(_) => {}
        }
    }
    Ok(())
}

/// Apply a sequence of RFC 6902 [`ValuePatchOp`]s to a copy of `old`, returning the new [`Value`].
pub fn apply_value_patch<A: Allocator + Copy>(
    old: &Value<A>,
    ops: &[ValuePatchOp<A>],
    alloc: A,
) -> Result<Value<A>, ValuePatchError> {
    let mut root = old.copy_in(alloc);
    let scratch = Erased::new(alloc);
    let grant = scratch.handle();
    let mut edits = LinearGuard::new(cap::Vec::<PatchEdits<A>>::new(), move |v| v.drop_with(grant));
    let entry = PatchEdits::new(alloc);
    with alloc = grant { edits.try_push(entry) }.map_err(|r| ValuePatchError::Alloc(r.why))?;

    for (op_index, op) in ops.iter().enumerate() {
        let path = match op {
            ValuePatchOp::Add { path, .. }
            | ValuePatchOp::Remove { path }
            | ValuePatchOp::Replace { path, .. } => path.as_str(),
        };

        if path.is_empty() {
            match op {
                ValuePatchOp::Add { value, .. } | ValuePatchOp::Replace { value, .. } => {
                    root = value.copy_in(alloc);
                    edits.clear();
                    let entry = PatchEdits::new(alloc);
                    with alloc = grant { edits.push(entry) };
                }
                ValuePatchOp::Remove { .. } => {
                    return Err(ValuePatchError::TargetNotFound { op_index });
                }
            }
            continue;
        }

        let Some(rest) = path.strip_prefix('/') else {
            return Err(ValuePatchError::InvalidPointer { op_index });
        };

        // Split pointer into parent segments and final target segment.
        let mut segments = LinearGuard::new(cap::Vec::<String<A>>::new(), move |v| v.drop_with(grant));
        for raw_seg in rest.split('/') {
            let Some(unesc) =
                unescape_pointer_segment(raw_seg, alloc).map_err(ValuePatchError::Alloc)?
            else {
                return Err(ValuePatchError::InvalidPointer { op_index });
            };
            with alloc = grant { segments.try_push(unesc) }.map_err(|r| ValuePatchError::Alloc(r.why))?;
        }
        let Some(leaf) = segments.pop() else {
            return Err(ValuePatchError::InvalidPointer { op_index });
        };

        // Navigate down to parent container.
        let mut cursor = &mut root;
        let mut id = 0usize;
        for seg in segments.as_slice() {
            let next = edits.len();
            let edit = &mut edits[id];
            let (child, nested) = match cursor {
                Value::Map(map) => {
                    let child = map.get_mut(seg.as_str()).ok_or(ValuePatchError::MissingParent { op_index })?;
                    let nested = match edit.fields.get(seg.as_str()) {
                        Some(&known) => known,
                        None => {
                            let key = String::try_from_str_in(seg.as_str(), alloc).map_err(ValuePatchError::Alloc)?;
                            edit.fields.try_insert(key, next).map_err(|r| ValuePatchError::Alloc(r.why))?;
                            next
                        }
                    };
                    (child, nested)
                }
                Value::List(list) => {
                    let idx = seg.as_str().parse::<usize>().map_err(|_| ValuePatchError::InvalidIndex { op_index })?;
                    edit.index_list(list.len())?;
                    let at = edit.select(idx).ok_or(ValuePatchError::MissingParent { op_index })?;
                    let nested = &mut edit.slots[at].nested;
                    if *nested == NO_SLOT {
                        *nested = next;
                    }
                    (&mut list[at], *nested)
                }
                Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::Text(_) | Value::Bytes(_) => {
                    return Err(ValuePatchError::MissingParent { op_index });
                }
            };
            if nested == next {
                let entry = PatchEdits::new(alloc);
                with alloc = grant { edits.try_push(entry) }.map_err(|r| ValuePatchError::Alloc(r.why))?;
            }
            cursor = child;
            id = nested;
        }

        let edit = &mut edits[id];
        match cursor {
            Value::Map(map) => {
                // Replacing or removing a key detaches any edits to its former children.
                edit.fields.remove(leaf.as_str());
                match op {
                    ValuePatchOp::Add { value, .. } => {
                        let key = String::try_from_str_in(leaf.as_str(), alloc)
                            .map_err(ValuePatchError::Alloc)?;
                        map.insert(key, value.copy_in(alloc));
                    }
                    ValuePatchOp::Replace { value, .. } => {
                        let slot = map
                            .get_mut(leaf.as_str())
                            .ok_or(ValuePatchError::TargetNotFound { op_index })?;
                        *slot = value.copy_in(alloc);
                    }
                    ValuePatchOp::Remove { .. } => {
                        map.remove(leaf.as_str())
                            .ok_or(ValuePatchError::TargetNotFound { op_index })?;
                    }
                }
            }
            Value::List(list) => {
                edit.index_list(list.len())?;
                let len = edit.count(edit.root);
                let idx = if leaf.as_str() == "-" && matches!(op, ValuePatchOp::Add { .. }) {
                    len
                } else {
                    leaf.as_str().parse::<usize>().map_err(|_| ValuePatchError::InvalidIndex { op_index })?
                };
                match op {
                    ValuePatchOp::Add { value, .. } => {
                        if idx > len {
                            return Err(ValuePatchError::InvalidIndex { op_index });
                        }
                        edit.add_slot(idx)?;
                        list.try_push(value.copy_in(alloc)).map_err(|r| ValuePatchError::Alloc(r.why))?;
                    }
                    ValuePatchOp::Replace { value, .. } => {
                        let at = edit.select(idx).ok_or(ValuePatchError::TargetNotFound { op_index })?;
                        edit.slots[at].nested = NO_SLOT;
                        list[at] = value.copy_in(alloc);
                    }
                    ValuePatchOp::Remove { .. } => {
                        let at = edit.select(idx).ok_or(ValuePatchError::TargetNotFound { op_index })?;
                        // select made this slot the root, so it alone needs a new count.
                        edit.slots[at].live = false;
                        edit.refresh(at);
                        list[at] = Value::Null;
                    }
                }
            }
            Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::Text(_) | Value::Bytes(_) => {
                return Err(ValuePatchError::MissingParent { op_index });
            }
        }
    }

    let storage = alloc;
    with alloc = grant { finish_patch(&mut root, edits.as_mut_slice(), storage) }?;
    Ok(root)
}
