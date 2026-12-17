//! Recursive trees in preorder, with one-byte tags and branch-only skip records.

use core::{alloc::Allocator, marker::PhantomData, mem::size_of};

use blaze_int::idx;
use blaze_own::Vec;

/// An allocator-backed bundle with one position per payload column.
pub trait FactoredColumns<A: Allocator, const N: usize> {
    fn new_in(alloc: A) -> Self;
    fn payload_bytes(&self) -> usize;
    fn heap_bytes(&self) -> usize;
    fn shrink_to_fit(&mut self);
}

/// The typed buffer and cursor slot for payloads of type `T`.
pub trait ColumnSlot<T, A: Allocator> {
    const SLOT: usize;
    fn column(&self) -> &Vec<T, A>;
    fn column_mut(&mut self) -> &mut Vec<T, A>;
}

/// A borrowed recursive child for use in reflected enums without an ambient allocator.
pub struct RecursiveChild<'a, E>(pub &'a E);

/// Routes one reflected field to its column or encodes its child subtree.
///
/// The scalar pass precedes the child pass. A recursive field declares its child in
/// the scalar pass and encodes it in the child pass. A variant's shape must be fixed
/// across all its values.
pub trait FactoredField<E, C, A: Allocator, const N: usize>
where
    C: FactoredColumns<A, N>,
{
    fn encode_scalar(&self, tree: &mut FactoredTree<E, C, A, N>, shape: &mut Shape<N>);
    fn encode_child(&self, tree: &mut FactoredTree<E, C, A, N>);
}

/// Per-variant counts for direct scalar payloads and immediate children.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Shape<const N: usize> {
    scalars: [u32; N],
    children: u32,
}

impl<const N: usize> Shape<N> {
    const EMPTY: Self = Self { scalars: [0; N], children: 0 };

    /// Declare one immediate child during the scalar pass.
    pub fn add_child(&mut self) {
        assert!(self.children < u32::MAX, "variant exceeds u32 children");
        self.children += 1;
    }
}

#[derive(Clone, Copy)]
struct Skip<T, const N: usize, S = T> {
    nodes: T,
    branches: T,
    scalars: [S; N],
}

/// A preorder tree with separate typed payload buffers and no per-node allocation.
pub struct FactoredTree<E, C, A: Allocator, const N: usize> {
    tags: Vec<u8, A>,
    skips: Vec<Skip<u16, N>, A>,
    // Sorted by branch index. Only spans exceeding the compact record use this.
    wide_skips: Vec<(usize, Skip<usize, N, u32>), A>,
    columns: C,
    positions: [u32; N],
    branch_scalars: [u32; N],
    shapes: [Shape<N>; 256],
    source: PhantomData<fn() -> E>,
}

/// Number of declared variants, including variants absent from an encoded tree.
pub fn variant_count<E: core::reflect::Enum>() -> usize {
    let mut count = 0;
    inline for _ in variants::<E>() {
        count += 1;
    }
    count
}

/// Name of a declaration-order tag.
pub fn variant_name<E: core::reflect::Enum>(tag: u8) -> Option<&'static str> {
    inline for variant in variants::<E>() {
        if variant.index == usize::from(tag) {
            return Some(variant.name);
        }
    }
    None
}

fn encode<E, C: FactoredColumns<A, N>, A: Allocator, const N: usize>(
    value: &E,
    tree: &mut FactoredTree<E, C, A, N>,
) {
    inline for arm in value {
        // Construction checks the variant count before the first append.
        let Ok(tag) = u8::try_from(arm.index) else { return };
        let payload = arm.payload;
        let node = tree.tags.len();
        let branch = tree.skips.len();
        let positions = tree.positions;
        let mut shape = Shape::EMPTY;
        tree.tags.push(tag);
        inline for field in payload {
            field.encode_scalar(tree, &mut shape);
        }
        // Every u8 tag has a slot in the 256-entry table.
        let Some(entry) = tree.shapes.get_mut(usize::from(tag)) else { return };
        *entry = shape;
        if shape.children != 0 {
            for (total, count) in tree.branch_scalars.iter_mut().zip(shape.scalars) {
                *total = total.saturating_add(count);
            }
            tree.reserve_skip();
            inline for field in payload {
                field.encode_child(tree);
            }
            let mut deltas = tree.positions;
            for (delta, start) in deltas.iter_mut().zip(positions) {
                *delta = delta.saturating_sub(start);
            }
            tree.finish_skip(branch, Skip {
                nodes: tree.tags.len().saturating_sub(node),
                branches: tree.skips.len().saturating_sub(branch),
                scalars: deltas,
            });
        }
    }
}

impl<E: core::reflect::Enum, C: FactoredColumns<A, N>, A: Allocator + Clone, const N: usize> FactoredTree<E, C, A, N> {
    /// Encode a reflected enum. Each payload type must implement `FactoredField`.
    pub fn from_reflected(value: &E, alloc: A) -> Self {
        assert!(variant_count::<E>() <= 256, "factored trees support at most 256 variants");
        let mut tree = Self {
            tags: Vec::new_in(alloc.clone()),
            skips: Vec::new_in(alloc.clone()),
            wide_skips: Vec::new_in(alloc.clone()),
            columns: C::new_in(alloc),
            positions: [0; N],
            branch_scalars: [0; N],
            shapes: [Shape::EMPTY; 256],
            source: PhantomData,
        };
        tree.encode_reflected(value);
        tree.shrink_to_fit();
        tree
    }
}

impl<E, C: FactoredColumns<A, N>, A: Allocator, const N: usize> FactoredTree<E, C, A, N> {
    fn reserve_skip(&mut self) {
        self.skips.push(Skip { nodes: 0, branches: 0, scalars: [0; N] });
    }

    fn finish_skip(&mut self, branch: usize, skip: Skip<usize, N, u32>) {
        let narrow = || {
            let nodes = u16::try_from(skip.nodes)?;
            let branches = u16::try_from(skip.branches)?;
            let mut scalars = [0; N];
            for (dst, count) in scalars.iter_mut().zip(skip.scalars) {
                *dst = u16::try_from(count)?;
            }
            Ok::<_, core::num::TryFromIntError>(Skip { nodes, branches, scalars })
        };
        // reserve_skip allocated this slot before any children were appended.
        match narrow() {
            Ok(record) => {
                if let Some(slot) = self.skips.get_mut(branch) {
                    *slot = record;
                }
            }
            Err(_) => self.wide_skips.push((branch, skip)),
        }
    }

    /// Append a reflected root to the preorder stream.
    pub fn encode_reflected(&mut self, value: &E) {
        let start = self.wide_skips.len();
        encode(value, self);
        if let Some(appended) = self.wide_skips.get_mut(start..) {
            appended.sort_unstable_by_key(|entry| entry.0);
        }
    }

    /// Add a scalar to its typed column while recording the variant's direct payload.
    pub fn push_scalar<T>(&mut self, shape: &mut Shape<N>, value: T)
    where
        C: ColumnSlot<T, A>,
    {
        let slot = C::SLOT;
        assert!(slot < N, "column slot out of bounds");
        let Some(position) = self.positions.get_mut(slot) else { return };
        let Some(count) = shape.scalars.get_mut(slot) else { return };
        assert!(*position < u32::MAX, "column exceeds u32 entries");
        assert!(*count < u32::MAX, "variant exceeds u32 entries");
        self.columns.column_mut().push(value);
        *position += 1;
        *count += 1;
    }

    pub fn tags(&self) -> &[u8] {
        self.tags.as_slice()
    }

    pub fn iter_tags(&self) -> impl Iterator<Item = u8> + '_ {
        self.tags().iter().copied()
    }

    pub fn node_count(&self) -> usize {
        self.tags.len()
    }

    /// Allocated buffer capacity in bytes, excluding allocator bookkeeping.
    pub fn heap_bytes(&self) -> usize {
        self.tags.capacity()
            .saturating_add(self.skips.capacity().saturating_mul(size_of::<Skip<u16, N>>()))
            .saturating_add(self.wide_skips.capacity().saturating_mul(size_of::<(usize, Skip<usize, N, u32>)>()))
            .saturating_add(self.columns.heap_bytes())
    }

    /// Bytes occupied by entries in the heap buffers.
    pub fn payload_bytes(&self) -> usize {
        self.tags.len()
            .saturating_add(self.skips.len().saturating_mul(size_of::<Skip<u16, N>>()))
            .saturating_add(self.wide_skips.len().saturating_mul(size_of::<(usize, Skip<usize, N, u32>)>()))
            .saturating_add(self.columns.payload_bytes())
    }

    /// Trim spare capacity after appending roots.
    pub fn shrink_to_fit(&mut self) {
        self.tags.shrink_to_fit();
        self.skips.shrink_to_fit();
        self.wide_skips.shrink_to_fit();
        self.columns.shrink_to_fit();
    }

    pub fn bytes_per_node(&self) -> f64 {
        use blaze_int::Int;
        crate::rounded_f64(self.heap_bytes().widen_to::<u64>())
            / crate::rounded_f64(self.node_count().widen_to::<u64>())
    }

    #[inline]
    pub fn values<T>(&self) -> &[T]
    where
        C: ColumnSlot<T, A>,
    {
        self.columns.column().as_slice()
    }

    /// Number of leaf payloads in the given typed column.
    pub fn leaf_value_count<T>(&self) -> usize
    where
        C: ColumnSlot<T, A>,
    {
        let Some(&branches) = self.branch_scalars.get(C::SLOT) else { return 0 };
        self.values::<T>().len().saturating_sub(idx(branches))
    }

    /// Map leaf payloads into caller-provided output in column order. A column with
    /// no branch payloads maps directly over its contiguous slice.
    /// Stop when either slice runs out, leaving any extra output unchanged.
    pub fn map_leaves<T: Copy, U>(&self, output: &mut [U], map: impl Fn(T) -> U)
    where
        C: ColumnSlot<T, A>,
    {
        let Some(&branches) = self.branch_scalars.get(C::SLOT) else { return };
        if branches == 0 {
            for (out, &value) in output.iter_mut().zip(self.values::<T>()) {
                *out = map(value);
            }
            return;
        }

        let mut out = output.iter_mut();
        let mut values = self.values::<T>();
        for &tag in self.tags() {
            if out.len() == 0 || values.is_empty() {
                break;
            }
            let Some(shape) = self.shapes.get(usize::from(tag)) else { return };
            let Some(&count) = shape.scalars.get(C::SLOT) else { return };
            let count = idx(count);
            if count > values.len() {
                return;
            }
            let (direct, remaining) = values.split_at(count);
            if shape.children == 0 {
                for (&value, dst) in direct.iter().zip(out.by_ref()) {
                    *dst = map(value);
                }
            }
            values = remaining;
        }
    }

    pub fn cursor(&self) -> FactoredCursor<'_, E, C, A, N> {
        FactoredCursor { tree: self, node: 0, branch: 0, scalars: [0; N] }
    }

    /// Fold the preorder tag stream. Capture typed slices from [Self::values]
    /// and advance each stream according to the variant's direct payloads.
    #[inline(always)]
    pub fn fold_preorder<R>(
        &self,
        init: R,
        fold: impl FnMut(R, u8) -> R,
    ) -> R {
        self.iter_tags().fold(init, fold)
    }
}

/// An allocation-free position in the tag, branch, and scalar streams.
pub struct FactoredCursor<'a, E, C, A: Allocator, const N: usize> {
    tree: &'a FactoredTree<E, C, A, N>,
    node: usize,
    branch: usize,
    scalars: [u32; N],
}

impl<E, C, A: Allocator, const N: usize> Copy for FactoredCursor<'_, E, C, A, N> {}

impl<E, C, A: Allocator, const N: usize> Clone for FactoredCursor<'_, E, C, A, N> {
    fn clone(&self) -> Self { *self }
}

impl<'a, E, C: FactoredColumns<A, N>, A: Allocator, const N: usize> FactoredCursor<'a, E, C, A, N> {
    #[inline]
    pub fn peek_tag(&self) -> Option<u8> { self.tree.tags.get(self.node).copied() }
    pub fn node_index(&self) -> usize { self.node }
    pub fn branch_index(&self) -> usize { self.branch }
    pub fn column_indices(&self) -> [u32; N] { self.scalars }
    pub fn is_at_end(&self) -> bool { self.node == self.tree.tags.len() }

    #[inline]
    pub fn payload<T>(&self) -> &'a [T]
    where
        C: ColumnSlot<T, A>,
    {
        let Some(tag) = self.peek_tag() else { return &[] };
        let Some(&start) = self.scalars.get(C::SLOT) else { return &[] };
        let Some(shape) = self.tree.shapes.get(usize::from(tag)) else { return &[] };
        let Some(&count) = shape.scalars.get(C::SLOT) else { return &[] };
        let Some(end) = start.checked_add(count) else { return &[] };
        self.tree.values::<T>().get(idx(start)..idx(end)).unwrap_or(&[])
    }

    pub fn child_count(&self) -> Option<u32> {
        Some(self.tree.shapes.get(usize::from(self.peek_tag()?))?.children)
    }

    pub fn step_leaf(&mut self) -> bool {
        let Some(tag) = self.peek_tag() else { return false };
        let Some(shape) = self.tree.shapes.get(usize::from(tag)) else { return false };
        if shape.children != 0 { return false }
        self.advance(shape);
        true
    }

    pub fn step_branch(&mut self) -> Option<u32> {
        let tag = self.peek_tag()?;
        let shape = self.tree.shapes.get(usize::from(tag))?;
        let children = shape.children;
        if children == 0 { return None }
        self.advance(shape);
        Some(children)
    }

    #[inline]
    fn advance(&mut self, shape: &Shape<N>) {
        self.node += 1;
        self.branch += usize::from(shape.children != 0);
        for (position, &count) in self.scalars.iter_mut().zip(&shape.scalars) {
            *position = position.saturating_add(count);
        }
    }

    /// Skip one subtree using its branch span and one addition per column.
    /// Wide spans require a lookup in the sparse overflow table.
    pub fn skip_subtree(&mut self) {
        if self.is_at_end() || self.step_leaf() {
            return;
        }
        let Some(narrow) = self.tree.skips.get(self.branch) else { return };
        let skip = if narrow.nodes == 0 {
            let wide = &self.tree.wide_skips;
            let Ok(index) = wide.binary_search_by_key(&self.branch, |entry| entry.0) else { return };
            let Some(&(_, record)) = wide.get(index) else { return };
            record
        } else {
            Skip {
                nodes: usize::from(narrow.nodes),
                branches: usize::from(narrow.branches),
                scalars: narrow.scalars.map(u32::from),
            }
        };
        self.node = self.node.saturating_add(skip.nodes).min(self.tree.tags.len());
        self.branch = self.branch.saturating_add(skip.branches).min(self.tree.skips.len());
        for (position, count) in self.scalars.iter_mut().zip(&skip.scalars) {
            *position = position.saturating_add(*count);
        }
    }
}

impl<E, C: FactoredColumns<A, N>, A: Allocator, const N: usize> FactoredField<E, C, A, N>
    for RecursiveChild<'_, E>
{
    fn encode_scalar(&self, _: &mut FactoredTree<E, C, A, N>, shape: &mut Shape<N>) {
        shape.add_child();
    }

    fn encode_child(&self, tree: &mut FactoredTree<E, C, A, N>) {
        encode(self.0, tree);
    }
}

impl<T: crate::Native, E, C, A: Allocator, const N: usize> FactoredField<E, C, A, N> for T
where
    C: FactoredColumns<A, N> + ColumnSlot<T, A>,
{
    fn encode_scalar(&self, tree: &mut FactoredTree<E, C, A, N>, shape: &mut Shape<N>) {
        tree.push_scalar(shape, *self);
    }

    fn encode_child(&self, _: &mut FactoredTree<E, C, A, N>) {}
}

impl<E, C: FactoredColumns<A, N>, A: Allocator, B: Allocator, const N: usize>
    FactoredField<E, C, A, N> for blaze_own::Box<E, B>
{
    fn encode_scalar(&self, _: &mut FactoredTree<E, C, A, N>, shape: &mut Shape<N>) {
        shape.add_child();
    }

    fn encode_child(&self, tree: &mut FactoredTree<E, C, A, N>) {
        encode(&**self, tree);
    }
}

/// Common expression columns, with one buffer for each of literals and names.
pub struct ExprColumns<A: Allocator> {
    literals: Vec<i64, A>,
    names: Vec<u32, A>,
}

impl<A: Allocator + Clone> FactoredColumns<A, 2> for ExprColumns<A> {
    fn new_in(alloc: A) -> Self {
        Self { literals: Vec::new_in(alloc.clone()), names: Vec::new_in(alloc) }
    }

    fn heap_bytes(&self) -> usize {
        self.literals.capacity().saturating_mul(size_of::<i64>())
            .saturating_add(self.names.capacity().saturating_mul(size_of::<u32>()))
    }

    fn payload_bytes(&self) -> usize {
        self.literals.len().saturating_mul(size_of::<i64>())
            .saturating_add(self.names.len().saturating_mul(size_of::<u32>()))
    }

    fn shrink_to_fit(&mut self) {
        self.literals.shrink_to_fit();
        self.names.shrink_to_fit();
    }
}

impl<A: Allocator> ColumnSlot<i64, A> for ExprColumns<A> {
    const SLOT: usize = 0;
    fn column(&self) -> &Vec<i64, A> { &self.literals }
    fn column_mut(&mut self) -> &mut Vec<i64, A> { &mut self.literals }
}

impl<A: Allocator> ColumnSlot<u32, A> for ExprColumns<A> {
    const SLOT: usize = 1;
    fn column(&self) -> &Vec<u32, A> { &self.names }
    fn column_mut(&mut self) -> &mut Vec<u32, A> { &mut self.names }
}

#[cfg(test)]
mod tests;
