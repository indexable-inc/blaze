//! Recursive trees in preorder, with one-byte tags and branch-only skip records.
//! Declare the source with [`crate::factored_enum!`] so every field is checked
//! against the chosen columns, including fields of variants never constructed.
//! Construction and appending still use `from_reflected` and `encode_reflected`.

use core::{marker::PhantomData, mem::size_of};

use blaze_int::idx;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap::{Box, Vec}, replace_linear};

#[doc(hidden)]
pub use blaze_own::Alloc as FieldAlloc;

/// Declaration-order names generated alongside the enum by [`crate::factored_enum!`].
pub trait FactoredNames: core::reflect::Enum {
    /// The active variant's declaration-order index.
    fn tag(&self) -> usize;
    const NAMES: &'static [&'static str];
}

/// A source whose fields can be stored in this particular column bundle.
pub trait FactoredSource<C: FactoredColumns<N>, const N: usize>: FactoredNames {
    fn encode_fields(&self, tree: &mut FactoredTree<Self, C, N>, pass: &mut FieldPass<'_, N>) -> Result<(), TreeError>
    using alloc: Alloc<'_>;
}

/// Scalars must all be recorded before any recursive child begins.
pub enum FieldPass<'a, const N: usize> {
    Scalars(&'a mut Shape<N>),
    Children,
}

impl<const N: usize> FieldPass<'_, N> {
    #[doc(hidden)]
    #[inline]
    pub fn field<E, C: FactoredColumns<N>, T: FactoredField<E, C, N>>(
        &mut self, value: &T, tree: &mut FactoredTree<E, C, N>,
    ) -> Result<(), TreeError> using alloc: Alloc<'_> {
        match self {
            Self::Scalars(shape) => value.encode_scalar(tree, shape),
            Self::Children => value.encode_child(tree),
        }
    }
}

/// Declare an enum and its checked traversal together. Name tuple fields in the
/// declaration only. The constructors and patterns are ordinary tuple variants.
///
/// ```ignore
/// blaze_columns::factored_enum! {
///     pub enum Expr => blaze_columns::ExprColumns, 2 {
///         Lit(value: i64),
///         Name(id: u32),
///         Add { left: Box<Expr>, right: Box<Expr> },
///     }
/// }
/// ```
///
/// To migrate a reflected tree, wrap its enum in this macro and supply the
/// column bundle and slot count after `=>`. Generic callers that construct trees
/// use `E: FactoredSource<C, N>`. Name-only callers use `E: FactoredNames`.
#[macro_export]
macro_rules! factored_enum {
    (
        $(#[$attr:meta])* $vis:vis enum $name:ident $(<$($life:lifetime),+>)?
        => $columns:ty, $slots:literal {
            $($variant:ident $(($($arg:ident: $ty:ty),* $(,)?))? $({$($field:ident: $ft:ty),* $(,)?})?),+ $(,)?
        }
    ) => {
        $(#[$attr])*
        $vis enum $name $(<$($life),+>)? {
            $($variant $(($($ty),*))? $({$($field: $ft),*})?),+
        }

        impl $(<$($life),+>)? $crate::FactoredNames for $name $(<$($life),+>)? {
            const NAMES: &'static [&'static str] = &[$(::core::stringify!($variant)),+];

            fn tag(&self) -> usize {
                enum Tag { $($variant),+ }
                match self {
                    $(Self::$variant $(($($arg),*))? $({$($field),*})? => {
                        $($(let _ = $arg;)*)?
                        $($(let _ = $field;)*)?
                        Tag::$variant as usize
                    }),+
                }
            }
        }

        impl $(<$($life),+>)? $crate::FactoredSource<$columns, $slots> for $name $(<$($life),+>)? {
            fn encode_fields(
                &self,
                tree: &mut $crate::FactoredTree<Self, $columns, $slots>,
                pass: &mut $crate::factored_tree::FieldPass<'_, $slots>,
            ) -> ::core::result::Result<(), $crate::TreeError>
            using alloc: $crate::factored_tree::FieldAlloc<'_>
            {
                match self {
                    $(Self::$variant $(($($arg),*))? $({$($field),*})? => {
                        $($(pass.field($arg, tree)?;)*)?
                        $($(pass.field($field, tree)?;)*)?
                        ::core::result::Result::Ok(())
                    }),+
                }
            }
        }
    };
}

/// A tree that cannot be represented, or storage that could not be allocated.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TreeError {
    Variants,
    Children,
    Slot { slot: usize },
    Scalars { slot: usize },
    MissingBranch { branch: usize },
    Alloc(AllocFailure),
}

impl From<AllocFailure> for TreeError {
    fn from(error: AllocFailure) -> Self { Self::Alloc(error) }
}

// cap::Vec supports exact reservation but has no in-place shrink operation.
fn compact<T: Copy>(values: &mut Vec<T>) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    if values.len() < values.capacity() {
        let tight = values.try_clone_in()?;
        replace_linear(values, tight).drop_with(alloc);
    }
    Ok(())
}

/// An allocator-backed bundle with one position per payload column.
pub trait FactoredColumns<const N: usize>: for<'a> DropWith<Alloc<'a>> {
    fn new() -> Self;
    fn payload_bytes(&self) -> usize;
    fn heap_bytes(&self) -> usize;
    fn shrink_to_fit(&mut self) -> Result<(), AllocFailure> using alloc: Alloc<'_>;
}

/// The typed buffer and cursor slot for payloads of type `T`.
pub trait ColumnSlot<T> {
    const SLOT: usize;
    fn column(&self) -> &Vec<T>;
    fn column_mut(&mut self) -> &mut Vec<T>;
}

/// A borrowed recursive child for use in reflected enums without an ambient allocator.
pub struct RecursiveChild<'a, E>(pub &'a E);

/// Routes one reflected field to its column or encodes its child subtree.
///
/// The scalar pass precedes the child pass. A recursive field declares its child in
/// the scalar pass and encodes it in the child pass. A variant's shape must be fixed
/// across all its values.
pub trait FactoredField<E, C, const N: usize>
where
    C: FactoredColumns<N>,
{
    fn encode_scalar(&self, tree: &mut FactoredTree<E, C, N>, shape: &mut Shape<N>) -> Result<(), TreeError> using alloc: Alloc<'_>;
    fn encode_child(&self, tree: &mut FactoredTree<E, C, N>) -> Result<(), TreeError> using alloc: Alloc<'_>;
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
    pub fn add_child(&mut self) -> Result<(), TreeError> {
        self.children = self.children.checked_add(1).ok_or(TreeError::Children)?;
        Ok(())
    }
}

#[derive(Clone, Copy)]
struct Skip<T, const N: usize, S = T> {
    nodes: T,
    branches: T,
    scalars: [S; N],
}

/// A preorder tree with separate typed payload buffers and no per-node allocation.
/// Use the same allocator for construction, append, compaction and teardown.
#[blaze::linear]
pub struct FactoredTree<E, C, const N: usize> {
    tags: Vec<u8>,
    skips: Vec<Skip<u16, N>>,
    // Sorted by branch index. Only spans exceeding the compact record use this.
    wide_skips: Vec<(usize, Skip<usize, N, u32>)>,
    columns: C,
    positions: [u32; N],
    branch_scalars: [u32; N],
    shapes: [Shape<N>; 256],
    source: PhantomData<fn() -> E>,
}

/// Number of declared variants, including variants absent from an encoded tree.
pub fn variant_count<E: core::reflect::Enum>() -> usize {
    core::mem::variant_count::<E>()
}

/// Name of a declaration-order tag.
pub fn variant_name<E: FactoredNames>(tag: u8) -> Option<&'static str> {
    E::NAMES.get(usize::from(tag)).copied()
}

fn encode<E: FactoredSource<C, N>, C: FactoredColumns<N>, const N: usize>(
    value: &E,
    tree: &mut FactoredTree<E, C, N>,
) -> Result<(), TreeError> using alloc: Alloc<'_> {
    let node = tree.tags.len();
    let branch = tree.skips.len();
    let positions = tree.positions;
    let mut shape = Shape::EMPTY;
    let tag = u8::try_from(value.tag()).map_err(|_| TreeError::Variants)?;
    tree.tags.try_push(tag).map_err(allocation_error)?;
    value.encode_fields(tree, &mut FieldPass::Scalars(&mut shape))?;
    let entry = tree.shapes.get_mut(usize::from(tag)).ok_or(TreeError::Variants)?;
    *entry = shape;
    if shape.children != 0 {
        for (total, count) in tree.branch_scalars.iter_mut().zip(shape.scalars) {
            *total = total.saturating_add(count);
        }
        tree.skips.try_push(Skip { nodes: 0, branches: 0, scalars: [0; N] }).map_err(allocation_error)?;
        value.encode_fields(tree, &mut FieldPass::Children)?;
        let mut deltas = tree.positions;
        for (delta, start) in deltas.iter_mut().zip(positions) {
            *delta = delta.saturating_sub(start);
        }
        tree.finish_skip(branch, Skip {
            nodes: tree.tags.len().saturating_sub(node),
            branches: tree.skips.len().saturating_sub(branch),
            scalars: deltas,
        })?;
    }
    Ok(())
}

fn allocation_error<T: Copy>(err: blaze_own::Refused<T>) -> AllocFailure {
    err.why
}

impl<'a, E, C: FactoredColumns<N>, const N: usize> DropWith<Alloc<'a>> for FactoredTree<E, C, N> {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.tags.drop_with(alloc);
        self.skips.drop_with(alloc);
        self.wide_skips.drop_with(alloc);
        self.columns.drop_with(alloc);
    }
}

impl<E: FactoredSource<C, N>, C: FactoredColumns<N>, const N: usize> FactoredTree<E, C, N> {
    /// Encode a reflected enum. Each payload type must implement `FactoredField`.
    pub fn from_reflected(value: &E) -> Result<Self, TreeError> using alloc: Alloc<'_> {
        if variant_count::<E>() > 256 {
            return Err(TreeError::Variants);
        }
        let tree = Self {
            tags: Vec::new(),
            skips: Vec::new(),
            wide_skips: Vec::new(),
            columns: C::new(),
            positions: [0; N],
            branch_scalars: [0; N],
            shapes: [Shape::EMPTY; 256],
            source: PhantomData,
        };
        let mut tree = LinearGuard::new(tree.encode_reflected(value)?, move |t| t.drop_with(alloc));
        tree.shrink_to_fit()?;
        Ok(LinearGuard::dismiss(tree))
    }
}

impl<E, C: FactoredColumns<N>, const N: usize> FactoredTree<E, C, N> {
    fn finish_skip(&mut self, branch: usize, skip: Skip<usize, N, u32>) -> Result<(), TreeError>
    using alloc: Alloc<'_>
    {
        let narrow = || {
            let nodes = u16::try_from(skip.nodes)?;
            let branches = u16::try_from(skip.branches)?;
            let mut scalars = [0; N];
            for (dst, count) in scalars.iter_mut().zip(skip.scalars) {
                *dst = u16::try_from(count)?;
            }
            Ok::<_, core::num::TryFromIntError>(Skip { nodes, branches, scalars })
        };
        // The encoder reserved this slot before appending the children.
        match narrow() {
            Ok(record) => {
                *self.skips.get_mut(branch).ok_or(TreeError::MissingBranch { branch })? = record;
            }
            Err(_) => self.wide_skips.try_push((branch, skip)).map_err(|err| err.why)?,
        }
        Ok(())
    }

    /// Append a root, consuming the old tree so a partial subtree cannot escape on error.
    #[blaze::consumes]
    pub fn encode_reflected(self, value: &E) -> Result<Self, TreeError>
    using alloc: Alloc<'_>
    where
        E: FactoredSource<C, N>,
    {
        let mut tree = LinearGuard::new(self, move |t| t.drop_with(alloc));
        let start = tree.wide_skips.len();
        encode(value, &mut *tree)?;
        tree.wide_skips.get_mut(start..).ok_or(TreeError::MissingBranch { branch: start })?
            .sort_unstable_by_key(|entry| entry.0);
        Ok(LinearGuard::dismiss(tree))
    }

    /// Add a scalar to its typed column while recording the variant's direct payload.
    pub fn push_scalar<T: Copy>(&mut self, shape: &mut Shape<N>, value: T) -> Result<(), TreeError>
    using alloc: Alloc<'_>
    where
        C: ColumnSlot<T>,
    {
        let slot = C::SLOT;
        let position = self.positions.get_mut(slot).ok_or(TreeError::Slot { slot })?;
        let count = shape.scalars.get_mut(slot).ok_or(TreeError::Slot { slot })?;
        let next = position.checked_add(1).ok_or(TreeError::Scalars { slot })?;
        let direct = count.checked_add(1).ok_or(TreeError::Scalars { slot })?;
        self.columns.column_mut().try_push(value).map_err(|err| err.why)?;
        *position = next;
        *count = direct;
        Ok(())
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
    pub fn shrink_to_fit(&mut self) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        compact(&mut self.tags)?;
        compact(&mut self.skips)?;
        compact(&mut self.wide_skips)?;
        self.columns.shrink_to_fit()
    }

    pub fn bytes_per_node(&self) -> f64 {
        use blaze_int::Int;
        crate::rounded_f64(self.heap_bytes().widen_to::<u64>())
            / crate::rounded_f64(self.node_count().widen_to::<u64>())
    }

    #[inline]
    pub fn values<T>(&self) -> &[T]
    where
        C: ColumnSlot<T>,
    {
        self.columns.column().as_slice()
    }

    /// Number of leaf payloads in the given typed column.
    pub fn leaf_value_count<T>(&self) -> usize
    where
        C: ColumnSlot<T>,
    {
        let Some(&branches) = self.branch_scalars.get(C::SLOT) else { return 0 };
        self.values::<T>().len().saturating_sub(idx(branches))
    }

    /// Map leaf payloads into caller-provided output in column order. A column with
    /// no branch payloads maps directly over its contiguous slice.
    /// Stop when either slice runs out, leaving any extra output unchanged.
    pub fn map_leaves<T: Copy, U>(&self, output: &mut [U], map: impl Fn(T) -> U)
    where
        C: ColumnSlot<T>,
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

    pub fn cursor(&self) -> FactoredCursor<'_, E, C, N> {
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
pub struct FactoredCursor<'a, E, C, const N: usize> {
    tree: &'a FactoredTree<E, C, N>,
    node: usize,
    branch: usize,
    scalars: [u32; N],
}

impl<E, C, const N: usize> Copy for FactoredCursor<'_, E, C, N> {}

impl<E, C, const N: usize> Clone for FactoredCursor<'_, E, C, N> {
    fn clone(&self) -> Self { *self }
}

impl<'a, E, C: FactoredColumns<N>, const N: usize> FactoredCursor<'a, E, C, N> {
    #[inline]
    pub fn peek_tag(&self) -> Option<u8> { self.tree.tags.get(self.node).copied() }
    pub fn node_index(&self) -> usize { self.node }
    pub fn branch_index(&self) -> usize { self.branch }
    pub fn column_indices(&self) -> [u32; N] { self.scalars }
    pub fn is_at_end(&self) -> bool { self.node == self.tree.tags.len() }

    #[inline]
    pub fn payload<T>(&self) -> &'a [T]
    where
        C: ColumnSlot<T>,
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

impl<E: FactoredSource<C, N>, C: FactoredColumns<N>, const N: usize> FactoredField<E, C, N>
    for RecursiveChild<'_, E>
{
    fn encode_scalar(&self, _: &mut FactoredTree<E, C, N>, shape: &mut Shape<N>) -> Result<(), TreeError> using alloc: Alloc<'_> {
        shape.add_child()
    }

    fn encode_child(&self, tree: &mut FactoredTree<E, C, N>) -> Result<(), TreeError> using alloc: Alloc<'_> {
        encode(self.0, tree)
    }
}

impl<T: crate::Native, E, C, const N: usize> FactoredField<E, C, N> for T
where
    C: FactoredColumns<N> + ColumnSlot<T>,
{
    fn encode_scalar(&self, tree: &mut FactoredTree<E, C, N>, shape: &mut Shape<N>) -> Result<(), TreeError> using alloc: Alloc<'_> {
        tree.push_scalar(shape, *self)
    }

    fn encode_child(&self, _: &mut FactoredTree<E, C, N>) -> Result<(), TreeError> using alloc: Alloc<'_> { Ok(()) }
}

impl<E: FactoredSource<C, N>, C: FactoredColumns<N>, const N: usize>
    FactoredField<E, C, N> for Box<E>
{
    fn encode_scalar(&self, _: &mut FactoredTree<E, C, N>, shape: &mut Shape<N>) -> Result<(), TreeError> using alloc: Alloc<'_> {
        shape.add_child()
    }

    fn encode_child(&self, tree: &mut FactoredTree<E, C, N>) -> Result<(), TreeError> using alloc: Alloc<'_> {
        encode(&**self, tree)
    }
}

/// Common expression columns, with one buffer for each of literals and names.
#[blaze::linear]
pub struct ExprColumns {
    literals: Vec<i64>,
    names: Vec<u32>,
}

impl<'a> DropWith<Alloc<'a>> for ExprColumns {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.literals.drop_with(alloc);
        self.names.drop_with(alloc);
    }
}

impl FactoredColumns<2> for ExprColumns {
    fn new() -> Self {
        Self { literals: Vec::new(), names: Vec::new() }
    }

    fn heap_bytes(&self) -> usize {
        self.literals.capacity().saturating_mul(size_of::<i64>())
            .saturating_add(self.names.capacity().saturating_mul(size_of::<u32>()))
    }

    fn payload_bytes(&self) -> usize {
        self.literals.len().saturating_mul(size_of::<i64>())
            .saturating_add(self.names.len().saturating_mul(size_of::<u32>()))
    }

    fn shrink_to_fit(&mut self) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        compact(&mut self.literals)?;
        compact(&mut self.names)
    }
}

impl ColumnSlot<i64> for ExprColumns {
    const SLOT: usize = 0;
    fn column(&self) -> &Vec<i64> { &self.literals }
    fn column_mut(&mut self) -> &mut Vec<i64> { &mut self.literals }
}

impl ColumnSlot<u32> for ExprColumns {
    const SLOT: usize = 1;
    fn column(&self) -> &Vec<u32> { &self.names }
    fn column_mut(&mut self) -> &mut Vec<u32> { &mut self.names }
}

#[cfg(test)]
mod tests;
