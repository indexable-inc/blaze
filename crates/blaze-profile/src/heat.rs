//! Exact weighted prefixes of a compressed binary radix tree. Only the final
//! symbol index escapes the scratch allocator's brand.

use core::alloc::Allocator;

use blaze_own::{
    AThinArcSlice, Alloc, Brand, BrandedAlloc, DropWith, Erased, FixedVec, LinearGuard,
    cap::CompactVec,
};

#[cfg(test)]
mod tests;

pub const PARETO_DEFAULT_COVERAGE_NUM: u64 = 95;
pub const PARETO_DEFAULT_COVERAGE_DEN: u64 = 100;
pub type SymbolKey = [u8; 32];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WeightedSymbol {
    pub symbol: SymbolKey,
    pub weight: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParetoConfig {
    pub coverage_num: u64,
    pub coverage_den: u64,
    pub max_hot_symbols: Option<usize>,
}

impl ParetoConfig {
    pub const DEFAULT: Self = Self {
        coverage_num: PARETO_DEFAULT_COVERAGE_NUM,
        coverage_den: PARETO_DEFAULT_COVERAGE_DEN,
        max_hot_symbols: None,
    };

    pub const fn with_max_symbols(mut self, max: usize) -> Self {
        self.max_hot_symbols = Some(max);
        self
    }

    fn target(self, total: u128) -> Result<u128, HeatError> {
        let num = u128::from(self.coverage_num);
        let den = u128::from(self.coverage_den);
        if num == 0 || num > den {
            return Err(HeatError::InvalidCoverage);
        }
        // Both remainder and numerator fit in 64 bits. At 95/100 this
        // simplifies to total - floor(total / 20).
        let scaled_remainder = (total % den) * num;
        Ok((total / den) * num + scaled_remainder / den + if scaled_remainder % den != 0 { 1 } else { 0 })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParetoStats {
    pub positive_symbol_count: usize,
    pub selected_count: usize,
    pub total_weight: u128,
    pub target_weight: u128,
    pub selected_weight: u128,
    pub cutoff_weight: u64,
    pub budget_capped: bool,
    pub root_digest: [u8; 32],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeatError {
    InvalidCoverage,
    NonCanonicalSymbols,
    TooManySymbols,
    Allocation,
}

impl HeatError {
    pub const fn message(self) -> &'static str {
        match self {
            Self::InvalidCoverage => "PGO coverage must be in (0, 1]",
            Self::NonCanonicalSymbols => "PGO symbols are duplicated or out of order",
            Self::TooManySymbols => "PGO symbol count exceeds Patricia index capacity",
            Self::Allocation => "PGO hot set allocation failed",
        }
    }
}

// The high bit distinguishes leaf indices. At most 2^31 positive symbols
// implies all counts fit in u32 and all weight sums fit in 95 bits.
const LEAF: u32 = 1 << 31;

fn index(node: u32) -> usize {
    usize::try_from(node & !LEAF).expect("index originated from a vector length")
}

struct Branch {
    bit: u16,
    children: [u32; 2],
    subtree_weight: u128,
    subtree_count: u32,
}

impl WeightedSymbol {
    fn rank(&self) -> [u8; 40] {
        let mut key = [0; 40];
        key[..8].copy_from_slice(&(!self.weight).to_be_bytes());
        key[8..].copy_from_slice(&self.symbol);
        key
    }
}

fn direction(key: &[u8; 40], bit: u16) -> usize {
    usize::from((key[usize::from(bit / 8)] >> (7 - bit % 8)) & 1)
}

fn split_bit(a: &[u8; 40], b: &[u8; 40]) -> Result<u16, HeatError> {
    for (i, (&left, &right)) in (0u16..).zip(a.iter().zip(b)) {
        let diff = left ^ right;
        if diff != 0 {
            let prefix = u16::try_from(diff.leading_zeros()).map_err(|_| HeatError::TooManySymbols)?;
            return Ok(i * 8 + prefix);
        }
    }
    Err(HeatError::NonCanonicalSymbols)
}

/// Reusable, allocator-branded scratch tree. Branch bits strictly increase
/// down each path, bounding all traversals by the 320-bit rank width.
#[blaze::linear]
pub struct WeightedPatriciaTree<'id> {
    root: Option<u32>,
    _brand: Brand<'id>,
    branches: CompactVec<Branch>,
    leaves: CompactVec<WeightedSymbol>,
}

impl<'id> WeightedPatriciaTree<'id> {
    const fn new(brand: Brand<'id>) -> Self {
        Self { root: None, _brand: brand, branches: CompactVec::new(), leaves: CompactVec::new() }
    }

    /// Ignore zeros. Positive symbols must be strictly increasing in byte
    /// order. Reject repeats even when weights differ, so one symbol cannot
    /// consume two places. No auxiliary duplicate index is needed.
    pub fn from_canonical_weights<A: Allocator>(
        weights: impl IntoIterator<Item = WeightedSymbol>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Self, HeatError> {
        let erased = Erased::new(alloc.alloc());
        let mut tree = LinearGuard::new(Self::new(alloc.brand()), |tree| tree.free(alloc));
        let mut previous = None;
        for item in weights {
            if item.weight == 0 {
                continue;
            }
            if previous.is_some_and(|symbol| symbol >= item.symbol) {
                return Err(HeatError::NonCanonicalSymbols);
            }
            previous = Some(item.symbol);
            with alloc = erased.handle() { tree.insert_unique(item)?; }
        }
        Ok(LinearGuard::dismiss(tree))
    }

    fn branch(&self, node: u32) -> Option<&Branch> {
        if node & LEAF == 0 { Some(&self.branches[index(node)]) } else { None }
    }

    fn leaf(&self, node: u32) -> WeightedSymbol {
        debug_assert_ne!(node & LEAF, 0);
        self.leaves[index(node)]
    }

    fn totals(&self, node: u32) -> (u128, u32) {
        match self.branch(node) {
            Some(b) => (b.subtree_weight, b.subtree_count),
            None => (u128::from(self.leaf(node).weight), 1),
        }
    }

    // Only called with distinct positive symbols by the canonical stream builder.
    fn insert_unique(&mut self, item: WeightedSymbol) -> Result<(), HeatError> using alloc: Alloc<'_> {
        if item.weight == 0 {
            return Ok(());
        }
        let offset = u32::try_from(self.leaves.len()).map_err(|_| HeatError::TooManySymbols)?;
        if offset >= LEAF {
            return Err(HeatError::TooManySymbols);
        }
        let fresh = LEAF | offset;
        self.leaves.try_reserve(1).map_err(|_| HeatError::Allocation)?;
        let Some(root) = self.root else {
            self.leaves.push(item);
            self.root = Some(fresh);
            return Ok(());
        };
        // Reserve both slabs before changing any counts, links or lengths.
        self.branches.try_reserve(1).map_err(|_| HeatError::Allocation)?;
        let key = item.rank();
        let mut node = root;
        while let Some(b) = self.branch(node) {
            node = b.children[direction(&key, b.bit)];
        }
        let bit = split_bit(&key, &self.leaf(node).rank())?;
        let link = u32::try_from(self.branches.len()).map_err(|_| HeatError::TooManySymbols)?;

        // Splice immediately above the first node beyond the differing bit.
        let mut parent = None;
        node = root;
        while node & LEAF == 0 {
            let b = &mut self.branches[index(node)];
            if b.bit >= bit {
                break;
            }
            b.subtree_count += 1;
            b.subtree_weight += u128::from(item.weight);
            let side = direction(&key, b.bit);
            parent = Some((node, side));
            node = b.children[side];
        }
        let (weight, count) = self.totals(node);
        let mut children = [node; 2];
        children[direction(&key, bit)] = fresh;
        self.leaves.push(item);
        self.branches.push(Branch {
            bit,
            children,
            subtree_weight: weight + u128::from(item.weight),
            subtree_count: count + 1,
        });
        match parent {
            Some((p, side)) => self.branches[index(p)].children[side] = link,
            None => self.root = Some(link),
        }
        Ok(())
    }

    // Distinct tags for empty, leaf and branch. Commit to ordered children
    // and the split bit, never to insertion-dependent slab addresses.
    fn digest(&self, node: u32) -> [u8; 32] {
        if let Some(b) = self.branch(node) {
            let mut bytes = [0; 67];
            bytes[0] = 2;
            bytes[1..3].copy_from_slice(&b.bit.to_be_bytes());
            bytes[3..35].copy_from_slice(&self.digest(b.children[0]));
            bytes[35..].copy_from_slice(&self.digest(b.children[1]));
            blaze_blake3::hash(&bytes)
        } else {
            let mut bytes = [0; 41];
            bytes[0] = 1;
            bytes[1..].copy_from_slice(&self.leaf(node).rank());
            blaze_blake3::hash(&bytes)
        }
    }

    pub fn root_digest(&self) -> [u8; 32] {
        match self.root {
            Some(root) => self.digest(root),
            None => blaze_blake3::hash(&[0]),
        }
    }

    // Locate the last admitted leaf. Equality on either boundary keeps
    // the cutoff inside the left child, including ties in weight.
    fn prefix(&self, mut node: u32, target: u128, cap: usize) -> (usize, u128, u64) {
        if cap == 0 {
            return (0, 0, 0);
        }
        let mut count = 0;
        let mut weight = 0;
        while let Some(b) = self.branch(node) {
            let [left, right] = b.children;
            let (w, left_count) = self.totals(left);
            let n = usize::try_from(left_count).expect("subtree fits leaf slab");
            if weight + w < target && count + n < cap {
                count += n;
                weight += w;
                node = right;
            } else {
                node = left;
            }
        }
        let last = self.leaf(node).weight;
        (count + 1, weight + u128::from(last), last)
    }

    // One pending right sibling per split bit. Write directly into the
    // exact-size output allocation, without an intermediate growable vector.
    fn prefix_symbols(&self, count: usize) -> impl ExactSizeIterator<Item = SymbolKey> + '_ {
        let mut pending = FixedVec::<u32, 320>::new();
        let mut next = self.root;
        (0..count).map(move |_| {
            let mut node = next.expect("prefix count is bounded by the leaf count");
            while let Some(b) = self.branch(node) {
                pending.push(b.children[1]).expect("strictly increasing split bits");
                node = b.children[0];
            }
            next = pending.pop();
            self.leaf(node).symbol
        })
    }

    /// Select the shortest ranked prefix reaching coverage, subject to the
    /// symbol cap. The digest covers the entire distribution, including the tail.
    pub fn select_pareto<'a>(
        &self,
        config: ParetoConfig,
        alloc: Alloc<'a>,
    ) -> Result<ParetoHotSet<'a>, HeatError> {
        let total_weight = self.root.map_or(0, |node| self.totals(node).0);
        let target_weight = config.target(total_weight)?;
        let cap = config.max_hot_symbols.unwrap_or(self.leaves.len());
        let (selected_count, selected_weight, cutoff_weight) = self.root.map_or(
            (0, 0, 0),
            |node| self.prefix(node, target_weight, cap),
        );
        let symbols = if selected_count == 0 {
            None
        } else {
            let mut keys = AThinArcSlice::try_from_iter_in(self.prefix_symbols(selected_count), alloc)
                .map_err(|_| HeatError::Allocation)?;
            keys.get_mut_slice().expect("new index has a single owner").sort_unstable();
            Some(keys)
        };
        let stats = ParetoStats {
            positive_symbol_count: self.leaves.len(),
            selected_count,
            total_weight,
            target_weight,
            selected_weight,
            cutoff_weight,
            budget_capped: selected_weight < target_weight,
            root_digest: self.root_digest(),
        };
        Ok(ParetoHotSet { symbols, stats })
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let erased = Erased::new(alloc.alloc());
        self.branches.drop_with(erased.handle());
        self.leaves.drop_with(erased.handle());
    }
}

impl<'id, A: Allocator> DropWith<&BrandedAlloc<'id, A>> for WeightedPatriciaTree<'id> {
    #[blaze::consumes]
    fn drop_with(self, alloc: &BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

/// Compact membership index. The slice stores its allocator in its allocation
/// header, so ordinary drop of an enclosing policy releases it.
pub struct ParetoHotSet<'a> {
    symbols: Option<AThinArcSlice<'a, SymbolKey>>,
    stats: ParetoStats,
}

impl<'a> ParetoHotSet<'a> {
    /// Stream strictly increasing positive symbols, ignoring zero weights.
    /// Scratch storage is released on both success and failure.
    pub fn from_canonical_weights(
        weights: impl IntoIterator<Item = WeightedSymbol>,
        config: ParetoConfig,
        alloc: Alloc<'a>,
    ) -> Result<Self, HeatError> {
        BrandedAlloc::scope(alloc, |scratch| {
            let tree = LinearGuard::new(
                WeightedPatriciaTree::from_canonical_weights(weights, scratch)?,
                |tree| tree.free(scratch),
            );
            tree.select_pareto(config, alloc)
        })
    }

    pub fn contains(&self, symbol: &SymbolKey) -> bool {
        self.as_slice().binary_search(symbol).is_ok()
    }

    pub fn stats(&self) -> ParetoStats {
        self.stats
    }

    pub fn len(&self) -> usize {
        self.as_slice().len()
    }

    pub fn is_empty(&self) -> bool {
        self.symbols.is_none()
    }

    pub fn as_slice(&self) -> &[SymbolKey] {
        self.symbols.as_ref().map_or(&[], |keys| keys.slice())
    }
}
