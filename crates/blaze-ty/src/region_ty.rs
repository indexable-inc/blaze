//! First-Class Lexical Bump Regions & Escape Proofs (`blaze-ty::region_ty`).
//!
//! Models lexical `region 'r { ... }` scopes, their parent-chain nesting hierarchy, compile-time
//! escape proofs, and stack-promotion eligibility:
//!
//! - [`LexicalRegionId`]: unique handle naming one lexical `region 'r { ... }` scope.
//! - [`RegionScope`]: lexical scope descriptor holding its enclosing `parent` link, optional
//!   static byte budget, and `no_alias` proof flag.
//! - [`EscapeReason`] & [`EscapeVerdict`]: three-way lowering classification:
//!   - [`EscapeVerdict::StackPromotable`] when non-escaping and statically bounded `<= STACK_PROMOTE_CAP` (4096 B),
//!   - [`EscapeVerdict::BumpResettable`] when non-escaping but dynamically sized or larger than the stack cap,
//!   - [`EscapeVerdict::Escapes`] refusing any value parameterized by `'r` that leaves its lexical scope.
//! - [`RegionAnalysis`]: explicit-allocator (`Alloc<'a>`), zero-recursion (`#![forbid(unsafe_code)]`,
//!   `#![no_std]`) escape analyzer walking transitive `Struct` / `Tuple` / `Enum` / `Slice` / `Array` /
//!   `Closure` type graphs bounded by [`MAX_WALK_DEPTH`] (Rule 18).

use core::fmt;

use blaze_own::Alloc;

use crate::guarded::GuardedVec;

use crate::ids::{ArgKind, Region, Ty};
use crate::tys::{PredKind, TyKind, Tys};

/// Maximum transitive nesting depth walked during type escape analysis (Rule 18).
pub const MAX_WALK_DEPTH: usize = 32;

/// Maximum total graph nodes visited in a single escape walk (Rule 18: bounds DAG fan-out).
pub const MAX_WALK_STEPS: usize = 4096;

/// Maximum static byte budget eligible for stack promotion (4 KiB).
pub const STACK_PROMOTE_CAP: u32 = 4096;

/// Maximum enclosing lexical region chain depth walked by `outlives` (Rule 18).
pub const MAX_SCOPE_CHAIN: usize = 64;

/// Unique identifier for a lexical `region 'r { ... }` scope.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct LexicalRegionId(pub u32);

impl LexicalRegionId {
    /// Constructs a [`LexicalRegionId`] from its numeric slot.
    #[inline]
    pub const fn new(id: u32) -> Self {
        Self(id)
    }

    /// Raw numeric identifier.
    #[inline]
    pub const fn index(self) -> u32 {
        self.0
    }
}

impl fmt::Display for LexicalRegionId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "'r{}", self.0)
    }
}

/// Lexical `region 'r { ... }` scope descriptor with parent chain and static byte budget.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct RegionScope {
    /// Unique identifier of this lexical region.
    pub id: LexicalRegionId,
    /// Enclosing lexical region, or `None` when directly inside a function body.
    pub parent: Option<LexicalRegionId>,
    /// Statically proven upper bound on total bytes allocated in this region, or `None` if dynamic.
    pub max_static_bytes: Option<u32>,
    /// Whether allocations within this region are provably non-aliasing (`noalias` for LIR).
    pub no_alias: bool,
}

impl RegionScope {
    /// Creates a new non-aliasing lexical region scope.
    #[inline]
    pub const fn new(
        id: LexicalRegionId,
        parent: Option<LexicalRegionId>,
        max_static_bytes: Option<u32>,
    ) -> Self {
        Self { id, parent, max_static_bytes, no_alias: true }
    }

    /// Overrides whether allocations in this region carry `noalias` proof metadata.
    #[inline]
    pub const fn with_no_alias(self, no_alias: bool) -> Self {
        Self { no_alias, ..self }
    }

    /// Returns `Some(max_bytes)` when this scope's static budget fits within [`STACK_PROMOTE_CAP`].
    #[inline]
    pub const fn stack_promotable_bytes(self) -> Option<u32> {
        match self.max_static_bytes {
            Some(bytes) if bytes <= STACK_PROMOTE_CAP => Some(bytes),
            Some(_) | None => None,
        }
    }
}

/// Why a value parameterized by a lexical region `'r` was rejected as escaping.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum EscapeReason {
    /// Value or type mentioning `'r` is returned from `region 'r { ... }`.
    ReturnedFromRegion,
    /// Value or type mentioning `'r` is stored into a place owned by an enclosing scope.
    StoredInOuterPlace,
    /// Value or type mentioning `'r` is captured by a closure that outlives `'r`.
    CapturedByEscapingClosure,
    /// Value or type mentioning `'r` is sent across a thread boundary.
    SentAcrossThread,
}

impl fmt::Display for EscapeReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            EscapeReason::ReturnedFromRegion => {
                f.write_str("region-allocated value cannot be returned from its lexical region")
            }
            EscapeReason::StoredInOuterPlace => {
                f.write_str("region-allocated value cannot be stored into an enclosing place")
            }
            EscapeReason::CapturedByEscapingClosure => {
                f.write_str("region-allocated value cannot be captured by a closure that outlives the region")
            }
            EscapeReason::SentAcrossThread => {
                f.write_str("region-allocated value cannot be sent across a thread boundary")
            }
        }
    }
}

/// Compile-time escape and lowering verdict for a lexical `region 'r { ... }` scope.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum EscapeVerdict {
    /// Non-escaping and statically bounded `<= STACK_PROMOTE_CAP`: eligible for stack promotion.
    StackPromotable { max_bytes: u32 },
    /// Non-escaping, but dynamically sized or `> STACK_PROMOTE_CAP`: stays on bump frame with O(1) reset.
    BumpResettable { no_alias: bool },
    /// Rejected: at least one value mentioning `'r` escapes its lexical scope.
    Escapes { reason: EscapeReason },
}

impl EscapeVerdict {
    /// Returns `true` iff the region was rejected due to an escaping value.
    #[inline]
    pub const fn is_escaping(self) -> bool {
        matches!(self, EscapeVerdict::Escapes { .. })
    }

    /// Returns `true` iff the region is eligible for stack promotion.
    #[inline]
    pub const fn is_stack_promotable(self) -> bool {
        matches!(self, EscapeVerdict::StackPromotable { .. })
    }

    /// Returns the [`EscapeReason`] if this verdict refused an escape.
    #[inline]
    pub const fn escape_reason(self) -> Option<EscapeReason> {
        match self {
            EscapeVerdict::Escapes { reason } => Some(reason),
            EscapeVerdict::StackPromotable { .. } | EscapeVerdict::BumpResettable { .. } => None,
        }
    }
}

/// Depth limit reached while walking a nested type graph (Rule 18).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DepthLimitExceeded {
    pub max_depth: usize,
}

/// Visit-step limit reached while walking a type graph (Rule 18).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StepLimitExceeded {
    pub max_steps: usize,
}

/// Errors produced by [`RegionAnalysis`] or [`mentions_region_in_tys`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RegionAnalysisError {
    /// Referenced a [`LexicalRegionId`] that was never registered in the analysis.
    UnknownRegion(LexicalRegionId),
    /// Attempted to register the same [`LexicalRegionId`] twice.
    DuplicateRegion(LexicalRegionId),
    /// Referenced a [`RegionTyId`] past the end of the type node table.
    InvalidType(RegionTyId),
    /// Parent chain exceeded [`MAX_SCOPE_CHAIN`] or formed a cycle.
    ScopeCycle { region: LexicalRegionId },
    /// Transitive type walk exceeded [`MAX_WALK_DEPTH`] (Rule 18).
    DepthLimit(DepthLimitExceeded),
    /// Transitive type walk exceeded [`MAX_WALK_STEPS`] (Rule 18).
    StepLimit(StepLimitExceeded),
}

blaze_own::enum_from!(RegionAnalysisError {
    DepthLimit(DepthLimitExceeded),
    StepLimit(StepLimitExceeded),
});

impl fmt::Display for RegionAnalysisError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            RegionAnalysisError::UnknownRegion(id) => {
                write!(f, "unknown lexical region {id}")
            }
            RegionAnalysisError::DuplicateRegion(id) => {
                write!(f, "duplicate lexical region {id}")
            }
            RegionAnalysisError::InvalidType(RegionTyId(idx)) => {
                write!(f, "invalid region type node index {idx}")
            }
            RegionAnalysisError::ScopeCycle { region } => {
                write!(f, "lexical region {region} parent chain exceeded {MAX_SCOPE_CHAIN} or cycled")
            }
            RegionAnalysisError::DepthLimit(DepthLimitExceeded { max_depth }) => {
                write!(f, "region escape walk exceeded max depth of {max_depth}")
            }
            RegionAnalysisError::StepLimit(StepLimitExceeded { max_steps }) => {
                write!(f, "region escape walk exceeded max step budget of {max_steps}")
            }
        }
    }
}

/// Handle to a structural type node inside [`RegionAnalysis`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct RegionTyId(pub u32);

/// Structural type node carrying lexical region parameters for transitive escape analysis.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RegionTyKind {
    /// Region-free scalar or primitive (`bool`, `u64`, `()`, etc.).
    Scalar { size_bytes: u32 },
    /// Reference or region-owned handle (`&'r T`, `BVec<'r, T>`, `Box<T, &'r Frame>`).
    RegionRef { region: LexicalRegionId, inner: RegionTyId, alloc_bytes: Option<u32> },
    /// Slice view (`&'r [T]` or unsized `[T]`) parameterized by optional lexical region.
    Slice { region: Option<LexicalRegionId>, elem: RegionTyId, max_len: Option<u32> },
    /// Fixed-length array `[T; len]`.
    Array { elem: RegionTyId, len: u32 },
    /// Tuple `(T0, T1, ...)` whose element ids live in `pool[start..start + len]`.
    Tuple { start: u32, len: u32 },
    /// Nominal `struct` with optional region argument and fields in `pool[start..start + len]`.
    Struct { region: Option<LexicalRegionId>, start: u32, len: u32 },
    /// Nominal `enum` with optional region argument and variant payloads in `pool[start..start + len]`.
    Enum { region: Option<LexicalRegionId>, start: u32, len: u32 },
    /// Closure environment whose captured field types live in `pool[start..start + len]`.
    Closure { captures_start: u32, captures_len: u32 },
}

/// One escape-relevant use site of a value produced inside a lexical region.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RegionUseSite {
    /// Value returned as the block result of `region 'r { ... }`.
    BlockReturn { ty: RegionTyId },
    /// Value written into a place owned by `target_scope` (`None` = outside all lexical regions).
    OuterPlaceStore { ty: RegionTyId, target_scope: Option<LexicalRegionId> },
    /// Closure capturing environment `closure_ty` that lives in `closure_scope` (`None` = outer scope).
    ClosureCapture { closure_ty: RegionTyId, closure_scope: Option<LexicalRegionId> },
    /// Value transmitted across a thread boundary (`spawn`, channel send).
    ThreadSend { ty: RegionTyId },
}

/// Lexical region escape analyzer over an explicit allocator `Alloc<'a>`.
///
/// Tracks the registered lexical scope hierarchy and a compact pool of structural type nodes,
/// proving whether values parameterized by a [`LexicalRegionId`] stay strictly within their
/// lexical scope using an iterative work stack bounded by [`MAX_WALK_DEPTH`] and [`MAX_WALK_STEPS`].
pub struct RegionAnalysis<'a> {
    scopes: GuardedVec<'a, RegionScope>,
    nodes: GuardedVec<'a, RegionTyKind>,
    pool: GuardedVec<'a, RegionTyId>,
    alloc: Alloc<'a>,
}

impl<'a> RegionAnalysis<'a> {
    /// Creates an empty [`RegionAnalysis`] backed by `alloc`.
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self {
            scopes: GuardedVec::new_in(alloc),
            nodes: GuardedVec::new_in(alloc),
            pool: GuardedVec::new_in(alloc),
            alloc,
        }
    }

    /// Registers a new lexical [`RegionScope`], validating its parent exists and no duplicate id is added.
    pub fn push_scope(&mut self, scope: RegionScope) -> Result<(), RegionAnalysisError> {
        if self.scope(scope.id).is_some() {
            return Err(RegionAnalysisError::DuplicateRegion(scope.id));
        }
        if let Some(parent) = scope.parent {
            if parent == scope.id {
                return Err(RegionAnalysisError::ScopeCycle { region: scope.id });
            }
            if self.scope(parent).is_none() {
                return Err(RegionAnalysisError::UnknownRegion(parent));
            }
        }
        self.scopes.push(scope);
        Ok(())
    }

    /// Updates the static byte budget and `no_alias` flag of an already-registered scope.
    pub fn update_scope_budget(
        &mut self,
        id: LexicalRegionId,
        max_static_bytes: Option<u32>,
        no_alias: bool,
    ) -> Result<(), RegionAnalysisError> {
        for scope in self.scopes.as_mut_slice() {
            if scope.id == id {
                scope.max_static_bytes = max_static_bytes;
                scope.no_alias = no_alias;
                return Ok(());
            }
        }
        Err(RegionAnalysisError::UnknownRegion(id))
    }

    /// Looks up a registered [`RegionScope`] by id.
    pub fn scope(&self, id: LexicalRegionId) -> Option<RegionScope> {
        self.scopes.iter().copied().find(|s| s.id == id)
    }

    /// Returns `Ok(true)` iff `longer` outlives `shorter` (`longer == shorter` or `longer` is an
    /// ancestor of `shorter` along the lexical parent chain).
    pub fn outlives(
        &self,
        longer: LexicalRegionId,
        shorter: LexicalRegionId,
    ) -> Result<bool, RegionAnalysisError> {
        if self.scope(longer).is_none() {
            return Err(RegionAnalysisError::UnknownRegion(longer));
        }
        let mut cursor = Some(shorter);
        for _ in 0..MAX_SCOPE_CHAIN {
            let Some(cur) = cursor else {
                return Ok(false);
            };
            if cur == longer {
                return Ok(true);
            }
            let Some(scope) = self.scope(cur) else {
                return Err(RegionAnalysisError::UnknownRegion(cur));
            };
            cursor = scope.parent;
        }
        Err(RegionAnalysisError::ScopeCycle { region: shorter })
    }

    /// Interns a region-free scalar type node.
    pub fn scalar(&mut self, size_bytes: u32) -> RegionTyId {
        self.push_node(RegionTyKind::Scalar { size_bytes })
    }

    /// Interns a reference or region-backed handle (`&'r T`, `BVec<'r, T>`, `Box<T, &'r Frame>`).
    pub fn region_ref(
        &mut self,
        region: LexicalRegionId,
        inner: RegionTyId,
        alloc_bytes: Option<u32>,
    ) -> RegionTyId {
        self.push_node(RegionTyKind::RegionRef { region, inner, alloc_bytes })
    }

    /// Interns a slice type (`&'r [T]` or `[T]`).
    pub fn slice(
        &mut self,
        region: Option<LexicalRegionId>,
        elem: RegionTyId,
        max_len: Option<u32>,
    ) -> RegionTyId {
        self.push_node(RegionTyKind::Slice { region, elem, max_len })
    }

    /// Interns a fixed-length array `[T; len]`.
    pub fn array(&mut self, elem: RegionTyId, len: u32) -> RegionTyId {
        self.push_node(RegionTyKind::Array { elem, len })
    }

    /// Interns a tuple `(T0, T1, ...)`.
    pub fn tuple(&mut self, elems: &[RegionTyId]) -> RegionTyId {
        let (start, len) = self.push_pool(elems);
        self.push_node(RegionTyKind::Tuple { start, len })
    }

    /// Interns a nominal `struct` with optional region parameter and field types.
    pub fn struct_ty(&mut self, region: Option<LexicalRegionId>, fields: &[RegionTyId]) -> RegionTyId {
        let (start, len) = self.push_pool(fields);
        self.push_node(RegionTyKind::Struct { region, start, len })
    }

    /// Interns a nominal `enum` with optional region parameter and variant payload types.
    pub fn enum_ty(&mut self, region: Option<LexicalRegionId>, payloads: &[RegionTyId]) -> RegionTyId {
        let (start, len) = self.push_pool(payloads);
        self.push_node(RegionTyKind::Enum { region, start, len })
    }

    /// Interns a closure environment capturing the given field types.
    pub fn closure_ty(&mut self, captures: &[RegionTyId]) -> RegionTyId {
        let (captures_start, captures_len) = self.push_pool(captures);
        self.push_node(RegionTyKind::Closure { captures_start, captures_len })
    }

    /// Checks whether `root` directly or transitively mentions any lexical region that ends at or
    /// inside `boundary` (i.e., `boundary` outlives `r`, so `r` cannot leave `boundary`).
    ///
    /// Regions strictly enclosing `boundary` (outer regions) return `Ok(false)` because they
    /// outlive `boundary` and may safely cross its exit.
    pub fn escapes_scope(
        &self,
        root: RegionTyId,
        boundary: LexicalRegionId,
    ) -> Result<bool, RegionAnalysisError> {
        if self.scope(boundary).is_none() {
            return Err(RegionAnalysisError::UnknownRegion(boundary));
        }
        self.walk_type_for_region(root, |found| self.outlives(boundary, found))
    }

    /// Checks whether storing or capturing a value of type `root` from `source_region` into
    /// `target_scope` (`None` = outside all lexical regions) causes a lexical-region escape.
    ///
    /// - If `target_scope` is `None`: any region enclosed by `source_region` (or any lexical
    ///   region at all) escapes the function's lexical region boundary.
    /// - If `target_scope` is `Some(dst)`: any region `r` mentioned in `root` that does not
    ///   outlive `dst` (`!outlives(r, dst)`) escapes `source_region` into a longer-lived place.
    pub fn escapes_to_target(
        &self,
        root: RegionTyId,
        source_region: LexicalRegionId,
        target_scope: Option<LexicalRegionId>,
    ) -> Result<bool, RegionAnalysisError> {
        if self.scope(source_region).is_none() {
            return Err(RegionAnalysisError::UnknownRegion(source_region));
        }
        match target_scope {
            None => self.walk_type_for_region(root, |found| self.outlives(source_region, found)),
            Some(dst) => {
                if self.scope(dst).is_none() {
                    return Err(RegionAnalysisError::UnknownRegion(dst));
                }
                self.walk_type_for_region(root, |found| {
                    let lives_long_enough = self.outlives(found, dst)?;
                    Ok(!lives_long_enough)
                })
            }
        }
    }

    /// Verifies all `sites` against `region_id` and computes the final [`EscapeVerdict`]:
    /// - Returns [`EscapeVerdict::Escapes`] on the first site where a value parameterized by
    ///   `region_id` (or an inner nested region) escapes its lexical scope.
    /// - Otherwise returns [`EscapeVerdict::StackPromotable`] if `region_id`'s static byte budget
    ///   is `Some(b)` with `b <= STACK_PROMOTE_CAP`.
    /// - Otherwise returns [`EscapeVerdict::BumpResettable`] preserving `scope.no_alias`.
    pub fn analyze_region(
        &self,
        region_id: LexicalRegionId,
        sites: &[RegionUseSite],
    ) -> Result<EscapeVerdict, RegionAnalysisError> {
        let Some(scope) = self.scope(region_id) else {
            return Err(RegionAnalysisError::UnknownRegion(region_id));
        };

        for &site in sites {
            match site {
                RegionUseSite::BlockReturn { ty } => {
                    if self.escapes_scope(ty, region_id)? {
                        return Ok(EscapeVerdict::Escapes {
                            reason: EscapeReason::ReturnedFromRegion,
                        });
                    }
                }
                RegionUseSite::OuterPlaceStore { ty, target_scope } => {
                    if self.escapes_to_target(ty, region_id, target_scope)? {
                        return Ok(EscapeVerdict::Escapes {
                            reason: EscapeReason::StoredInOuterPlace,
                        });
                    }
                }
                RegionUseSite::ClosureCapture { closure_ty, closure_scope } => {
                    if self.escapes_to_target(closure_ty, region_id, closure_scope)? {
                        return Ok(EscapeVerdict::Escapes {
                            reason: EscapeReason::CapturedByEscapingClosure,
                        });
                    }
                }
                RegionUseSite::ThreadSend { ty } => {
                    if self.escapes_scope(ty, region_id)? {
                        return Ok(EscapeVerdict::Escapes {
                            reason: EscapeReason::SentAcrossThread,
                        });
                    }
                }
            }
        }

        match scope.stack_promotable_bytes() {
            Some(max_bytes) => Ok(EscapeVerdict::StackPromotable { max_bytes }),
            None => Ok(EscapeVerdict::BumpResettable { no_alias: scope.no_alias }),
        }
    }

    /// Iterative, explicit-stack walk of `root` bounded by [`MAX_WALK_DEPTH`] and [`MAX_WALK_STEPS`].
    fn walk_type_for_region(
        &self,
        root: RegionTyId,
        mut check_region: impl FnMut(LexicalRegionId) -> Result<bool, RegionAnalysisError>,
    ) -> Result<bool, RegionAnalysisError> {
        let mut stack: GuardedVec<'a, (RegionTyId, usize)> = GuardedVec::with_capacity_in(16, self.alloc);
        stack.push((root, 0));
        let mut steps: usize = 0;

        while let Some((ty_id, depth)) = stack.pop() {
            if depth > MAX_WALK_DEPTH {
                return Err(DepthLimitExceeded { max_depth: MAX_WALK_DEPTH }.into());
            }
            steps += 1;
            if steps > MAX_WALK_STEPS {
                return Err(StepLimitExceeded { max_steps: MAX_WALK_STEPS }.into());
            }
            let node = self.node(ty_id)?;
            let next_depth = depth + 1;
            match node {
                RegionTyKind::Scalar { .. } => {}
                RegionTyKind::RegionRef { region, inner, .. } => {
                    if check_region(region)? {
                        return Ok(true);
                    }
                    stack.push((inner, next_depth));
                }
                RegionTyKind::Slice { region, elem, .. } => {
                    if let Some(r) = region
                        && check_region(r)?
                    {
                        return Ok(true);
                    }
                    stack.push((elem, next_depth));
                }
                RegionTyKind::Array { elem, .. } => {
                    stack.push((elem, next_depth));
                }
                RegionTyKind::Tuple { start, len }
                | RegionTyKind::Closure { captures_start: start, captures_len: len } => {
                    self.push_children(&mut stack, start, len, next_depth)?;
                }
                RegionTyKind::Struct { region, start, len }
                | RegionTyKind::Enum { region, start, len } => {
                    if let Some(r) = region
                        && check_region(r)?
                    {
                        return Ok(true);
                    }
                    self.push_children(&mut stack, start, len, next_depth)?;
                }
            }
        }
        Ok(false)
    }

    fn push_children(
        &self,
        stack: &mut GuardedVec<'a, (RegionTyId, usize)>,
        start: u32,
        len: u32,
        next_depth: usize,
    ) -> Result<(), RegionAnalysisError> {
        let s = usize::try_from(start).unwrap_or(usize::MAX);
        let l = usize::try_from(len).unwrap_or(usize::MAX);
        let Some(end) = s.checked_add(l) else {
            return Err(RegionAnalysisError::InvalidType(RegionTyId(start)));
        };
        let Some(slice) = self.pool.get(s..end) else {
            return Err(RegionAnalysisError::InvalidType(RegionTyId(start)));
        };
        for &child in slice.iter().rev() {
            stack.push((child, next_depth));
        }
        Ok(())
    }

    fn node(&self, id: RegionTyId) -> Result<RegionTyKind, RegionAnalysisError> {
        let idx = usize::try_from(id.0).unwrap_or(usize::MAX);
        self.nodes.get(idx).copied().ok_or(RegionAnalysisError::InvalidType(id))
    }

    fn push_node(&mut self, kind: RegionTyKind) -> RegionTyId {
        let idx = u32::try_from(self.nodes.len()).unwrap_or(u32::MAX);
        self.nodes.push(kind);
        RegionTyId(idx)
    }

    fn push_pool(&mut self, items: &[RegionTyId]) -> (u32, u32) {
        let start = u32::try_from(self.pool.len()).unwrap_or(u32::MAX);
        self.pool.extend_from_slice(items);
        let len = u32::try_from(items.len()).unwrap_or(u32::MAX);
        (start, len)
    }
}

/// Bridges lexical region escape checks onto [`Tys`]: iteratively walks `root` (bounded by
/// [`MAX_WALK_DEPTH`] and [`MAX_WALK_STEPS`], Rule 18) and returns `Ok(true)` iff `target`
/// appears anywhere in `root` (references, `dyn` bounds, ADT/closure/alias generic arguments,
/// tuples, records, unions, arrays, slices, or function signatures).
pub fn mentions_region_in_tys(
    tys: &Tys<'_>,
    root: Ty,
    target: Region,
    alloc: Alloc<'_>,
) -> Result<bool, RegionAnalysisError> {
    let mut stack: GuardedVec<'_, (Ty, usize)> = GuardedVec::with_capacity_in(16, alloc);
    stack.push((root, 0));
    let mut steps: usize = 0;

    while let Some((ty, depth)) = stack.pop() {
        if depth > MAX_WALK_DEPTH {
            return Err(DepthLimitExceeded { max_depth: MAX_WALK_DEPTH }.into());
        }
        steps += 1;
        if steps > MAX_WALK_STEPS {
            return Err(StepLimitExceeded { max_steps: MAX_WALK_STEPS }.into());
        }
        let next = depth + 1;
        match tys.ty_kind(ty) {
            TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::SubByteInt(_)
            | TyKind::SmallFloat(_)
            | TyKind::Str
            | TyKind::Never
            | TyKind::Foreign(_)
            | TyKind::Param(_)
            | TyKind::Bound(_, _)
            | TyKind::Canonical(_)
            | TyKind::Placeholder(_, _)
            | TyKind::TyVar(_)
            | TyKind::IntVar(_)
            | TyKind::FloatVar(_)
            | TyKind::Error
            | TyKind::NotAType => {}
            TyKind::Ref(region, inner, _) | TyKind::OutRef(region, inner) => {
                if region == target {
                    return Ok(true);
                }
                stack.push((inner, next));
            }
            TyKind::Dynamic(preds, region) => {
                if region == target {
                    return Ok(true);
                }
                for &pred_arg in tys.list(preds).iter().rev() {
                    if let Some(pred_ty) = pred_arg.ty()
                        && let Some(pred) = tys.as_pred(pred_ty)
                    {
                        match tys.pred_kind(pred) {
                            PredKind::ExTrait(_, args) | PredKind::ExProjection(_, args) => {
                                for &arg in tys.list(args).iter().rev() {
                                    match arg.kind() {
                                        ArgKind::Region(r) => {
                                            if r == target {
                                                return Ok(true);
                                            }
                                        }
                                        ArgKind::Ty(child) => stack.push((child, next)),
                                        ArgKind::Const(_) => {}
                                    }
                                }
                            }
                            PredKind::Trait(_, _)
                            | PredKind::NotTrait(_, _)
                            | PredKind::Projection(_, _)
                            | PredKind::RegionOutlives(_, _)
                            | PredKind::TypeOutlives(_, _)
                            | PredKind::WellFormed(_)
                            | PredKind::ConstHasType(_, _)
                            | PredKind::ConstEvaluatable(_)
                            | PredKind::Subtype(_, _)
                            | PredKind::Coerce(_, _)
                            | PredKind::AliasEq(_, _)
                            | PredKind::AliasSub(_, _)
                            | PredKind::DynCompatible(_)
                            | PredKind::NormalizesTo(_, _)
                            | PredKind::ConstEquate(_, _)
                            | PredKind::Ambiguous
                            | PredKind::ExAuto(_)
                            | PredKind::NotAPred => {}
                        }
                    }
                }
            }
            TyKind::Array(inner, _)
            | TyKind::Slice(inner)
            | TyKind::Pat(inner, _)
            | TyKind::RawPtr(inner, _) => {
                stack.push((inner, next));
            }
            TyKind::Adt(_, args)
            | TyKind::FnDef(_, args)
            | TyKind::FnPtr(args, _)
            | TyKind::Closure(_, args)
            | TyKind::CoroutineClosure(_, args)
            | TyKind::Coroutine(_, args)
            | TyKind::CoroutineWitness(_, args)
            | TyKind::Tuple(args)
            | TyKind::Record(_, args)
            | TyKind::Union(args)
            | TyKind::Alias { args, .. } => {
                for &arg in tys.list(args).iter().rev() {
                    match arg.kind() {
                        ArgKind::Region(r) => {
                            if r == target {
                                return Ok(true);
                            }
                        }
                        ArgKind::Ty(child) => stack.push((child, next)),
                        ArgKind::Const(_) => {}
                    }
                }
            }
        }
    }
    Ok(false)
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;

    use super::{
        DepthLimitExceeded, EscapeReason, EscapeVerdict, LexicalRegionId, MAX_WALK_DEPTH,
        RegionAnalysis, RegionAnalysisError, RegionScope, RegionUseSite, STACK_PROMOTE_CAP,
        mentions_region_in_tys,
    };
    use crate::cx::TyCx;
    use crate::ids::{Mutability, Ty, UintTy};

    #[test]
    fn non_escaping_small_region_promotes_to_stack() {
        let h = heap();
        let mut analysis = RegionAnalysis::new_in(h.alloc());
        let r0 = LexicalRegionId::new(1);
        assert_eq!(analysis.push_scope(RegionScope::new(r0, None, Some(1024))), Ok(()));

        let u64_ty = analysis.scalar(8);
        let verdict = analysis.analyze_region(r0, &[RegionUseSite::BlockReturn { ty: u64_ty }]);
        assert_eq!(verdict, Ok(EscapeVerdict::StackPromotable { max_bytes: 1024 }));

        // Exactly at STACK_PROMOTE_CAP (4096 B) is still stack-promotable.
        let r_cap = LexicalRegionId::new(2);
        assert_eq!(
            analysis.push_scope(RegionScope::new(r_cap, None, Some(STACK_PROMOTE_CAP))),
            Ok(())
        );
        let verdict_cap =
            analysis.analyze_region(r_cap, &[RegionUseSite::BlockReturn { ty: u64_ty }]);
        assert_eq!(
            verdict_cap,
            Ok(EscapeVerdict::StackPromotable { max_bytes: STACK_PROMOTE_CAP })
        );
    }

    #[test]
    fn non_escaping_large_or_dynamic_region_uses_bump_reset() {
        let h = heap();
        let mut analysis = RegionAnalysis::new_in(h.alloc());

        let r_large = LexicalRegionId::new(1);
        assert_eq!(
            analysis.push_scope(RegionScope::new(r_large, None, Some(STACK_PROMOTE_CAP + 1))),
            Ok(())
        );
        let u32_ty = analysis.scalar(4);
        assert_eq!(
            analysis.analyze_region(r_large, &[RegionUseSite::BlockReturn { ty: u32_ty }]),
            Ok(EscapeVerdict::BumpResettable { no_alias: true })
        );

        let r_dyn = LexicalRegionId::new(2);
        assert_eq!(
            analysis.push_scope(RegionScope::new(r_dyn, None, None).with_no_alias(false)),
            Ok(())
        );
        assert_eq!(
            analysis.analyze_region(r_dyn, &[RegionUseSite::BlockReturn { ty: u32_ty }]),
            Ok(EscapeVerdict::BumpResettable { no_alias: false })
        );
    }

    #[test]
    fn refuses_all_four_escape_reasons_including_transitive_aggregates() {
        let h = heap();
        let mut analysis = RegionAnalysis::new_in(h.alloc());
        let r_outer = LexicalRegionId::new(1);
        let r_inner = LexicalRegionId::new(2);
        assert_eq!(analysis.push_scope(RegionScope::new(r_outer, None, Some(512))), Ok(()));
        assert_eq!(
            analysis.push_scope(RegionScope::new(r_inner, Some(r_outer), Some(256))),
            Ok(())
        );

        let u8_ty = analysis.scalar(1);
        let inner_slice = analysis.slice(Some(r_inner), u8_ty, Some(64));
        let wrapped_tuple = analysis.tuple(&[u8_ty, inner_slice]);
        let wrapped_struct = analysis.struct_ty(None, &[wrapped_tuple]);
        let wrapped_enum = analysis.enum_ty(None, &[u8_ty, wrapped_struct]);
        let escaping_closure = analysis.closure_ty(&[u8_ty, wrapped_enum]);

        // 1. ReturnedFromRegion (transitively inside enum -> struct -> tuple -> slice).
        assert_eq!(
            analysis.analyze_region(r_inner, &[RegionUseSite::BlockReturn { ty: wrapped_enum }]),
            Ok(EscapeVerdict::Escapes { reason: EscapeReason::ReturnedFromRegion })
        );

        // 2. StoredInOuterPlace (into enclosing region r_outer and into function scope None).
        assert_eq!(
            analysis.analyze_region(
                r_inner,
                &[RegionUseSite::OuterPlaceStore {
                    ty: wrapped_struct,
                    target_scope: Some(r_outer),
                }],
            ),
            Ok(EscapeVerdict::Escapes { reason: EscapeReason::StoredInOuterPlace })
        );
        assert_eq!(
            analysis.analyze_region(
                r_inner,
                &[RegionUseSite::OuterPlaceStore { ty: inner_slice, target_scope: None }],
            ),
            Ok(EscapeVerdict::Escapes { reason: EscapeReason::StoredInOuterPlace })
        );

        // 3. CapturedByEscapingClosure (closure lives in r_outer, captures r_inner value).
        assert_eq!(
            analysis.analyze_region(
                r_inner,
                &[RegionUseSite::ClosureCapture {
                    closure_ty: escaping_closure,
                    closure_scope: Some(r_outer),
                }],
            ),
            Ok(EscapeVerdict::Escapes { reason: EscapeReason::CapturedByEscapingClosure })
        );

        // 4. SentAcrossThread (region-allocated handle sent across thread boundary).
        let inner_ref = analysis.region_ref(r_inner, u8_ty, Some(64));
        assert_eq!(
            analysis.analyze_region(r_inner, &[RegionUseSite::ThreadSend { ty: inner_ref }]),
            Ok(EscapeVerdict::Escapes { reason: EscapeReason::SentAcrossThread })
        );

        // Contrast: returning an outer-region slice from inner region is ALLOWED.
        let outer_slice = analysis.slice(Some(r_outer), u8_ty, Some(32));
        assert_eq!(
            analysis.analyze_region(r_inner, &[RegionUseSite::BlockReturn { ty: outer_slice }]),
            Ok(EscapeVerdict::StackPromotable { max_bytes: 256 })
        );
    }

    #[test]
    fn depth_bound_stops_excessively_nested_type_walks() {
        let h = heap();
        let mut analysis = RegionAnalysis::new_in(h.alloc());
        let r0 = LexicalRegionId::new(1);
        assert_eq!(analysis.push_scope(RegionScope::new(r0, None, Some(64))), Ok(()));

        let mut cur = analysis.scalar(4);
        for _ in 0..=MAX_WALK_DEPTH {
            cur = analysis.array(cur, 1);
        }
        assert_eq!(
            analysis.escapes_scope(cur, r0),
            Err(RegionAnalysisError::DepthLimit(DepthLimitExceeded { max_depth: MAX_WALK_DEPTH }))
        );
    }

    #[test]
    fn tys_bridge_detects_region_in_references_and_tuples() {
        let h = heap();
        let a = h.alloc();
        let mut cx = TyCx::new_in(a);
        let r_target = cx.tys.re_early_param(0);
        let r_other = cx.tys.re_early_param(1);
        let u32_ty = Ty::uint(UintTy::U32);
        let slice_u32 = cx.tys.slice(u32_ty);
        let ref_target = cx.tys.reference(r_target, slice_u32, Mutability::Not);
        let ref_other = cx.tys.reference(r_other, slice_u32, Mutability::Not);
        let tup_with_target = cx.tys.tuple_of(&[u32_ty, ref_target]);
        let tup_without_target = cx.tys.tuple_of(&[u32_ty, ref_other]);

        assert_eq!(mentions_region_in_tys(&cx.tys, tup_with_target, r_target, a), Ok(true));
        assert_eq!(mentions_region_in_tys(&cx.tys, tup_without_target, r_target, a), Ok(false));
    }
}
