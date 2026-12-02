//! Lexical bump-region escape checking and LIR lowering hints (`blaze-typeck::rules::region_escape`).
//!
//! Validates nested `region 'r { ... }` blocks during type checking:
//!
//! - Tracks active lexical region scopes and scoped bindings in [`RegionEnv`] over an explicit
//!   `Alloc<'a>` (no `std`, no `unsafe`, no recursion, bounded nesting [`MAX_REGION_NESTING`]).
//! - Verifies every allocation site targets an active lexical region, every return value of
//!   `region 'r { ... }` does not mention `'r` (or any region nested inside `'r`), and every
//!   assignment into an outer `&mut` place, escaping closure capture, or thread send obeys
//!   lexical region outlives containment.
//! - Delegates transitive type walks and budget verdicts to [`blaze_ty::region_ty::RegionAnalysis`]
//!   and emits [`RegionLoweringHint::PromoteToStack`] (`<= STACK_PROMOTE_CAP`) or
//!   [`RegionLoweringHint::BumpFrameNoAlias`] for `blaze-lir`.

use core::fmt;

use blaze_own::{Alloc, Vec};
use blaze_ty::region_ty::{
    EscapeReason, EscapeVerdict, LexicalRegionId, RegionAnalysis, RegionAnalysisError, RegionScope,
    RegionTyId, RegionUseSite,
};

use crate::ids::{ExprId, Name};

/// Maximum lexical nesting depth of `region 'r { ... }` blocks inside one body (Rule 18).
pub const MAX_REGION_NESTING: usize = 32;

/// Lowering hint emitted by [`check_region_block`] for `blaze-lir`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RegionLoweringHint {
    /// Non-escaping region whose statically proven total allocation footprint is `<= STACK_PROMOTE_CAP`:
    /// LIR promotes all region allocations directly to fixed stack slots (zero bump traffic).
    PromoteToStack(u32),
    /// Non-escaping region that is dynamically sized or exceeds `STACK_PROMOTE_CAP`:
    /// LIR lowers to a task `Frame` bump region with `noalias` pointer metadata and O(1) bulk reset.
    BumpFrameNoAlias,
}

/// A local binding or mutable place tracked in [`RegionEnv`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct RegionBinding {
    /// Binding identifier (e.g., `Name::of("out_slot")`).
    pub name: Name,
    /// Lexical region owning this binding, or `None` when declared outside all lexical regions.
    pub owner_region: Option<LexicalRegionId>,
    /// Type node of this binding inside `RegionEnv::analysis`.
    pub ty: RegionTyId,
    /// Whether this binding is mutable / writable as an assignment destination (`&mut` slot).
    pub mutable: bool,
}

/// One allocation performed inside a lexical `region 'r { ... }` block.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct RegionAllocSite {
    /// Expression performing the allocation.
    pub expr: ExprId,
    /// Lexical region receiving the allocation.
    pub region: LexicalRegionId,
    /// Allocated handle/value type in `RegionEnv::analysis`.
    pub ty: RegionTyId,
    /// Statically proven upper bound in bytes for this site, or `None` when dynamically sized.
    pub static_bytes: Option<u32>,
    /// Whether pointers produced by this site may alias other pointers in the region.
    pub may_alias: bool,
}

/// One escape-sensitive operation observed inside a `region 'r { ... }` block.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RegionBlockOp {
    /// Storing `value_ty` into an existing binding `target` (e.g. `*outer_slot = inner_vec`).
    AssignToBinding { expr: ExprId, target: Name, value_ty: RegionTyId },
    /// Closure with environment `closure_ty` escaping into `target_region` (`None` = outer scope).
    CaptureInClosure {
        expr: ExprId,
        closure_ty: RegionTyId,
        target_region: Option<LexicalRegionId>,
    },
    /// Sending `value_ty` across a thread boundary.
    SendAcrossThread { expr: ExprId, value_ty: RegionTyId },
}

/// Description of one lexical `region 'r { ... }` block validated by [`check_region_block`].
#[derive(Clone, Copy, Debug)]
pub struct RegionBlock<'b> {
    /// Expression id of the `region 'r { ... }` block itself.
    pub expr: ExprId,
    /// Lexical region id introduced by this block.
    pub region: LexicalRegionId,
    /// Allocation sites performed within this block.
    pub allocs: &'b [RegionAllocSite],
    /// Assignments, closure captures, and thread sends performed within this block.
    pub ops: &'b [RegionBlockOp],
    /// Optional return expression and type produced by the block (`None` for unit `()`).
    pub result: Option<(ExprId, RegionTyId)>,
}

/// Successful type-checking outcome for a lexical `region 'r { ... }` block.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct RegionCheckOutcome {
    /// Checked lexical region id.
    pub region: LexicalRegionId,
    /// Escape verdict from [`RegionAnalysis`].
    pub verdict: EscapeVerdict,
    /// Codegen lowering hint emitted for `blaze-lir`.
    pub lowering_hint: RegionLoweringHint,
    /// Total static byte budget across sites targeting `region` (`None` if dynamic or overflow).
    pub total_static_bytes: Option<u32>,
    /// Number of allocation sites targeting `region`.
    pub alloc_site_count: u32,
}

/// Type-checking error emitted when a `region 'r { ... }` block violates escape or scope rules.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RegionEscapeError {
    /// A value parameterized by `region` (or an inner region) escaped its lexical scope.
    Escape {
        expr: ExprId,
        region: LexicalRegionId,
        reason: EscapeReason,
        target: Option<Name>,
    },
    /// Assignment referenced a binding not present in [`RegionEnv`].
    UnknownBinding { expr: ExprId, name: Name },
    /// Assignment targeted an immutable binding.
    ImmutableTarget { expr: ExprId, name: Name },
    /// Lexical region nesting exceeded [`MAX_REGION_NESTING`] (Rule 18).
    NestingTooDeep { region: LexicalRegionId, max_depth: usize },
    /// Popped or exited a region that did not match the active stack top.
    UnbalancedRegion { expected: LexicalRegionId, found: Option<LexicalRegionId> },
    /// Allocation site targeted a region not active in the current lexical stack.
    InvalidAllocRegion { expr: ExprId, region: LexicalRegionId, active: LexicalRegionId },
    /// Underlying [`RegionAnalysisError`] from `blaze-ty` (Rule 93 `enum_from!`).
    Analysis(RegionAnalysisError),
}

blaze_own::enum_from!(RegionEscapeError {
    Analysis(RegionAnalysisError),
});

impl fmt::Display for RegionEscapeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            RegionEscapeError::Escape { expr, region, reason, target } => match target {
                Some(name) => write!(
                    f,
                    "expr #{}: lexical region {region} escapes into binding #{}: {reason}",
                    expr.0, name.0
                ),
                None => write!(f, "expr #{}: lexical region {region} escapes: {reason}", expr.0),
            },
            RegionEscapeError::UnknownBinding { expr, name } => {
                write!(f, "expr #{}: assignment target binding #{} is not in scope", expr.0, name.0)
            }
            RegionEscapeError::ImmutableTarget { expr, name } => {
                write!(f, "expr #{}: cannot assign into immutable binding #{}", expr.0, name.0)
            }
            RegionEscapeError::NestingTooDeep { region, max_depth } => {
                write!(
                    f,
                    "lexical region {region} exceeds max nesting depth of {max_depth}"
                )
            }
            RegionEscapeError::UnbalancedRegion { expected, found } => {
                write!(
                    f,
                    "unbalanced lexical region exit: expected {expected}, found {found:?}"
                )
            }
            RegionEscapeError::InvalidAllocRegion { expr, region, active } => {
                write!(
                    f,
                    "expr #{}: allocation targets inactive region {region} inside active region {active}",
                    expr.0
                )
            }
            RegionEscapeError::Analysis(err) => write!(f, "region analysis error: {err}"),
        }
    }
}

/// Active lexical region environment maintained while type-checking nested `region 'r { ... }` blocks.
pub struct RegionEnv<'a> {
    /// Underlying escape analyzer storing scope parent chains and structural type nodes.
    pub analysis: RegionAnalysis<'a>,
    active_stack: Vec<LexicalRegionId, Alloc<'a>>,
    bindings: Vec<RegionBinding, Alloc<'a>>,
    alloc: Alloc<'a>,
}

impl<'a> RegionEnv<'a> {
    /// Creates an empty [`RegionEnv`] in `alloc`.
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self {
            analysis: RegionAnalysis::new_in(alloc),
            active_stack: Vec::new_in(alloc),
            bindings: Vec::new_in(alloc),
            alloc,
        }
    }

    /// Currently active innermost lexical region, or `None` at function body root.
    #[inline]
    pub fn current_region(&self) -> Option<LexicalRegionId> {
        self.active_stack.last().copied()
    }

    /// Current lexical region nesting depth.
    #[inline]
    pub fn depth(&self) -> usize {
        self.active_stack.len()
    }

    /// Returns `true` iff `region` is currently active on the lexical scope stack.
    pub fn is_active(&self, region: LexicalRegionId) -> bool {
        self.active_stack.iter().any(|&active| active == region)
    }

    /// Enters a new lexical region `id` whose parent is the current stack top.
    pub fn push_region(
        &mut self,
        id: LexicalRegionId,
        max_static_bytes: Option<u32>,
    ) -> Result<(), RegionEscapeError> {
        if self.active_stack.len() >= MAX_REGION_NESTING {
            return Err(RegionEscapeError::NestingTooDeep {
                region: id,
                max_depth: MAX_REGION_NESTING,
            });
        }
        let parent = self.current_region();
        self.analysis.push_scope(RegionScope::new(id, parent, max_static_bytes))?;
        self.active_stack.push(id);
        Ok(())
    }

    /// Exits `expected`, verifying balanced LIFO lexical nesting and dropping bindings owned by it.
    pub fn pop_region(&mut self, expected: LexicalRegionId) -> Result<(), RegionEscapeError> {
        let top = self.active_stack.last().copied();
        if top != Some(expected) {
            return Err(RegionEscapeError::UnbalancedRegion { expected, found: top });
        }
        let _ = self.active_stack.pop();
        self.bindings.retain(|b| b.owner_region != Some(expected));
        Ok(())
    }

    /// Records a binding in the environment.
    pub fn bind(&mut self, binding: RegionBinding) {
        self.bindings.push(binding);
    }

    /// Looks up the innermost lexical binding named `name`.
    pub fn lookup_binding(&self, name: Name) -> Option<RegionBinding> {
        self.bindings.iter().rev().copied().find(|b| b.name == name)
    }
}

/// Validates one lexical `region 'r { ... }` block against `env`, enforcing non-escaping return
/// values, outer-place assignments, escaping closure captures, and thread sends, and emits its
/// [`RegionLoweringHint`] for `blaze-lir`.
///
/// If `block.region` is already on top of `env`'s active stack (e.g. an enclosing region that had
/// nested regions checked inside it first), its budget is updated in place and left active for
/// the caller's [`RegionEnv::pop_region`]. Otherwise `block.region` is pushed as a child of the
/// current active region and popped before returning (on both `Ok` and `Err`).
pub fn check_region_block(
    env: &mut RegionEnv<'_>,
    block: &RegionBlock<'_>,
) -> Result<RegionCheckOutcome, RegionEscapeError> {
    let already_active = env.current_region() == Some(block.region);
    if !already_active {
        env.push_region(block.region, Some(0))?;
    }

    let outcome = check_active_region_block(env, block);

    if !already_active {
        let pop_res = env.pop_region(block.region);
        if outcome.is_ok() {
            pop_res?;
        }
    }
    outcome
}

fn check_active_region_block(
    env: &mut RegionEnv<'_>,
    block: &RegionBlock<'_>,
) -> Result<RegionCheckOutcome, RegionEscapeError> {
    let mut total_static_bytes: Option<u32> = Some(0);
    let mut no_alias = true;
    let mut alloc_site_count: u32 = 0;

    for site in block.allocs {
        if !env.is_active(site.region) {
            return Err(RegionEscapeError::InvalidAllocRegion {
                expr: site.expr,
                region: site.region,
                active: block.region,
            });
        }
        if site.region == block.region {
            alloc_site_count = alloc_site_count.saturating_add(1);
            total_static_bytes = match (total_static_bytes, site.static_bytes) {
                (Some(acc), Some(bytes)) => acc.checked_add(bytes),
                (None, _) | (_, None) => None,
            };
            if site.may_alias {
                no_alias = false;
            }
        }
    }

    env.analysis.update_scope_budget(block.region, total_static_bytes, no_alias)?;

    let mut use_sites: Vec<RegionUseSite, Alloc<'_>> =
        Vec::with_capacity_in(block.ops.len() + 1, env.alloc);

    for &op in block.ops {
        match op {
            RegionBlockOp::AssignToBinding { expr, target, value_ty } => {
                let Some(binding) = env.lookup_binding(target) else {
                    return Err(RegionEscapeError::UnknownBinding { expr, name: target });
                };
                if !binding.mutable {
                    return Err(RegionEscapeError::ImmutableTarget { expr, name: target });
                }
                if env.analysis.escapes_to_target(value_ty, block.region, binding.owner_region)? {
                    return Err(RegionEscapeError::Escape {
                        expr,
                        region: block.region,
                        reason: EscapeReason::StoredInOuterPlace,
                        target: Some(target),
                    });
                }
                use_sites.push(RegionUseSite::OuterPlaceStore {
                    ty: value_ty,
                    target_scope: binding.owner_region,
                });
            }
            RegionBlockOp::CaptureInClosure { expr, closure_ty, target_region } => {
                if env.analysis.escapes_to_target(closure_ty, block.region, target_region)? {
                    return Err(RegionEscapeError::Escape {
                        expr,
                        region: block.region,
                        reason: EscapeReason::CapturedByEscapingClosure,
                        target: None,
                    });
                }
                use_sites.push(RegionUseSite::ClosureCapture {
                    closure_ty,
                    closure_scope: target_region,
                });
            }
            RegionBlockOp::SendAcrossThread { expr, value_ty } => {
                if env.analysis.escapes_scope(value_ty, block.region)? {
                    return Err(RegionEscapeError::Escape {
                        expr,
                        region: block.region,
                        reason: EscapeReason::SentAcrossThread,
                        target: None,
                    });
                }
                use_sites.push(RegionUseSite::ThreadSend { ty: value_ty });
            }
        }
    }

    if let Some((ret_expr, ret_ty)) = block.result {
        if env.analysis.escapes_scope(ret_ty, block.region)? {
            return Err(RegionEscapeError::Escape {
                expr: ret_expr,
                region: block.region,
                reason: EscapeReason::ReturnedFromRegion,
                target: None,
            });
        }
        use_sites.push(RegionUseSite::BlockReturn { ty: ret_ty });
    }

    let verdict = env.analysis.analyze_region(block.region, use_sites.as_slice())?;
    let lowering_hint = match verdict {
        EscapeVerdict::StackPromotable { max_bytes } => RegionLoweringHint::PromoteToStack(max_bytes),
        EscapeVerdict::BumpResettable { .. } => RegionLoweringHint::BumpFrameNoAlias,
        EscapeVerdict::Escapes { reason } => {
            return Err(RegionEscapeError::Escape {
                expr: block.expr,
                region: block.region,
                reason,
                target: None,
            });
        }
    };

    Ok(RegionCheckOutcome {
        region: block.region,
        verdict,
        lowering_hint,
        total_static_bytes,
        alloc_site_count,
    })
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;
    use blaze_ty::region_ty::{EscapeReason, EscapeVerdict, LexicalRegionId, STACK_PROMOTE_CAP};

    use super::{
        RegionAllocSite, RegionBinding, RegionBlock, RegionBlockOp, RegionCheckOutcome,
        RegionEnv, RegionEscapeError, RegionLoweringHint, check_region_block,
    };
    use crate::ids::{ExprId, Name};

    #[test]
    fn nested_regions_emit_stack_promotion_for_small_inner_and_bump_frame_for_large_outer() {
        let h = heap();
        let mut env = RegionEnv::new_in(h.alloc());

        let r_outer = LexicalRegionId::new(1);
        let r_inner = LexicalRegionId::new(2);
        let u64_ty = env.analysis.scalar(8);
        let outer_buf_ty = env.analysis.region_ref(r_outer, u64_ty, Some(8192));
        let inner_buf_ty = env.analysis.region_ref(r_inner, u64_ty, Some(512));

        assert_eq!(env.push_region(r_outer, Some(8192)), Ok(()));
        assert_eq!(env.depth(), 1);

        // Inner region allocates 512 B + 256 B = 768 B (<= STACK_PROMOTE_CAP) and returns scalar u64.
        let inner_allocs = [
            RegionAllocSite {
                expr: ExprId(10),
                region: r_inner,
                ty: inner_buf_ty,
                static_bytes: Some(512),
                may_alias: false,
            },
            RegionAllocSite {
                expr: ExprId(11),
                region: r_inner,
                ty: inner_buf_ty,
                static_bytes: Some(256),
                may_alias: false,
            },
        ];
        let inner_block = RegionBlock {
            expr: ExprId(9),
            region: r_inner,
            allocs: &inner_allocs,
            ops: &[],
            result: Some((ExprId(12), u64_ty)),
        };
        let inner_outcome = check_region_block(&mut env, &inner_block);
        assert_eq!(
            inner_outcome,
            Ok(RegionCheckOutcome {
                region: r_inner,
                verdict: EscapeVerdict::StackPromotable { max_bytes: 768 },
                lowering_hint: RegionLoweringHint::PromoteToStack(768),
                total_static_bytes: Some(768),
                alloc_site_count: 2,
            })
        );
        // Inner region was popped automatically; outer region remains active.
        assert_eq!(env.current_region(), Some(r_outer));

        // Outer region allocates 8192 B (> STACK_PROMOTE_CAP) and returns scalar u64 -> BumpFrameNoAlias.
        let outer_allocs = [RegionAllocSite {
            expr: ExprId(2),
            region: r_outer,
            ty: outer_buf_ty,
            static_bytes: Some(STACK_PROMOTE_CAP + 4096),
            may_alias: false,
        }];
        let outer_block = RegionBlock {
            expr: ExprId(1),
            region: r_outer,
            allocs: &outer_allocs,
            ops: &[],
            result: Some((ExprId(13), u64_ty)),
        };
        let outer_outcome = check_region_block(&mut env, &outer_block);
        assert_eq!(
            outer_outcome,
            Ok(RegionCheckOutcome {
                region: r_outer,
                verdict: EscapeVerdict::BumpResettable { no_alias: true },
                lowering_hint: RegionLoweringHint::BumpFrameNoAlias,
                total_static_bytes: Some(STACK_PROMOTE_CAP + 4096),
                alloc_site_count: 1,
            })
        );
        assert_eq!(env.pop_region(r_outer), Ok(()));
        assert_eq!(env.depth(), 0);
    }

    #[test]
    fn inner_region_returning_outer_region_value_is_allowed() {
        let h = heap();
        let mut env = RegionEnv::new_in(h.alloc());

        let r_outer = LexicalRegionId::new(1);
        let r_inner = LexicalRegionId::new(2);
        let u8_ty = env.analysis.scalar(1);
        let outer_slice_ty = env.analysis.slice(Some(r_outer), u8_ty, Some(128));
        let inner_scratch_ty = env.analysis.region_ref(r_inner, u8_ty, Some(256));

        assert_eq!(env.push_region(r_outer, Some(128)), Ok(()));
        env.bind(RegionBinding {
            name: Name::of("outer_slice"),
            owner_region: Some(r_outer),
            ty: outer_slice_ty,
            mutable: false,
        });

        let inner_allocs = [RegionAllocSite {
            expr: ExprId(20),
            region: r_inner,
            ty: inner_scratch_ty,
            static_bytes: Some(256),
            may_alias: false,
        }];
        // Inner region returns a `&'outer [u8]` borrowed from the enclosing region -> ALLOWED.
        let inner_block = RegionBlock {
            expr: ExprId(19),
            region: r_inner,
            allocs: &inner_allocs,
            ops: &[],
            result: Some((ExprId(21), outer_slice_ty)),
        };
        let outcome = check_region_block(&mut env, &inner_block);
        assert_eq!(
            outcome,
            Ok(RegionCheckOutcome {
                region: r_inner,
                verdict: EscapeVerdict::StackPromotable { max_bytes: 256 },
                lowering_hint: RegionLoweringHint::PromoteToStack(256),
                total_static_bytes: Some(256),
                alloc_site_count: 1,
            })
        );
        assert_eq!(env.pop_region(r_outer), Ok(()));
    }

    #[test]
    fn returning_inner_region_slice_is_rejected() {
        let h = heap();
        let mut env = RegionEnv::new_in(h.alloc());

        let r_outer = LexicalRegionId::new(1);
        let r_inner = LexicalRegionId::new(2);
        let u8_ty = env.analysis.scalar(1);
        let inner_slice_ty = env.analysis.slice(Some(r_inner), u8_ty, Some(64));

        assert_eq!(env.push_region(r_outer, Some(1024)), Ok(()));

        let inner_allocs = [RegionAllocSite {
            expr: ExprId(30),
            region: r_inner,
            ty: inner_slice_ty,
            static_bytes: Some(64),
            may_alias: false,
        }];
        let inner_block = RegionBlock {
            expr: ExprId(29),
            region: r_inner,
            allocs: &inner_allocs,
            ops: &[],
            result: Some((ExprId(31), inner_slice_ty)),
        };

        assert_eq!(
            check_region_block(&mut env, &inner_block),
            Err(RegionEscapeError::Escape {
                expr: ExprId(31),
                region: r_inner,
                reason: EscapeReason::ReturnedFromRegion,
                target: None,
            })
        );
        // Even after error, inner region was cleanly popped so outer stays intact.
        assert_eq!(env.current_region(), Some(r_outer));
        assert_eq!(env.pop_region(r_outer), Ok(()));
    }

    #[test]
    fn storing_inner_region_vec_into_outer_mut_slot_is_rejected() {
        let h = heap();
        let mut env = RegionEnv::new_in(h.alloc());

        let r_outer = LexicalRegionId::new(1);
        let r_inner = LexicalRegionId::new(2);
        let u32_ty = env.analysis.scalar(4);
        // `BVec<'r_inner, u32>`: dynamically sized handle parameterized by `r_inner`.
        let inner_vec_ty = env.analysis.region_ref(r_inner, u32_ty, None);
        let outer_slot_ty = env.analysis.region_ref(r_outer, u32_ty, None);

        // Outer mutable `&mut` slot declared in function body (outside all regions) and in `r_outer`.
        let fn_slot = Name::of("fn_out_slot");
        let outer_slot = Name::of("outer_mut_slot");
        env.bind(RegionBinding {
            name: fn_slot,
            owner_region: None,
            ty: u32_ty,
            mutable: true,
        });
        assert_eq!(env.push_region(r_outer, None), Ok(()));
        env.bind(RegionBinding {
            name: outer_slot,
            owner_region: Some(r_outer),
            ty: outer_slot_ty,
            mutable: true,
        });

        let inner_allocs = [RegionAllocSite {
            expr: ExprId(40),
            region: r_inner,
            ty: inner_vec_ty,
            static_bytes: None,
            may_alias: false,
        }];

        // Case A: storing inner-region Vec into an `&mut` slot owned by enclosing `r_outer`.
        let store_to_outer = [RegionBlockOp::AssignToBinding {
            expr: ExprId(41),
            target: outer_slot,
            value_ty: inner_vec_ty,
        }];
        let block_outer_store = RegionBlock {
            expr: ExprId(39),
            region: r_inner,
            allocs: &inner_allocs,
            ops: &store_to_outer,
            result: None,
        };
        assert_eq!(
            check_region_block(&mut env, &block_outer_store),
            Err(RegionEscapeError::Escape {
                expr: ExprId(41),
                region: r_inner,
                reason: EscapeReason::StoredInOuterPlace,
                target: Some(outer_slot),
            })
        );

        // Case B: storing inner-region Vec into an `&mut` slot owned by the enclosing function.
        let r_inner2 = LexicalRegionId::new(3);
        let inner2_vec_ty = env.analysis.region_ref(r_inner2, u32_ty, None);
        let inner2_allocs = [RegionAllocSite {
            expr: ExprId(50),
            region: r_inner2,
            ty: inner2_vec_ty,
            static_bytes: None,
            may_alias: false,
        }];
        let store_to_fn = [RegionBlockOp::AssignToBinding {
            expr: ExprId(51),
            target: fn_slot,
            value_ty: inner2_vec_ty,
        }];
        let block_fn_store = RegionBlock {
            expr: ExprId(49),
            region: r_inner2,
            allocs: &inner2_allocs,
            ops: &store_to_fn,
            result: None,
        };
        assert_eq!(
            check_region_block(&mut env, &block_fn_store),
            Err(RegionEscapeError::Escape {
                expr: ExprId(51),
                region: r_inner2,
                reason: EscapeReason::StoredInOuterPlace,
                target: Some(fn_slot),
            })
        );
        assert_eq!(env.pop_region(r_outer), Ok(()));
    }
}
