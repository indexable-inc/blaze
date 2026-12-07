//! Drop elaboration over the body (docs/plan/design/backend-next.md, "The body", D119 rule 3).
//!
//! The lowering writes every drop un-elaborated: `drop P` means "drop `P` if it is initialized"
//! (the Reference, "Destructors": a variable or temporary is dropped when it goes out of scope
//! only if it is still initialized; a partly moved value drops its remaining fields; unwinding
//! runs the same drops on the cleanup path). The move check knows, at each such row, whether
//! `P` is initialized on every path, on none, on some, or with parts moved out. [`elaborate`]
//! reads that answer through [`DropFacts`] and writes a body in which every `Drop` row is
//! unconditional: once a body, not once an instance.
//!
//! - [`facts`]: the seam, what the move check and the type table answer.
//! - [`elaborate`]: the pass, body to body.
//!
//! Every function is sans-IO and takes the allocator it allocates in.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]

// The elaboration tests use Rust's allocations and `format!`.
#[cfg(test)]
extern crate alloc;

pub mod elaborate;
pub mod facts;
pub mod project;

#[cfg(test)]
mod tests;

pub use elaborate::{ElabError, Plant, elaborate, elaborate_planted};
pub use facts::{
    DropFacts, DropState, DropWithCallee, DropWithContextPass, DropWithCtxTy, DropWithPlan, Field,
    InitsDropFacts, MoveInitState, NeedsDrop, Part, PartState, StructuralArm, StructuralDropNode,
    StructuralDropTree, StructuralField, StructuralProj, VariantDrop,
};
pub use project::{ProjectError, Projected, project, project_with_out_params};

fn no_drop_with(_: blaze_body::Stmt) -> DropWithPlan {
    DropWithPlan::Normal
}

/// Convenience driver wiring sorted `(Stmt, MoveInitState)` answers from `blaze-flow::moves::inits`
/// directly into [`elaborate`].
pub fn elaborate_with_inits<A: core::alloc::Allocator + Copy, N, P>(
    body: blaze_body::Verified<'_>,
    states: &[(blaze_body::Stmt, MoveInitState)],
    bool_ty: blaze_body::body::PTy,
    needs_drop: N,
    project_ty: P,
    alloc: A,
) -> Result<blaze_body::Body<A>, ElabError>
where
    N: Fn(blaze_body::body::PTy) -> NeedsDrop,
    P: Fn(blaze_body::body::PTy, blaze_body::Proj) -> Option<blaze_body::body::PTy>,
{
    let facts = InitsDropFacts {
        states,
        bool_ty,
        tys: None,
        needs_drop,
        project_ty,
        drop_with: no_drop_with as fn(blaze_body::Stmt) -> DropWithPlan,
        structural: StructuralDropTree::default(),
    };
    elaborate(body, &facts, alloc)
}

/// Convenience driver wiring sorted `(Stmt, MoveInitState)` answers from `blaze-flow::moves::inits`
/// and per-statement `DropWith<C>` plans directly into [`elaborate`].
pub fn elaborate_with_inits_drop_with<A: core::alloc::Allocator + Copy, N, P, D>(
    body: blaze_body::Verified<'_>,
    states: &[(blaze_body::Stmt, MoveInitState)],
    bool_ty: blaze_body::body::PTy,
    tys: blaze_body::body::PTys<'_>,
    needs_drop: N,
    project_ty: P,
    drop_with: D,
    structural: StructuralDropTree<'_>,
    alloc: A,
) -> Result<blaze_body::Body<A>, ElabError>
where
    N: Fn(blaze_body::body::PTy) -> NeedsDrop,
    P: Fn(blaze_body::body::PTy, blaze_body::Proj) -> Option<blaze_body::body::PTy>,
    D: Fn(blaze_body::Stmt) -> DropWithPlan,
{
    let facts = InitsDropFacts {
        states,
        bool_ty,
        tys: Some(tys),
        needs_drop,
        project_ty,
        drop_with,
        structural,
    };
    elaborate(body, &facts, alloc)
}
