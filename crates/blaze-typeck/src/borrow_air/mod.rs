//! Structural ownership AIR emitted from checked bodies.

#![forbid(unsafe_code)]

pub mod emit;
pub mod facts;
pub mod identity;

pub use crate::region_facts::{RegionFacts, RegionsUnread, SigRegions, UnreadWhy};
pub use crate::regions::Region;
pub use emit::{BorrowAirError, BorrowAirOutcome, EmittedBorrowAir, check_with_borrow_air, emit_structural_air};
pub use facts::{
    AdtCopyArgs, AdtFacts, BodyOut, CallBounds, CallValue, CalleeFacts, ClosureCopy, ClosureDrop,
    CopyAns, CopyOutlives, CopyWalk, CopyWalkError, DropFact, DropWalk, DropWalkError, External,
    Facts, FieldLead, FieldRegion, InputProjectionWhy, InstCopy, Mark, Misfit, Need, NoRegions,
    OutlivesType, OwnerTraitImpl, ParamOrigin, Requirement, RpititOpaque, SelfShape, Shape,
    ShapeBuf, ShapeRefusal, SigLife, Skel, Tie, TieMiss, Ties, TyStack, Variance, index_rows,
    pty_is_copy, pty_is_copy_ans, pty_needs_drop, pty_needs_drop_noting, read_shape, requirement,
};
pub use identity::{Identity, Role};
