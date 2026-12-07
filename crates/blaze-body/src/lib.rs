//! The body: one complete, typed, generic form per function body, written by the one lowering
//! and read by every backend (docs/plan/design/backend-next.md, "The body", D119).
//!
//! - [`body`]: typed ids, each row's form as a Rust value, and the body as flat tables of
//!   fixed-width rows ([`Body`] owned, [`BodyRef`] read in place).
//! - [`code`]: the stable encoding of every row and enum: one home for every number.
//! - [`build`]: [`BodyBuilder`], what a lowering writes a body with.
//! - [`text`]: the text form, printed and parsed with an exact round trip.
//! - [`verify`]: the well-formedness check, returning the [`Verified`] proof later passes take.
//! - [`record`]: the body as one blaze-format record, written once and read in place.
//! - [`kept`]: the body with the portable type table it indexes, as the Bodies stage keeps
//!   it for a run to build instances from (run.md R4).
//!
//! Every function is sans-IO and takes the allocator it allocates in.

#![no_std]
#![forbid(unsafe_code)]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]

pub mod body;
pub mod build;
pub mod code;
pub(crate) mod guarded;
pub mod kept;
pub mod mono_outline;
pub mod record;
pub mod text;
pub mod unified;
pub mod verify;

#[cfg(test)]
mod tests;

pub use body::{
    AggregateKind, AsmArch, AsmOpKind, AsmOpRow, AsmPiece, AsmRegKind, AsmRow, AssertKind, BadRow,
    BinOp, Block, BlockKind, BlockRow, Body, BodyRef, BorrowKind, Callee, CalleeId, CastKind,
    Const, ConstDecl, ConstKind, Edge, Loan, LoanRow, Local, LocalDecl, LocalKind, NONE, Operand,
    Ops, Origin, Place, PlaceRow, Point, Proj, Role, Span, Stmt, StmtKind, StmtRow, Subset, Table,
    TyError, TyListRef, UnOp, Unwind, Value,
};
pub use build::{AsmOpInput, AsmPieceInput, BodyBuilder, BuildError};
pub use kept::{KEPT_VERSION, Kept, KeptColumn, KeptError, KeptRoot, TableId};
pub use mono_outline::{
    MONO_OUTLINE_DOMAIN_HI, MONO_OUTLINE_DOMAIN_LO, OutlineError, OutlineOpts, OutlineResult,
    OutlineStats, OutlinedRegion, hash_structural_ty, is_concrete_ty, is_concrete_ty_in_ptys,
    is_trivially_copy_ty_in_ptys, mono_region_key, outline_monomorphic_regions,
};
pub use record::{EncodeError, OpenError, VERSION, encode, open, try_encode};
pub use text::{ParseError, ParseWhat, PrintError, parse, print};
pub use unified::{
    ClosureEntry, CoroutineEntry, FmtTemplateRow, ItemSiteRow, LocalItemEntry, OpaqueEntry,
    PTysView, ParamUseRow, RecordSchemaWords, RefEntry, SubConstEntry, UNIFIED_MAGIC,
    UNIFIED_VERSION, UnifiedBodyRoot, UnifiedColumn, UnifiedError, UnifiedInput, VerifiedSegment,
    VerifiedUnified, ref_flags, ref_kind, sub_const_flags, unified_flags,
};
pub use verify::{Site, Verified, VerifyError, verify, verify_ref};
