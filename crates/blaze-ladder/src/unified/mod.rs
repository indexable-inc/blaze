//! Pillar #1 unified zero-copy pipeline (`UnifiedCatalog` + `UnifiedAdts` + `MonoWorker`).
//!
//! Replaces the second front end (`LazyProgram` + `Buckets::for_source` + `blaze-build::walk`)
//! with one read-only, lock-free facade over mmap'd records:
//! - `VerifiedUnified<'m>` (`BZIR01`): drop-elaborated generic body + zero-copy `PTysView<'m>`
//!   + closed-world sorted `RefEntry[]`,
//! - `HeadView<'m>` (`BZFZ` / `BZHV`): self-describing `DefOrigin`, 32 B `FnRowFacts`,
//!   `ObjectTraitView`, and `AdtHeadView`,
//! - `ImplShelf` / `TableSet::paged` (`CrateImpls`): pre-indexed impl buckets from `Stage::Heads`,
//! - `VerifiedBzcv<'m>` (`BZCV01`): canonical self-contained constant value records.
//!
//! Every `RefEntry` referenced by a body is verified up front into a [`ResolvedRef<'m>`] proof
//! token before codegen begins, making `NoAdt` and `BodyError::NoHead` unrepresentable at the
//! type level (Rule 73 & Rule 74).
#![forbid(unsafe_code)]

pub mod adts;
pub mod catalog;
pub mod worker;

pub use adts::{UnifiedAdts, UnifiedAdtsConfig, UnifiedLayoutFacts};
pub use blaze_body_eval::bzcv::{BZCV_MAGIC, BZCV_VERSION};
pub use blaze_build::{OverflowChecks, Panic, UbChecks};
pub use catalog::{CatalogError, ResolvedRef, ResolvedTarget, UnifiedCatalog, UnifiedCatalogBuilder};
pub use worker::{ConstEvalOutput, MonoLirOutput, MonoWorker, MonoWorkerError};
