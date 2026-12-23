//! Tiny Proof-Carrying Type & Borrow Certificate Checker (`BZTC01`).
//!
//! Opt-in certifying compilation (`certify: true`, 0 ms overhead when off): after Blaze's
//! type/borrow/region checker finishes a function, it emits a compact, content-addressed
//! [`TypeBorrowCert`] recording:
//! - Lexical `region` / stack-frame nesting (`RegionDecl`),
//! - Local declarations (`TypeId`, `OwnershipKind`, declaring `RegionId`),
//! - Explicit statement typing, move/drop liveness, borrow/field-view loan origin, and
//!   region-exit steps (`CertStep`),
//! - Concurrent disjointness / aliasing witness edges (`AliasEdge`),
//! - Canonical `BZTC01` magic + BLAKE3 digest covering every field.
//!
//! [`verify_type_borrow_cert`] is a minimal, zero-search, zero-heap-allocation, independent
//! verifier that rejects:
//! 1. **Double-free & drop-of-borrowed-or-moved locals** ([`CertViolation::DoubleFree`],
//!    [`CertViolation::DropAfterMove`], [`CertViolation::DropWhileBorrowed`]),
//! 2. **Overlapping `&mut` / `&` aliasing conflicts** while permitting disjoint field views
//!    such as `&mut self.{a}` and `&mut self.{b}` ([`CertViolation::AliasingConflict`]),
//! 3. **Dangling loans & references escaping their lexical `region` / stack frame**
//!    ([`CertViolation::DanglingLoan`], [`CertViolation::ReferenceEscapesRegion`],
//!    [`CertViolation::DanglingLoanAtRegionExit`]),
//! 4. **Use-after-move / double-move / unconsumed `#[blaze::linear]` locals**
//!    ([`CertViolation::UseAfterMove`], [`CertViolation::DoubleMove`],
//!    [`CertViolation::UnconsumedLinearLocal`]),
//! 5. **Type mismatches & tampered certificates** ([`CertViolation::TypeMismatch`],
//!    [`CertViolation::DigestMismatch`]).
//!
//! Machine-checked invariants mirror `packages/proofs/BlazeLir/TypeBorrowCert.lean` (zero external deps).
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, sans-IO.

use core::fmt;

use blaze_int::Int;
use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard};

/// Canonical 6-byte magic header for Blaze Type & Borrow Certificates.
pub const TYPE_BORROW_CERT_MAGIC: [u8; 6] = *b"BZTC01";

/// Current canonical certificate schema version.
pub const TYPE_BORROW_CERT_VERSION: u16 = 1;

/// Hard upper bound on lexical regions per certificate (DoS bound & stack-only verifier).
pub const MAX_CERT_REGIONS: usize = 64;
/// Hard upper bound on locals per certificate.
pub const MAX_CERT_LOCALS: usize = 256;
/// Hard upper bound on distinct loan IDs per certificate.
pub const MAX_CERT_LOANS: usize = 256;
/// Hard upper bound on verification steps per certificate.
pub const MAX_CERT_STEPS: usize = 4096;
/// Hard upper bound on explicit aliasing/disjointness edges per certificate.
pub const MAX_CERT_ALIAS_EDGES: usize = 1024;
/// Hard upper bound on function symbol name bytes per certificate.
pub const MAX_CERT_NAME_BYTES: usize = 4096;

const DIGEST_DOMAIN: &[u8] = b"blaze.cert.type_borrow.v1\0";

/// Interned type identifier recorded in the certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypeId(pub u32);

/// Dense local slot identifier (`0..locals.len()`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LocalId(pub u16);

/// Dense lexical region / stack-frame identifier (`0..regions.len()`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RegionId(pub u16);

/// Dense loan origin identifier (`0..MAX_CERT_LOANS`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LoanId(pub u16);

/// 64-bit partial-borrow field-view bitmask (`&self.{a, b}` / `&mut self.{c}`).
///
/// Mirrors `BlazeLir.TypeBorrowCert.FieldViewMask` (`BitVec 64`) in Lean 4.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FieldViewMask(pub u64);

impl FieldViewMask {
    /// Empty field view (`&self.{}`).
    pub const EMPTY: Self = Self(0);
    /// Whole-value field view (`&T` / `&mut T`).
    pub const ALL: Self = Self(u64::MAX);

    /// Single-field mask for `field_idx` (`0..64`), or `EMPTY` if out of range.
    #[inline]
    pub const fn field(field_idx: u8) -> Self {
        if field_idx < 64 { Self(1u64 << field_idx) } else { Self::EMPTY }
    }

    /// True iff `self` and `other` share at least one field bit.
    #[inline]
    pub const fn overlaps(self, other: Self) -> bool {
        (self.0 & other.0) != 0
    }

    /// True iff `self` and `other` share zero field bits (`(self & other) == 0`).
    #[inline]
    pub const fn is_disjoint(self, other: Self) -> bool {
        (self.0 & other.0) == 0
    }

    /// True iff every bit set in `self` is also set in `superset`.
    #[inline]
    pub const fn is_subset_of(self, superset: Self) -> bool {
        (self.0 & !superset.0) == 0
    }

    /// Bitwise union of two field views.
    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Bitwise intersection of two field views.
    #[inline]
    pub const fn intersect(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }
}

/// Ownership / linearity discipline of a local variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OwnershipKind {
    /// `Copy` type: reads and moves leave the source live.
    Copy,
    /// Affine owned non-`Copy` type: move invalidates; double-free & drop-after-move forbidden.
    Owned,
    /// `#[blaze::linear]` type: like `Owned`, and MUST be explicitly consumed (moved or dropped)
    /// before its declaring lexical region exits.
    Linear,
}

impl OwnershipKind {
    const fn code(self) -> u8 {
        match self {
            Self::Copy => 1,
            Self::Owned => 2,
            Self::Linear => 3,
        }
    }
}

/// Shared (`&`) vs exclusive mutable (`&mut`) borrow kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BorrowKind {
    Shared,
    Mut,
}

impl BorrowKind {
    const fn code(self) -> u8 {
        match self {
            Self::Shared => 1,
            Self::Mut => 2,
        }
    }

    /// Exact XOR-mutability + partial-borrow field-view conflict rule.
    ///
    /// - `Shared` + `Shared` never conflict (even on identical masks).
    /// - Any pair involving `Mut` conflicts iff their field-view masks overlap.
    /// - Disjoint field views (`mask_a.is_disjoint(mask_b)`) NEVER conflict, even `&mut` + `&mut`!
    #[inline]
    pub const fn conflicts(
        k1: Self,
        m1: FieldViewMask,
        k2: Self,
        m2: FieldViewMask,
    ) -> bool {
        let any_mut = matches!(k1, Self::Mut) || matches!(k2, Self::Mut);
        any_mut && m1.overlaps(m2)
    }
}

/// Explicit statement typing rule audited by [`CertStep::TypingCheck`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TypingRule {
    CopyRead,
    MoveValue,
    Assign,
    FieldProject,
    BorrowShared,
    BorrowMut,
    CallArg,
    ReturnValue,
    DropGlue,
}

impl TypingRule {
    const fn code(self) -> u8 {
        match self {
            Self::CopyRead => 1,
            Self::MoveValue => 2,
            Self::Assign => 3,
            Self::FieldProject => 4,
            Self::BorrowShared => 5,
            Self::BorrowMut => 6,
            Self::CallArg => 7,
            Self::ReturnValue => 8,
            Self::DropGlue => 9,
        }
    }
}

/// Lexical `region` / stack-frame declaration forming an acyclic outlives tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RegionDecl {
    /// Dense region ID (`regions[i].id == RegionId(i)`).
    pub id: RegionId,
    /// Strictly longer-lived enclosing parent region, or `None` for caller/static root.
    pub parent: Option<RegionId>,
    /// `true` iff this region belongs to the function's own stack frame or an inner lexical
    /// `region` block (references to its locals must never escape to a non-local caller region).
    pub is_local_frame: bool,
}

/// Declared local slot in the function body.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LocalDecl {
    /// Dense local ID (`locals[i].id == LocalId(i)`).
    pub id: LocalId,
    /// Static type ID of this local.
    pub ty: TypeId,
    /// `Copy`, affine `Owned`, or `#[blaze::linear]`.
    pub ownership: OwnershipKind,
    /// Lexical region / stack frame owning this local's storage.
    pub region: RegionId,
    /// `true` for initialized parameters; `false` for uninitialized stack slots.
    pub initially_live: bool,
}

/// Explicit disjointness / aliasing edge between two loans on the same owner place.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AliasEdge {
    pub loan_a: LoanId,
    pub loan_b: LoanId,
    pub owner: LocalId,
    pub kind_a: BorrowKind,
    pub mask_a: FieldViewMask,
    pub kind_b: BorrowKind,
    pub mask_b: FieldViewMask,
}

/// One linear certificate step verified in program order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CertStep {
    /// Verify statement typing rule: `local` is live and has type `expected_ty`.
    TypingCheck {
        local: LocalId,
        expected_ty: TypeId,
        rule: TypingRule,
    },
    /// Shared/copy read of `field_mask` on `local`: checks type, liveness, and no overlapping `&mut`.
    UseCopy {
        local: LocalId,
        expected_ty: TypeId,
        field_mask: FieldViewMask,
    },
    /// Move out of `local`: checks type, live state, and zero active loans; transitions non-`Copy`
    /// locals to `Moved`.
    Move {
        local: LocalId,
        expected_ty: TypeId,
    },
    /// Write / initialize `local` on `field_mask`: checks type and no overlapping active loans;
    /// full-mask writes initialize `Uninitialized`/`Moved`/`Dropped` slots (forbidding silent
    /// overwrite of a live `Linear` local).
    Write {
        local: LocalId,
        value_ty: TypeId,
        field_mask: FieldViewMask,
    },
    /// Create a borrow `loan` of `owner` (`kind`, `field_mask`) stored into `dst_ref` with lifetime
    /// `loan_region`. Enforces type match, liveness, XOR-mutability on overlapping field views,
    /// `owner.region >= loan_region`, and `loan_region >= dst_ref.region` (no lexical escape!).
    Borrow {
        loan: LoanId,
        dst_ref: LocalId,
        owner: LocalId,
        kind: BorrowKind,
        field_mask: FieldViewMask,
        loan_region: RegionId,
        ref_ty: TypeId,
    },
    /// Terminate an active `loan`.
    EndLoan {
        loan: LoanId,
    },
    /// Drop `local`: checks type, live state (rejecting `DoubleFree` and `DropAfterMove`), and
    /// rejects dropping while ANY loan is active (`DropWhileBorrowed`).
    Drop {
        local: LocalId,
        expected_ty: TypeId,
    },
    /// Return or store reference `ref_local` into `target_region` (e.g. caller return frame).
    /// Rejects if the borrowed owner's region or loan region fails to outlive `target_region`.
    ReturnRef {
        ref_local: LocalId,
        target_region: RegionId,
        expected_ty: TypeId,
    },
    /// Exit lexical `region`: rejects any still-active loan targeting a local in `region`, rejects
    /// any unconsumed `#[blaze::linear]` local in `region`, and marks locals in `region` dead.
    EndRegion {
        region: RegionId,
    },
}

/// Compact, content-addressed Proof-Carrying Type & Borrow Certificate (`BZTC01`).
#[blaze::linear]
pub struct TypeBorrowCert {
    pub magic: [u8; 6],
    pub version: u16,
    pub function_name: String,
    /// BLAKE3 digest of the compiled function's IR/body this certificate binds to.
    pub body_blake3: [u8; 32],
    pub regions: Vec<RegionDecl>,
    pub locals: Vec<LocalDecl>,
    pub steps: Vec<CertStep>,
    pub alias_edges: Vec<AliasEdge>,
    pub blake3_digest: [u8; 32],
}

impl fmt::Debug for TypeBorrowCert {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TypeBorrowCert")
            .field("magic", &self.magic)
            .field("version", &self.version)
            .field("function_name", &self.function_name.as_str())
            .field("body_blake3", &self.body_blake3)
            .field("regions", &self.regions)
            .field("locals", &self.locals)
            .field("steps", &self.steps)
            .field("alias_edges", &self.alias_edges)
            .field("blake3_digest", &self.blake3_digest)
            .finish()
    }
}

impl DropWith<Alloc<'_>> for TypeBorrowCert {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        // Pair teardown guards the remaining fields if a release unwinds.
        (
            self.function_name,
            ((self.regions, self.locals), (self.steps, self.alias_edges)),
        )
            .drop_with(alloc);
    }
}

impl TypeBorrowCert {
    /// Construct and seal a canonical `BZTC01` certificate with its exact BLAKE3 digest.
    pub fn seal(
        function_name: &str,
        regions: &[RegionDecl],
        locals: &[LocalDecl],
        steps: &[CertStep],
        alias_edges: &[AliasEdge],
    ) -> Self using alloc: Alloc<'_> {
        let body_blake3 = blaze_blake3::hash(function_name.as_bytes());
        Self::seal_for_body(function_name, body_blake3, regions, locals, steps, alias_edges)
    }

    /// Construct and seal a canonical `BZTC01` certificate bound to an explicit compiled function
    /// body digest `body_blake3`.
    pub fn seal_for_body(
        function_name: &str,
        body_blake3: [u8; 32],
        regions: &[RegionDecl],
        locals: &[LocalDecl],
        steps: &[CertStep],
        alias_edges: &[AliasEdge],
    ) -> Self using alloc: Alloc<'_> {
        let mut cert = LinearGuard::new(
            Self {
                magic: TYPE_BORROW_CERT_MAGIC,
                version: TYPE_BORROW_CERT_VERSION,
                function_name: String::from_str(function_name),
                body_blake3,
                regions: Vec::new(),
                locals: Vec::new(),
                steps: Vec::new(),
                alias_edges: Vec::new(),
                blake3_digest: [0u8; 32],
            },
            |cert| cert.drop_with(alloc),
        );
        cert.regions.extend_from_slice(regions);
        cert.locals.extend_from_slice(locals);
        cert.steps.extend_from_slice(steps);
        cert.alias_edges.extend_from_slice(alias_edges);
        cert.blake3_digest = compute_type_borrow_cert_digest(&cert);
        LinearGuard::dismiss(cert)
    }
}

/// Proof token minted ONLY by [`verify_type_borrow_cert`] after BLAKE3 digest, region-tree,
/// typing, move/drop liveness, and field-view aliasing verification all succeed.
///
/// Private fields prevent forging outside this module.
#[derive(Clone, Copy, Debug, Eq)]
pub struct CertProofToken {
    digest: [u8; 32],
    body_blake3: [u8; 32],
    verified_steps: u32,
    verified_loans: u32,
    verified_locals: u16,
    verified_regions: u16,
}

impl PartialEq for CertProofToken {
    fn eq(&self, other: &Self) -> bool {
        // Check both bindings in full even when the certificate digest differs.
        crate::pcc::digests_equal_ct(&self.digest, &other.digest)
            & crate::pcc::digests_equal_ct(&self.body_blake3, &other.body_blake3)
            & (self.verified_steps == other.verified_steps)
            & (self.verified_loans == other.verified_loans)
            & (self.verified_locals == other.verified_locals)
            & (self.verified_regions == other.verified_regions)
    }
}

impl CertProofToken {
    /// Content-addressed BLAKE3 digest of the verified certificate.
    pub const fn digest(&self) -> [u8; 32] {
        self.digest
    }

    /// BLAKE3 digest of the compiled function body bound to this proof token.
    pub const fn body_blake3(&self) -> [u8; 32] {
        self.body_blake3
    }

    /// Number of certificate steps independently checked.
    pub const fn verified_steps(&self) -> u32 {
        self.verified_steps
    }

    /// Number of borrow loans checked for aliasing and lifetime soundness.
    pub const fn verified_loans(&self) -> u32 {
        self.verified_loans
    }

    /// Number of declared locals checked.
    pub const fn verified_locals(&self) -> u16 {
        self.verified_locals
    }

    /// Number of lexical regions checked.
    pub const fn verified_regions(&self) -> u16 {
        self.verified_regions
    }
}

/// Typed verification failure naming the exact violated soundness invariant and step index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CertViolation {
    /// Magic bytes did not equal `BZTC01`.
    BadMagic { found: [u8; 6] },
    /// Unsupported certificate schema version.
    UnsupportedVersion { found: u16 },
    /// Stored BLAKE3 digest does not match the canonical recomputed digest (tampered cert).
    DigestMismatch,
    /// Table exceeded static DoS / verifier bounds.
    LimitExceeded { table: &'static str, len: usize, max: usize },
    /// Region table is non-dense, references an out-of-bounds parent, contains a cycle, or nests a
    /// non-local region inside a local stack frame.
    MalformedRegionTree { region: RegionId },
    /// Local table is non-dense or references an out-of-bounds region.
    MalformedLocalTable { local: LocalId },
    /// Step references an out-of-bounds local, region, or loan ID.
    OutOfBoundsId { step: u32 },
    /// No simultaneous active loans matched the declared edge.
    UnwitnessedAliasEdge { edge: u32 },
    /// A lexical region was exited twice or used as a destination after exit.
    InactiveRegion { step: u32, region: RegionId },
    /// Statement or operation expected `expected`, but `local` has declared type `actual`.
    TypeMismatch { step: u32, local: LocalId, expected: TypeId, actual: TypeId },
    /// Read, borrow, or typing check on a local after it was moved.
    UseAfterMove { step: u32, local: LocalId },
    /// Second move out of an already-moved non-`Copy` / `#[blaze::linear]` local.
    DoubleMove { step: u32, local: LocalId },
    /// Use or move of a local after it was dropped.
    UseAfterDrop { step: u32, local: LocalId },
    /// Use or move of an uninitialized local.
    UseOfUninitialized { step: u32, local: LocalId },
    /// Access to a local whose declaring lexical region has already exited.
    UseAfterRegionExit { step: u32, local: LocalId },
    /// Use of a reference local whose underlying borrow loan has already ended (dangling ref!).
    UseOfExpiredRef { step: u32, local: LocalId, expired_loan: LoanId },
    /// Double-free: dropping a local that was already dropped.
    DoubleFree { step: u32, local: LocalId },
    /// Dropping a local after ownership was already moved out.
    DropAfterMove { step: u32, local: LocalId },
    /// Dropping an uninitialized local.
    DropOfUninitialized { step: u32, local: LocalId },
    /// Dropping a local while at least one borrow loan is still active on it!
    DropWhileBorrowed { step: u32, local: LocalId, active_loan: LoanId },
    /// Moving a local while at least one borrow loan is still active on it.
    MoveWhileBorrowed { step: u32, local: LocalId, active_loan: LoanId },
    /// Overlapping `&mut` / `&` or `&mut` / `&mut` borrow conflict on the same owner place.
    AliasingConflict {
        step: u32,
        owner: LocalId,
        existing_loan: Option<LoanId>,
        new_loan: Option<LoanId>,
        overlap_mask: FieldViewMask,
    },
    /// Borrow loan ID is already active.
    DuplicateLoan { step: u32, loan: LoanId },
    /// Attempted to end a loan that is not currently active.
    UnknownOrInactiveLoan { step: u32, loan: LoanId },
    /// Loan region outlives the borrowed owner's lexical region (dangling loan).
    DanglingLoan { step: u32, loan: LoanId, owner_region: RegionId, loan_region: RegionId },
    /// Reference stored into or returned to `target_region` that outlives its source region
    /// (escaping a lexical `region` or local stack frame!).
    ReferenceEscapesRegion {
        step: u32,
        ref_local: LocalId,
        source_region: RegionId,
        target_region: RegionId,
    },
    /// Lexical region exited while a loan targeting a local inside that region was still active.
    DanglingLoanAtRegionExit { step: u32, region: RegionId, active_loan: LoanId },
    /// A `#[blaze::linear]` local was overwritten or reached region/function exit without being
    /// consumed (moved or dropped).
    UnconsumedLinearLocal { step: u32, local: LocalId },
}

impl fmt::Display for CertViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::BadMagic { .. } => f.write_str("BZTC01 certificate has invalid magic header"),
            Self::UnsupportedVersion { found } => {
                write!(f, "BZTC01 certificate version {found} is unsupported")
            }
            Self::DigestMismatch => {
                f.write_str("BZTC01 certificate BLAKE3 digest mismatch (tampered certificate)")
            }
            Self::LimitExceeded { table, len, max } => {
                write!(f, "BZTC01 certificate `{table}` len {len} exceeds max {max}")
            }
            Self::MalformedRegionTree { region } => {
                write!(f, "BZTC01 malformed lexical region tree at region {}", region.0)
            }
            Self::MalformedLocalTable { local } => {
                write!(f, "BZTC01 malformed local declaration table at local {}", local.0)
            }
            Self::OutOfBoundsId { step } => {
                write!(f, "BZTC01 out-of-bounds id at step {step}")
            }
            Self::UnwitnessedAliasEdge { edge } => {
                write!(f, "BZTC01 alias edge {edge} has no matching concurrent loans")
            }
            Self::InactiveRegion { step, region } => {
                write!(f, "BZTC01 inactive region {} at step {step}", region.0)
            }
            Self::TypeMismatch { step, local, expected, actual } => write!(
                f,
                "BZTC01 type mismatch at step {step} for local {}: expected ty {}, got ty {}",
                local.0, expected.0, actual.0
            ),
            Self::UseAfterMove { step, local } => {
                write!(f, "BZTC01 use-after-move at step {step} for local {}", local.0)
            }
            Self::DoubleMove { step, local } => {
                write!(f, "BZTC01 double-move at step {step} for local {}", local.0)
            }
            Self::UseAfterDrop { step, local } => {
                write!(f, "BZTC01 use-after-drop at step {step} for local {}", local.0)
            }
            Self::UseOfUninitialized { step, local } => {
                write!(f, "BZTC01 use of uninitialized local {} at step {step}", local.0)
            }
            Self::UseAfterRegionExit { step, local } => {
                write!(f, "BZTC01 use of local {} after region exit at step {step}", local.0)
            }
            Self::UseOfExpiredRef { step, local, expired_loan } => write!(
                f,
                "BZTC01 use of expired reference in local {} at step {step} after loan {} ended",
                local.0, expired_loan.0
            ),
            Self::DoubleFree { step, local } => {
                write!(f, "BZTC01 double-free at step {step} for local {}", local.0)
            }
            Self::DropAfterMove { step, local } => {
                write!(f, "BZTC01 drop-after-move at step {step} for local {}", local.0)
            }
            Self::DropOfUninitialized { step, local } => {
                write!(f, "BZTC01 drop of uninitialized local {} at step {step}", local.0)
            }
            Self::DropWhileBorrowed { step, local, active_loan } => write!(
                f,
                "BZTC01 drop of local {} at step {step} while loan {} is still active",
                local.0, active_loan.0
            ),
            Self::MoveWhileBorrowed { step, local, active_loan } => write!(
                f,
                "BZTC01 move of local {} at step {step} while loan {} is still active",
                local.0, active_loan.0
            ),
            Self::AliasingConflict { step, owner, overlap_mask, .. } => write!(
                f,
                "BZTC01 overlapping mutable borrow conflict at step {step} on local {} (mask 0x{:x})",
                owner.0, overlap_mask.0
            ),
            Self::DuplicateLoan { step, loan } => {
                write!(f, "BZTC01 duplicate active loan {} at step {step}", loan.0)
            }
            Self::UnknownOrInactiveLoan { step, loan } => {
                write!(f, "BZTC01 end of unknown or inactive loan {} at step {step}", loan.0)
            }
            Self::DanglingLoan { step, loan, owner_region, loan_region } => write!(
                f,
                "BZTC01 dangling loan {} at step {step}: owner region {} does not outlive loan region {}",
                loan.0, owner_region.0, loan_region.0
            ),
            Self::ReferenceEscapesRegion { step, ref_local, source_region, target_region } => write!(
                f,
                "BZTC01 reference in local {} escapes lexical region {} into region {} at step {step}",
                ref_local.0, source_region.0, target_region.0
            ),
            Self::DanglingLoanAtRegionExit { step, region, active_loan } => write!(
                f,
                "BZTC01 region {} exited at step {step} with dangling active loan {}",
                region.0, active_loan.0
            ),
            Self::UnconsumedLinearLocal { step, local } => {
                write!(f, "BZTC01 unconsumed #[blaze::linear] local {} at step {step}", local.0)
            }
        }
    }
}

/// Compute the canonical 32-byte BLAKE3 digest covering every field of `cert` (except
/// `cert.blake3_digest` itself).
pub fn compute_type_borrow_cert_digest(cert: &TypeBorrowCert) -> [u8; 32] {
    let mut h = blaze_blake3::Hasher::new();
    h.update(DIGEST_DOMAIN);
    h.update(&cert.magic);
    h.update(&cert.version.to_le_bytes());

    let name_bytes = cert.function_name.as_bytes();
    h.update(&name_bytes.len().widen_to::<u64>().to_le_bytes());
    h.update(name_bytes);
    h.update(&cert.body_blake3);

    h.update(&cert.regions.len().widen_to::<u64>().to_le_bytes());
    for r in cert.regions.iter() {
        h.update(&r.id.0.to_le_bytes());
        match r.parent {
            Some(p) => {
                h.update(&[1]);
                h.update(&p.0.to_le_bytes());
            }
            None => {
                h.update(&[0, 0, 0]);
            }
        }
        h.update(&[u8::from(r.is_local_frame)]);
    }

    h.update(&cert.locals.len().widen_to::<u64>().to_le_bytes());
    for l in cert.locals.iter() {
        h.update(&l.id.0.to_le_bytes());
        h.update(&l.ty.0.to_le_bytes());
        h.update(&[l.ownership.code()]);
        h.update(&l.region.0.to_le_bytes());
        h.update(&[u8::from(l.initially_live)]);
    }

    h.update(&cert.steps.len().widen_to::<u64>().to_le_bytes());
    for s in cert.steps.iter() {
        hash_step(&mut h, *s);
    }

    h.update(&cert.alias_edges.len().widen_to::<u64>().to_le_bytes());
    for e in cert.alias_edges.iter() {
        h.update(&e.loan_a.0.to_le_bytes());
        h.update(&e.loan_b.0.to_le_bytes());
        h.update(&e.owner.0.to_le_bytes());
        h.update(&[e.kind_a.code()]);
        h.update(&e.mask_a.0.to_le_bytes());
        h.update(&[e.kind_b.code()]);
        h.update(&e.mask_b.0.to_le_bytes());
    }

    h.finalize()
}

fn hash_step(h: &mut blaze_blake3::Hasher, step: CertStep) {
    match step {
        CertStep::TypingCheck { local, expected_ty, rule } => {
            h.update(&[1, rule.code()]);
            h.update(&local.0.to_le_bytes());
            h.update(&expected_ty.0.to_le_bytes());
        }
        CertStep::UseCopy { local, expected_ty, field_mask } => {
            h.update(&[2]);
            h.update(&local.0.to_le_bytes());
            h.update(&expected_ty.0.to_le_bytes());
            h.update(&field_mask.0.to_le_bytes());
        }
        CertStep::Move { local, expected_ty } => {
            h.update(&[3]);
            h.update(&local.0.to_le_bytes());
            h.update(&expected_ty.0.to_le_bytes());
        }
        CertStep::Write { local, value_ty, field_mask } => {
            h.update(&[4]);
            h.update(&local.0.to_le_bytes());
            h.update(&value_ty.0.to_le_bytes());
            h.update(&field_mask.0.to_le_bytes());
        }
        CertStep::Borrow { loan, dst_ref, owner, kind, field_mask, loan_region, ref_ty } => {
            h.update(&[5, kind.code()]);
            h.update(&loan.0.to_le_bytes());
            h.update(&dst_ref.0.to_le_bytes());
            h.update(&owner.0.to_le_bytes());
            h.update(&field_mask.0.to_le_bytes());
            h.update(&loan_region.0.to_le_bytes());
            h.update(&ref_ty.0.to_le_bytes());
        }
        CertStep::EndLoan { loan } => {
            h.update(&[6]);
            h.update(&loan.0.to_le_bytes());
        }
        CertStep::Drop { local, expected_ty } => {
            h.update(&[7]);
            h.update(&local.0.to_le_bytes());
            h.update(&expected_ty.0.to_le_bytes());
        }
        CertStep::ReturnRef { ref_local, target_region, expected_ty } => {
            h.update(&[8]);
            h.update(&ref_local.0.to_le_bytes());
            h.update(&target_region.0.to_le_bytes());
            h.update(&expected_ty.0.to_le_bytes());
        }
        CertStep::EndRegion { region } => {
            h.update(&[9]);
            h.update(&region.0.to_le_bytes());
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LocalState {
    Uninitialized,
    Live,
    Moved,
    Dropped,
    ExpiredRef(LoanId),
    OutOfScope,
}

#[derive(Clone, Copy)]
struct LocalSlot {
    state: LocalState,
    held_loan: Option<LoanId>,
}

#[derive(Clone, Copy)]
struct ActiveLoan {
    active: bool,
    owner: LocalId,
    owner_region: RegionId,
    loan_region: RegionId,
    kind: BorrowKind,
    field_mask: FieldViewMask,
}

impl ActiveLoan {
    const INACTIVE: Self = Self {
        active: false,
        owner: LocalId(0),
        owner_region: RegionId(0),
        loan_region: RegionId(0),
        kind: BorrowKind::Shared,
        field_mask: FieldViewMask::EMPTY,
    };
}

/// True iff `outer` outlives `inner` (`outer >= inner`) in the validated region tree.
fn region_outlives(regions: &[RegionDecl], outer: RegionId, inner: RegionId) -> bool {
    let mut cur = inner;
    let mut hops = 0usize;
    while hops <= regions.len() {
        if cur == outer {
            return true;
        }
        let Some(decl) = regions.get(usize::from(cur.0)) else {
            return false;
        };
        match decl.parent {
            Some(p) => cur = p,
            None => return false,
        }
        hops += 1;
    }
    false
}

/// Independently verify a [`TypeBorrowCert`] from scratch (zero search, zero heap allocation).
///
/// Returns a non-forgeable [`CertProofToken`] on success, or a typed [`CertViolation`] pinpointing
/// the exact violated invariant and step.
pub fn verify_type_borrow_cert(cert: &TypeBorrowCert) -> Result<CertProofToken, CertViolation> {
    if cert.magic != TYPE_BORROW_CERT_MAGIC {
        return Err(CertViolation::BadMagic { found: cert.magic });
    }
    if cert.version != TYPE_BORROW_CERT_VERSION {
        return Err(CertViolation::UnsupportedVersion { found: cert.version });
    }

    // Enforce static DoS / work bounds BEFORE hashing untrusted certificate tables.
    if cert.function_name.len() > MAX_CERT_NAME_BYTES {
        return Err(CertViolation::LimitExceeded {
            table: "function_name",
            len: cert.function_name.len(),
            max: MAX_CERT_NAME_BYTES,
        });
    }
    if cert.regions.len() > MAX_CERT_REGIONS {
        return Err(CertViolation::LimitExceeded {
            table: "regions",
            len: cert.regions.len(),
            max: MAX_CERT_REGIONS,
        });
    }
    if cert.locals.len() > MAX_CERT_LOCALS {
        return Err(CertViolation::LimitExceeded {
            table: "locals",
            len: cert.locals.len(),
            max: MAX_CERT_LOCALS,
        });
    }
    if cert.steps.len() > MAX_CERT_STEPS {
        return Err(CertViolation::LimitExceeded {
            table: "steps",
            len: cert.steps.len(),
            max: MAX_CERT_STEPS,
        });
    }
    if cert.alias_edges.len() > MAX_CERT_ALIAS_EDGES {
        return Err(CertViolation::LimitExceeded {
            table: "alias_edges",
            len: cert.alias_edges.len(),
            max: MAX_CERT_ALIAS_EDGES,
        });
    }

    let expected_digest = compute_type_borrow_cert_digest(cert);
    if !crate::pcc::digests_equal_ct(&expected_digest, &cert.blake3_digest) {
        return Err(CertViolation::DigestMismatch);
    }

    let regions = cert.regions.as_slice();
    let locals = cert.locals.as_slice();

    // 1. Validate region tree: dense IDs, valid parent links, strictly acyclic, and a non-local
    //    caller/static region can never be nested inside a local stack frame.
    for (idx, r) in regions.iter().enumerate() {
        if usize::from(r.id.0) != idx {
            return Err(CertViolation::MalformedRegionTree { region: r.id });
        }
        if let Some(p) = r.parent {
            let Some(parent_decl) = regions.get(usize::from(p.0)) else {
                return Err(CertViolation::MalformedRegionTree { region: r.id });
            };
            if !r.is_local_frame && parent_decl.is_local_frame {
                return Err(CertViolation::MalformedRegionTree { region: r.id });
            }
        }
    }
    for r in regions.iter() {
        let mut cur = r.parent;
        let mut hops = 0usize;
        while let Some(p) = cur {
            if p == r.id || hops >= regions.len() {
                return Err(CertViolation::MalformedRegionTree { region: r.id });
            }
            cur = regions
                .get(usize::from(p.0))
                .ok_or(CertViolation::MalformedRegionTree { region: r.id })?
                .parent;
            hops += 1;
        }
    }

    // 2. Validate local table & initialize liveness state.
    let mut slots = [LocalSlot {
        state: LocalState::Uninitialized,
        held_loan: None,
    }; MAX_CERT_LOCALS];
    for (idx, (l, slot)) in locals.iter().zip(slots.iter_mut()).enumerate() {
        if usize::from(l.id.0) != idx || usize::from(l.region.0) >= regions.len() {
            return Err(CertViolation::MalformedLocalTable { local: l.id });
        }
        if l.initially_live {
            slot.state = LocalState::Live;
        }
    }

    // 3. Validate explicit disjointness / aliasing edges declared in the certificate.
    for (edge_idx, edge) in cert.alias_edges.iter().enumerate() {
        let step_tag = edge_idx.narrow_or_stop::<u32>();
        if usize::from(edge.owner.0) >= locals.len()
            || usize::from(edge.loan_a.0) >= MAX_CERT_LOANS
            || usize::from(edge.loan_b.0) >= MAX_CERT_LOANS
            || edge.loan_a == edge.loan_b
        {
            return Err(CertViolation::OutOfBoundsId { step: step_tag });
        }
        if BorrowKind::conflicts(edge.kind_a, edge.mask_a, edge.kind_b, edge.mask_b) {
            return Err(CertViolation::AliasingConflict {
                step: step_tag,
                owner: edge.owner,
                existing_loan: Some(edge.loan_a),
                new_loan: Some(edge.loan_b),
                overlap_mask: edge.mask_a.intersect(edge.mask_b),
            });
        }
    }

    // 4. Linearly verify every step in program order.
    let mut loans = [ActiveLoan::INACTIVE; MAX_CERT_LOANS];
    let mut witnessed = [false; MAX_CERT_ALIAS_EDGES];
    let mut exited = [false; MAX_CERT_REGIONS];
    let mut verified_loans: u32 = 0;

    for (step_idx, &step) in cert.steps.iter().enumerate() {
        let step_u32 = step_idx.narrow_or_stop::<u32>();
        let bad_id = CertViolation::OutOfBoundsId { step: step_u32 };
        match step {
            CertStep::TypingCheck { local, expected_ty, rule } => {
                let decl = get_local(locals, local, step_u32)?;
                check_type(decl, expected_ty, step_u32)?;
                let slot = slots.get(usize::from(local.0)).ok_or(bad_id)?;
                require_live(slot.state, local, step_u32)?;
                match rule {
                    TypingRule::CopyRead | TypingRule::BorrowShared => {
                        if let Some((loan_id, overlap)) =
                            find_conflicting_loan(&loans, local, BorrowKind::Shared, FieldViewMask::ALL)
                        {
                            return Err(CertViolation::AliasingConflict {
                                step: step_u32,
                                owner: local,
                                existing_loan: Some(loan_id),
                                new_loan: None,
                                overlap_mask: overlap,
                            });
                        }
                    }
                    TypingRule::Assign | TypingRule::BorrowMut => {
                        if let Some((loan_id, overlap)) =
                            find_conflicting_loan(&loans, local, BorrowKind::Mut, FieldViewMask::ALL)
                        {
                            return Err(CertViolation::AliasingConflict {
                                step: step_u32,
                                owner: local,
                                existing_loan: Some(loan_id),
                                new_loan: None,
                                overlap_mask: overlap,
                            });
                        }
                    }
                    TypingRule::MoveValue => {
                        if let Some(active_loan) = find_any_loan_on(&loans, local) {
                            return Err(CertViolation::MoveWhileBorrowed {
                                step: step_u32,
                                local,
                                active_loan,
                            });
                        }
                    }
                    TypingRule::DropGlue => {
                        if let Some(active_loan) = find_any_loan_on(&loans, local) {
                            return Err(CertViolation::DropWhileBorrowed {
                                step: step_u32,
                                local,
                                active_loan,
                            });
                        }
                    }
                    TypingRule::FieldProject
                    | TypingRule::CallArg
                    | TypingRule::ReturnValue => {}
                }
            }
            CertStep::UseCopy { local, expected_ty, field_mask } => {
                let decl = get_local(locals, local, step_u32)?;
                check_type(decl, expected_ty, step_u32)?;
                let slot = slots.get(usize::from(local.0)).ok_or(bad_id)?;
                require_live(slot.state, local, step_u32)?;
                // Reading a local while an overlapping `&mut` loan is active is an aliasing bug.
                if let Some((loan_id, overlap)) =
                    find_conflicting_loan(&loans, local, BorrowKind::Shared, field_mask)
                {
                    return Err(CertViolation::AliasingConflict {
                        step: step_u32,
                        owner: local,
                        existing_loan: Some(loan_id),
                        new_loan: None,
                        overlap_mask: overlap,
                    });
                }
            }
            CertStep::Move { local, expected_ty } => {
                let decl = get_local(locals, local, step_u32)?;
                check_type(decl, expected_ty, step_u32)?;
                let slot = slots.get_mut(usize::from(local.0)).ok_or(bad_id)?;
                match slot.state {
                    LocalState::Live => {}
                    LocalState::Moved => {
                        return Err(CertViolation::DoubleMove { step: step_u32, local });
                    }
                    LocalState::Dropped => {
                        return Err(CertViolation::UseAfterDrop { step: step_u32, local });
                    }
                    LocalState::Uninitialized => {
                        return Err(CertViolation::UseOfUninitialized { step: step_u32, local });
                    }
                    LocalState::ExpiredRef(expired_loan) => {
                        return Err(CertViolation::UseOfExpiredRef {
                            step: step_u32,
                            local,
                            expired_loan,
                        });
                    }
                    LocalState::OutOfScope => {
                        return Err(CertViolation::UseAfterRegionExit { step: step_u32, local });
                    }
                }
                if let Some(active_loan) = find_any_loan_on(&loans, local) {
                    return Err(CertViolation::MoveWhileBorrowed {
                        step: step_u32,
                        local,
                        active_loan,
                    });
                }
                if decl.ownership != OwnershipKind::Copy {
                    slot.state = LocalState::Moved;
                    slot.held_loan = None;
                }
            }
            CertStep::Write { local, value_ty, field_mask } => {
                let decl = get_local(locals, local, step_u32)?;
                check_type(decl, value_ty, step_u32)?;
                let slot = slots.get_mut(usize::from(local.0)).ok_or(bad_id)?;
                if slot.state == LocalState::OutOfScope {
                    return Err(CertViolation::UseAfterRegionExit { step: step_u32, local });
                }
                if let Some((loan_id, overlap)) =
                    find_conflicting_loan(&loans, local, BorrowKind::Mut, field_mask)
                {
                    return Err(CertViolation::AliasingConflict {
                        step: step_u32,
                        owner: local,
                        existing_loan: Some(loan_id),
                        new_loan: None,
                        overlap_mask: overlap,
                    });
                }
                if field_mask == FieldViewMask::ALL {
                    if decl.ownership == OwnershipKind::Linear
                        && slot.state == LocalState::Live
                    {
                        return Err(CertViolation::UnconsumedLinearLocal { step: step_u32, local });
                    }
                    slot.state = LocalState::Live;
                    slot.held_loan = None;
                } else {
                    require_live(slot.state, local, step_u32)?;
                }
            }
            CertStep::Borrow {
                loan,
                dst_ref,
                owner,
                kind,
                field_mask,
                loan_region,
                ref_ty,
            } => {
                let loan_idx = usize::from(loan.0);
                if loan_idx >= MAX_CERT_LOANS || usize::from(loan_region.0) >= regions.len() {
                    return Err(CertViolation::OutOfBoundsId { step: step_u32 });
                }
                let dst_decl = get_local(locals, dst_ref, step_u32)?;
                let owner_decl = get_local(locals, owner, step_u32)?;
                check_type(dst_decl, ref_ty, step_u32)?;

                let dst_idx = usize::from(dst_ref.0);
                let owner_idx = usize::from(owner.0);
                if dst_ref == owner {
                    return Err(CertViolation::AliasingConflict {
                        step: step_u32,
                        owner,
                        existing_loan: None,
                        new_loan: Some(loan),
                        overlap_mask: field_mask,
                    });
                }
                let owner_state = slots.get(owner_idx).ok_or(bad_id)?.state;
                let slot = slots.get_mut(dst_idx).ok_or(bad_id)?;
                if slot.state == LocalState::OutOfScope {
                    return Err(CertViolation::UseAfterRegionExit {
                        step: step_u32,
                        local: dst_ref,
                    });
                }
                if dst_decl.ownership == OwnershipKind::Linear
                    && slot.state == LocalState::Live
                {
                    return Err(CertViolation::UnconsumedLinearLocal {
                        step: step_u32,
                        local: dst_ref,
                    });
                }
                if let Some((existing_loan, overlap)) =
                    find_conflicting_loan(&loans, dst_ref, BorrowKind::Mut, FieldViewMask::ALL)
                {
                    return Err(CertViolation::AliasingConflict {
                        step: step_u32,
                        owner: dst_ref,
                        existing_loan: Some(existing_loan),
                        new_loan: Some(loan),
                        overlap_mask: overlap,
                    });
                }
                require_live(owner_state, owner, step_u32)?;
                if loans.get(loan_idx).ok_or(bad_id)?.active {
                    return Err(CertViolation::DuplicateLoan { step: step_u32, loan });
                }

                // Region check 1: owner's lexical region must outlive loan_region.
                if !region_outlives(regions, owner_decl.region, loan_region) {
                    return Err(CertViolation::DanglingLoan {
                        step: step_u32,
                        loan,
                        owner_region: owner_decl.region,
                        loan_region,
                    });
                }
                // Region check 2: loan_region must outlive dst_ref's lexical region so a reference
                // stored in an outer region cannot capture an inner-region local.
                if !region_outlives(regions, loan_region, dst_decl.region) {
                    return Err(CertViolation::ReferenceEscapesRegion {
                        step: step_u32,
                        ref_local: dst_ref,
                        source_region: loan_region,
                        target_region: dst_decl.region,
                    });
                }

                // Aliasing check: disjoint field-view masks pass; overlapping Mut conflicts fail.
                if let Some((existing_loan, overlap)) =
                    find_conflicting_loan(&loans, owner, kind, field_mask)
                {
                    return Err(CertViolation::AliasingConflict {
                        step: step_u32,
                        owner,
                        existing_loan: Some(existing_loan),
                        new_loan: Some(loan),
                        overlap_mask: overlap,
                    });
                }

                *loans.get_mut(loan_idx).ok_or(bad_id)? = ActiveLoan {
                    active: true,
                    owner,
                    owner_region: owner_decl.region,
                    loan_region,
                    kind,
                    field_mask,
                };
                // A nonconflicting pair of masks alone says nothing about the actual loans.
                // Witness the edge when the second of its two loans becomes active.
                for (edge, seen) in cert.alias_edges.iter().zip(witnessed.iter_mut()) {
                    if loan == edge.loan_a || loan == edge.loan_b {
                        let a = loans.get(usize::from(edge.loan_a.0)).ok_or(bad_id)?;
                        let b = loans.get(usize::from(edge.loan_b.0)).ok_or(bad_id)?;
                        *seen |= a.active && b.active
                            && a.owner == edge.owner && b.owner == edge.owner
                            && a.kind == edge.kind_a && b.kind == edge.kind_b
                            && a.field_mask == edge.mask_a && b.field_mask == edge.mask_b;
                    }
                }
                slot.state = LocalState::Live;
                slot.held_loan = Some(loan);
                verified_loans = verified_loans.saturating_add(1);
            }
            CertStep::EndLoan { loan } => {
                let loan_idx = usize::from(loan.0);
                if !loans.get(loan_idx).ok_or(bad_id)?.active {
                    return Err(CertViolation::UnknownOrInactiveLoan { step: step_u32, loan });
                }
                for (decl, slot) in locals.iter().zip(slots.iter_mut()) {
                    if slot.held_loan == Some(loan) {
                        let local = decl.id;
                        if let Some(active_loan) = find_any_loan_on(&loans, local) {
                            return Err(CertViolation::DropWhileBorrowed {
                                step: step_u32,
                                local,
                                active_loan,
                            });
                        }
                        if decl.ownership == OwnershipKind::Linear {
                            return Err(CertViolation::UnconsumedLinearLocal { step: step_u32, local });
                        }
                        slot.held_loan = None;
                        if slot.state == LocalState::Live {
                            slot.state = LocalState::ExpiredRef(loan);
                        }
                    }
                }
                loans.get_mut(loan_idx).ok_or(bad_id)?.active = false;
            }
            CertStep::Drop { local, expected_ty } => {
                let decl = get_local(locals, local, step_u32)?;
                check_type(decl, expected_ty, step_u32)?;
                let slot = slots.get_mut(usize::from(local.0)).ok_or(bad_id)?;
                match slot.state {
                    LocalState::Live => {}
                    LocalState::Dropped => {
                        return Err(CertViolation::DoubleFree { step: step_u32, local });
                    }
                    LocalState::Moved => {
                        return Err(CertViolation::DropAfterMove { step: step_u32, local });
                    }
                    LocalState::Uninitialized | LocalState::ExpiredRef(_) => {
                        return Err(CertViolation::DropOfUninitialized { step: step_u32, local });
                    }
                    LocalState::OutOfScope => {
                        return Err(CertViolation::UseAfterRegionExit { step: step_u32, local });
                    }
                }
                if let Some(active_loan) = find_any_loan_on(&loans, local) {
                    return Err(CertViolation::DropWhileBorrowed {
                        step: step_u32,
                        local,
                        active_loan,
                    });
                }
                slot.state = LocalState::Dropped;
                slot.held_loan = None;
            }
            CertStep::ReturnRef { ref_local, target_region, expected_ty } => {
                if usize::from(target_region.0) >= regions.len() {
                    return Err(CertViolation::OutOfBoundsId { step: step_u32 });
                }
                if *exited.get(usize::from(target_region.0)).ok_or(bad_id)? {
                    return Err(CertViolation::InactiveRegion { step: step_u32, region: target_region });
                }
                let decl = get_local(locals, ref_local, step_u32)?;
                check_type(decl, expected_ty, step_u32)?;
                let slot = slots.get(usize::from(ref_local.0)).ok_or(bad_id)?;
                require_live(slot.state, ref_local, step_u32)?;
                if let Some(loan_id) = slot.held_loan {
                    let loan = loans.get(usize::from(loan_id.0)).ok_or(bad_id)?;
                    if !loan.active {
                        return Err(CertViolation::UnknownOrInactiveLoan {
                            step: step_u32,
                            loan: loan_id,
                        });
                    }
                    if !region_outlives(regions, loan.owner_region, target_region) {
                        return Err(CertViolation::ReferenceEscapesRegion {
                            step: step_u32,
                            ref_local,
                            source_region: loan.owner_region,
                            target_region,
                        });
                    }
                    if !region_outlives(regions, loan.loan_region, target_region) {
                        return Err(CertViolation::ReferenceEscapesRegion {
                            step: step_u32,
                            ref_local,
                            source_region: loan.loan_region,
                            target_region,
                        });
                    }
                } else if !region_outlives(regions, decl.region, target_region) {
                    return Err(CertViolation::ReferenceEscapesRegion {
                        step: step_u32,
                        ref_local,
                        source_region: decl.region,
                        target_region,
                    });
                }
            }
            CertStep::EndRegion { region } => {
                if usize::from(region.0) >= regions.len() {
                    return Err(CertViolation::OutOfBoundsId { step: step_u32 });
                }
                if *exited.get(usize::from(region.0)).ok_or(bad_id)? {
                    return Err(CertViolation::InactiveRegion { step: step_u32, region });
                }
                for (r, done) in regions.iter().zip(exited.iter_mut()) {
                    if region_outlives(regions, region, r.id) {
                        *done = true;
                    }
                }
                // A loan may expire before its owner, including a loan on caller storage.
                for (loan_idx, loan) in loans.iter().enumerate() {
                    if loan.active && *exited.get(usize::from(loan.loan_region.0)).ok_or(bad_id)? {
                        return Err(CertViolation::DanglingLoanAtRegionExit {
                            step: step_u32,
                            region,
                            active_loan: LoanId(loan_idx.narrow_or_stop::<u16>()),
                        });
                    }
                }
                // Check linear consumption and kill all locals in `region` (and sub-regions).
                for (l, slot) in locals.iter().zip(slots.iter_mut()) {
                    if *exited.get(usize::from(l.region.0)).ok_or(bad_id)? {
                        if l.ownership == OwnershipKind::Linear
                            && slot.state == LocalState::Live
                        {
                            return Err(CertViolation::UnconsumedLinearLocal {
                                step: step_u32,
                                local: l.id,
                            });
                        }
                        slot.state = LocalState::OutOfScope;
                        slot.held_loan = None;
                    }
                }
            }
        }
    }

    for (i, &seen) in witnessed.iter().take(cert.alias_edges.len()).enumerate() {
        if !seen {
            return Err(CertViolation::UnwitnessedAliasEdge { edge: i.narrow_or_stop::<u32>() });
        }
    }

    // 5. End-of-function audit: no active loan scoped to a local stack frame and no unconsumed local
    //    `#[blaze::linear]` binding may survive function exit.
    let end_step = cert.steps.len().narrow_or_stop::<u32>();
    let bad_region = CertViolation::OutOfBoundsId { step: end_step };
    for (loan_idx, loan) in loans.iter().enumerate() {
        if loan.active && regions.get(usize::from(loan.loan_region.0)).ok_or(bad_region)?.is_local_frame {
            return Err(CertViolation::DanglingLoanAtRegionExit {
                step: end_step,
                region: loan.loan_region,
                active_loan: LoanId(loan_idx.narrow_or_stop::<u16>()),
            });
        }
    }
    for (l, slot) in locals.iter().zip(slots.iter()) {
        if l.ownership == OwnershipKind::Linear
            && regions.get(usize::from(l.region.0)).ok_or(bad_region)?.is_local_frame
            && slot.state == LocalState::Live
        {
            return Err(CertViolation::UnconsumedLinearLocal { step: end_step, local: l.id });
        }
    }

    Ok(CertProofToken {
        digest: cert.blake3_digest,
        body_blake3: cert.body_blake3,
        verified_steps: end_step,
        verified_loans,
        verified_locals: locals.len().narrow_or_stop::<u16>(),
        verified_regions: regions.len().narrow_or_stop::<u16>(),
    })
}

#[inline]
fn get_local(locals: &[LocalDecl], id: LocalId, step: u32) -> Result<&LocalDecl, CertViolation> {
    locals.get(usize::from(id.0)).ok_or(CertViolation::OutOfBoundsId { step })
}

#[inline]
fn check_type(decl: &LocalDecl, expected: TypeId, step: u32) -> Result<(), CertViolation> {
    if decl.ty != expected {
        return Err(CertViolation::TypeMismatch {
            step,
            local: decl.id,
            expected,
            actual: decl.ty,
        });
    }
    Ok(())
}

#[inline]
fn require_live(state: LocalState, local: LocalId, step: u32) -> Result<(), CertViolation> {
    match state {
        LocalState::Live => Ok(()),
        LocalState::Moved => Err(CertViolation::UseAfterMove { step, local }),
        LocalState::Dropped => Err(CertViolation::UseAfterDrop { step, local }),
        LocalState::Uninitialized => Err(CertViolation::UseOfUninitialized { step, local }),
        LocalState::ExpiredRef(expired_loan) => {
            Err(CertViolation::UseOfExpiredRef { step, local, expired_loan })
        }
        LocalState::OutOfScope => Err(CertViolation::UseAfterRegionExit { step, local }),
    }
}

fn find_any_loan_on(loans: &[ActiveLoan; MAX_CERT_LOANS], owner: LocalId) -> Option<LoanId> {
    for (idx, loan) in loans.iter().enumerate() {
        if loan.active && loan.owner == owner {
            return Some(LoanId(idx.narrow_or_stop::<u16>()));
        }
    }
    None
}

fn find_conflicting_loan(
    loans: &[ActiveLoan; MAX_CERT_LOANS],
    owner: LocalId,
    new_kind: BorrowKind,
    new_mask: FieldViewMask,
) -> Option<(LoanId, FieldViewMask)> {
    for (idx, loan) in loans.iter().enumerate() {
        if loan.active
            && loan.owner == owner
            && BorrowKind::conflicts(loan.kind, loan.field_mask, new_kind, new_mask)
        {
            return Some((
                LoanId(idx.narrow_or_stop::<u16>()),
                loan.field_mask.intersect(new_mask),
            ));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sealed_cert(
        function_name: &str,
        regions: &[RegionDecl],
        locals: &[LocalDecl],
        steps: &[CertStep],
        alias_edges: &[AliasEdge],
    ) -> impl core::ops::DerefMut<Target = TypeBorrowCert> {
        let alloc = blaze_own::testing::heap().alloc();
        let cert = with alloc = alloc {
            TypeBorrowCert::seal(function_name, regions, locals, steps, alias_edges)
        };
        LinearGuard::new(cert, move |cert| cert.drop_with(alloc))
    }

    /// Standard two-level region fixture:
    /// - `RegionId(0)`: caller / return frame (`is_local_frame: false`)
    /// - `RegionId(1)`: function stack frame (`parent: Some(0), is_local_frame: true`)
    /// - `RegionId(2)`: inner lexical `region` (`parent: Some(1), is_local_frame: true`)
    fn standard_regions() -> [RegionDecl; 3] {
        [
            RegionDecl { id: RegionId(0), parent: None, is_local_frame: false },
            RegionDecl { id: RegionId(1), parent: Some(RegionId(0)), is_local_frame: true },
            RegionDecl { id: RegionId(2), parent: Some(RegionId(1)), is_local_frame: true },
        ]
    }

    #[test]
    fn valid_disjoint_field_view_mut_borrows_and_clean_drop_pass() {
        let regions = standard_regions();
        let ty_struct = TypeId(1);
        let ty_ref_a = TypeId(2);
        let ty_ref_b = TypeId(3);
        let mask_a = FieldViewMask::field(0);
        let mask_b = FieldViewMask::field(1);

        let locals = [
            LocalDecl {
                id: LocalId(0),
                ty: ty_struct,
                ownership: OwnershipKind::Linear,
                region: RegionId(1),
                initially_live: true,
            },
            LocalDecl {
                id: LocalId(1),
                ty: ty_ref_a,
                ownership: OwnershipKind::Copy,
                region: RegionId(1),
                initially_live: false,
            },
            LocalDecl {
                id: LocalId(2),
                ty: ty_ref_b,
                ownership: OwnershipKind::Copy,
                region: RegionId(1),
                initially_live: false,
            },
        ];

        let steps = [
            CertStep::TypingCheck {
                local: LocalId(0),
                expected_ty: ty_struct,
                rule: TypingRule::BorrowMut,
            },
            // Simultaneous `&mut self.{a}` and `&mut self.{b}` on disjoint field-view masks!
            CertStep::Borrow {
                loan: LoanId(0),
                dst_ref: LocalId(1),
                owner: LocalId(0),
                kind: BorrowKind::Mut,
                field_mask: mask_a,
                loan_region: RegionId(1),
                ref_ty: ty_ref_a,
            },
            CertStep::Borrow {
                loan: LoanId(1),
                dst_ref: LocalId(2),
                owner: LocalId(0),
                kind: BorrowKind::Mut,
                field_mask: mask_b,
                loan_region: RegionId(1),
                ref_ty: ty_ref_b,
            },
            CertStep::EndLoan { loan: LoanId(0) },
            CertStep::EndLoan { loan: LoanId(1) },
            CertStep::Drop { local: LocalId(0), expected_ty: ty_struct },
            CertStep::EndRegion { region: RegionId(1) },
        ];

        let edges = [AliasEdge {
            loan_a: LoanId(0),
            loan_b: LoanId(1),
            owner: LocalId(0),
            kind_a: BorrowKind::Mut,
            mask_a,
            kind_b: BorrowKind::Mut,
            mask_b,
        }];

        let cert = sealed_cert(
            "demo::disjoint_field_views",
            &regions,
            &locals,
            &steps,
            &edges,
        );
        let token = verify_type_borrow_cert(&cert)
            .expect("disjoint &mut field views + clean linear drop must verify");
        assert_eq!(token.digest(), cert.blake3_digest);
        assert_eq!(token.verified_steps(), 7);
        assert_eq!(token.verified_loans(), 2);
        assert_eq!(token.verified_locals(), 3);
    }

    #[test]
    fn proof_token_equality_binds_both_digests_and_all_counts() {
        let regions = standard_regions();
        let cert = sealed_cert("empty", &regions, &[], &[], &[]);
        let token = verify_type_borrow_cert(&cert).expect("empty body with valid regions");
        assert_eq!(token, token);
        for index in [0, 31] {
            let mut changed = token;
            changed.digest[index] ^= 1;
            assert_ne!(changed, token);
            changed.body_blake3[index] ^= 1;
            assert_ne!(changed, token);
            changed.digest[index] ^= 1;
            assert_ne!(changed, token);
        }
        assert_ne!(CertProofToken { verified_steps: 1, ..token }, token);
        assert_ne!(CertProofToken { verified_loans: 1, ..token }, token);
        assert_ne!(CertProofToken { verified_locals: 1, ..token }, token);
        assert_ne!(CertProofToken { verified_regions: 0, ..token }, token);
    }

    #[test]
    fn planted_bug_use_after_move_and_double_move_rejected() {
        let regions = standard_regions();
        let ty_owned = TypeId(10);
        let locals = [LocalDecl {
            id: LocalId(0),
            ty: ty_owned,
            ownership: OwnershipKind::Owned,
            region: RegionId(1),
            initially_live: true,
        }];

        // (a1) Use-after-move
        let uam_steps = [
            CertStep::Move { local: LocalId(0), expected_ty: ty_owned },
            CertStep::UseCopy {
                local: LocalId(0),
                expected_ty: ty_owned,
                field_mask: FieldViewMask::ALL,
            },
        ];
        let uam_cert = sealed_cert("bug::use_after_move", &regions, &locals, &uam_steps, &[]);
        assert_eq!(
            verify_type_borrow_cert(&uam_cert),
            Err(CertViolation::UseAfterMove { step: 1, local: LocalId(0) })
        );

        // (a2) Double-move
        let dm_steps = [
            CertStep::Move { local: LocalId(0), expected_ty: ty_owned },
            CertStep::Move { local: LocalId(0), expected_ty: ty_owned },
        ];
        let dm_cert = sealed_cert("bug::double_move", &regions, &locals, &dm_steps, &[]);
        assert_eq!(
            verify_type_borrow_cert(&dm_cert),
            Err(CertViolation::DoubleMove { step: 1, local: LocalId(0) })
        );
    }

    #[test]
    fn planted_bug_double_free_and_drop_of_borrowed_or_moved_local_rejected() {
        let regions = standard_regions();
        let ty_owned = TypeId(20);
        let ty_ref = TypeId(21);
        let locals = [
            LocalDecl {
                id: LocalId(0),
                ty: ty_owned,
                ownership: OwnershipKind::Owned,
                region: RegionId(1),
                initially_live: true,
            },
            LocalDecl {
                id: LocalId(1),
                ty: ty_ref,
                ownership: OwnershipKind::Copy,
                region: RegionId(1),
                initially_live: false,
            },
        ];

        // (1a) Double-free: Drop twice
        let df_steps = [
            CertStep::Drop { local: LocalId(0), expected_ty: ty_owned },
            CertStep::Drop { local: LocalId(0), expected_ty: ty_owned },
        ];
        let df_cert = sealed_cert("bug::double_free", &regions, &locals, &df_steps, &[]);
        assert_eq!(
            verify_type_borrow_cert(&df_cert),
            Err(CertViolation::DoubleFree { step: 1, local: LocalId(0) })
        );

        // (1b) Drop after move (catches closure double-drop/move-then-drop bugs)
        let dam_steps = [
            CertStep::Move { local: LocalId(0), expected_ty: ty_owned },
            CertStep::Drop { local: LocalId(0), expected_ty: ty_owned },
        ];
        let dam_cert = sealed_cert("bug::drop_after_move", &regions, &locals, &dam_steps, &[]);
        assert_eq!(
            verify_type_borrow_cert(&dam_cert),
            Err(CertViolation::DropAfterMove { step: 1, local: LocalId(0) })
        );

        // (1c) Drop while borrowed (catches closure drop-of-borrowed-local bugs directly!)
        let dwb_steps = [
            CertStep::Borrow {
                loan: LoanId(0),
                dst_ref: LocalId(1),
                owner: LocalId(0),
                kind: BorrowKind::Shared,
                field_mask: FieldViewMask::ALL,
                loan_region: RegionId(1),
                ref_ty: ty_ref,
            },
            CertStep::Drop { local: LocalId(0), expected_ty: ty_owned },
        ];
        let dwb_cert = sealed_cert(
            "bug::drop_while_borrowed",
            &regions,
            &locals,
            &dwb_steps,
            &[],
        );
        assert_eq!(
            verify_type_borrow_cert(&dwb_cert),
            Err(CertViolation::DropWhileBorrowed {
                step: 1,
                local: LocalId(0),
                active_loan: LoanId(0),
            })
        );
    }

    #[test]
    fn planted_bug_overlapping_mut_and_shared_borrows_rejected() {
        let regions = standard_regions();
        let ty_struct = TypeId(30);
        let ty_ref = TypeId(31);
        let mask_ab = FieldViewMask::field(0).union(FieldViewMask::field(1));
        let mask_bc = FieldViewMask::field(1).union(FieldViewMask::field(2));
        let locals = [
            LocalDecl {
                id: LocalId(0),
                ty: ty_struct,
                ownership: OwnershipKind::Owned,
                region: RegionId(1),
                initially_live: true,
            },
            LocalDecl {
                id: LocalId(1),
                ty: ty_ref,
                ownership: OwnershipKind::Copy,
                region: RegionId(1),
                initially_live: false,
            },
            LocalDecl {
                id: LocalId(2),
                ty: ty_ref,
                ownership: OwnershipKind::Copy,
                region: RegionId(1),
                initially_live: false,
            },
        ];

        // (2a) Overlapping `&mut` + `&mut` sharing field bit 1
        let mut_mut_steps = [
            CertStep::Borrow {
                loan: LoanId(0),
                dst_ref: LocalId(1),
                owner: LocalId(0),
                kind: BorrowKind::Mut,
                field_mask: mask_ab,
                loan_region: RegionId(1),
                ref_ty: ty_ref,
            },
            CertStep::Borrow {
                loan: LoanId(1),
                dst_ref: LocalId(2),
                owner: LocalId(0),
                kind: BorrowKind::Mut,
                field_mask: mask_bc,
                loan_region: RegionId(1),
                ref_ty: ty_ref,
            },
        ];
        let mut_mut_cert = sealed_cert(
            "bug::overlapping_mut_mut",
            &regions,
            &locals,
            &mut_mut_steps,
            &[],
        );
        assert_eq!(
            verify_type_borrow_cert(&mut_mut_cert),
            Err(CertViolation::AliasingConflict {
                step: 1,
                owner: LocalId(0),
                existing_loan: Some(LoanId(0)),
                new_loan: Some(LoanId(1)),
                overlap_mask: FieldViewMask::field(1),
            })
        );

        // (2b) Overlapping `&` + `&mut` sharing field bit 1
        let shr_mut_steps = [
            CertStep::Borrow {
                loan: LoanId(0),
                dst_ref: LocalId(1),
                owner: LocalId(0),
                kind: BorrowKind::Shared,
                field_mask: mask_ab,
                loan_region: RegionId(1),
                ref_ty: ty_ref,
            },
            CertStep::Borrow {
                loan: LoanId(1),
                dst_ref: LocalId(2),
                owner: LocalId(0),
                kind: BorrowKind::Mut,
                field_mask: mask_bc,
                loan_region: RegionId(1),
                ref_ty: ty_ref,
            },
        ];
        let shr_mut_cert = sealed_cert(
            "bug::overlapping_shared_mut",
            &regions,
            &locals,
            &shr_mut_steps,
            &[],
        );
        assert_eq!(
            verify_type_borrow_cert(&shr_mut_cert),
            Err(CertViolation::AliasingConflict {
                step: 1,
                owner: LocalId(0),
                existing_loan: Some(LoanId(0)),
                new_loan: Some(LoanId(1)),
                overlap_mask: FieldViewMask::field(1),
            })
        );
    }

    #[test]
    fn planted_bug_reference_escaping_lexical_region_or_stack_frame_rejected() {
        let regions = standard_regions();
        let ty_val = TypeId(40);
        let ty_ref = TypeId(41);

        // (3a) Returning a reference to a local stack-frame variable to the caller region (0)
        let stack_locals = [
            LocalDecl {
                id: LocalId(0),
                ty: ty_val,
                ownership: OwnershipKind::Copy,
                region: RegionId(1), // function stack frame
                initially_live: true,
            },
            LocalDecl {
                id: LocalId(1),
                ty: ty_ref,
                ownership: OwnershipKind::Copy,
                region: RegionId(1),
                initially_live: false,
            },
        ];
        let return_stack_ref_steps = [
            CertStep::Borrow {
                loan: LoanId(0),
                dst_ref: LocalId(1),
                owner: LocalId(0),
                kind: BorrowKind::Shared,
                field_mask: FieldViewMask::ALL,
                loan_region: RegionId(1),
                ref_ty: ty_ref,
            },
            CertStep::ReturnRef {
                ref_local: LocalId(1),
                target_region: RegionId(0), // caller frame!
                expected_ty: ty_ref,
            },
        ];
        let return_stack_cert = sealed_cert(
            "bug::return_stack_ref",
            &regions,
            &stack_locals,
            &return_stack_ref_steps,
            &[],
        );
        assert_eq!(
            verify_type_borrow_cert(&return_stack_cert),
            Err(CertViolation::ReferenceEscapesRegion {
                step: 1,
                ref_local: LocalId(1),
                source_region: RegionId(1),
                target_region: RegionId(0),
            })
        );

        // (3b) Storing a borrow of an inner lexical `region` (2) local into an outer region (1) ref
        let inner_escape_locals = [
            LocalDecl {
                id: LocalId(0),
                ty: ty_val,
                ownership: OwnershipKind::Copy,
                region: RegionId(2), // inner lexical region
                initially_live: true,
            },
            LocalDecl {
                id: LocalId(1),
                ty: ty_ref,
                ownership: OwnershipKind::Copy,
                region: RegionId(1), // outer function frame!
                initially_live: false,
            },
        ];
        let inner_escape_steps = [CertStep::Borrow {
            loan: LoanId(0),
            dst_ref: LocalId(1),
            owner: LocalId(0),
            kind: BorrowKind::Shared,
            field_mask: FieldViewMask::ALL,
            loan_region: RegionId(2),
            ref_ty: ty_ref,
        }];
        let inner_escape_cert = sealed_cert(
            "bug::escape_inner_region",
            &regions,
            &inner_escape_locals,
            &inner_escape_steps,
            &[],
        );
        assert_eq!(
            verify_type_borrow_cert(&inner_escape_cert),
            Err(CertViolation::ReferenceEscapesRegion {
                step: 0,
                ref_local: LocalId(1),
                source_region: RegionId(2),
                target_region: RegionId(1),
            })
        );

        // (3c) Exiting an inner region while a loan to its local is still active
        let dangling_exit_locals = [
            LocalDecl {
                id: LocalId(0),
                ty: ty_val,
                ownership: OwnershipKind::Copy,
                region: RegionId(2),
                initially_live: true,
            },
            LocalDecl {
                id: LocalId(1),
                ty: ty_ref,
                ownership: OwnershipKind::Copy,
                region: RegionId(2),
                initially_live: false,
            },
        ];
        let dangling_exit_steps = [
            CertStep::Borrow {
                loan: LoanId(0),
                dst_ref: LocalId(1),
                owner: LocalId(0),
                kind: BorrowKind::Shared,
                field_mask: FieldViewMask::ALL,
                loan_region: RegionId(2),
                ref_ty: ty_ref,
            },
            CertStep::EndRegion { region: RegionId(2) },
        ];
        let dangling_exit_cert = sealed_cert(
            "bug::dangling_loan_at_region_exit",
            &regions,
            &dangling_exit_locals,
            &dangling_exit_steps,
            &[],
        );
        assert_eq!(
            verify_type_borrow_cert(&dangling_exit_cert),
            Err(CertViolation::DanglingLoanAtRegionExit {
                step: 1,
                region: RegionId(2),
                active_loan: LoanId(0),
            })
        );
    }

    #[test]
    fn planted_bug_type_mismatch_and_tampered_digest_rejected() {
        let regions = standard_regions();
        let locals = [LocalDecl {
            id: LocalId(0),
            ty: TypeId(100),
            ownership: OwnershipKind::Copy,
            region: RegionId(1),
            initially_live: true,
        }];

        // (c) Mismatched expected type
        let bad_ty_steps = [CertStep::TypingCheck {
            local: LocalId(0),
            expected_ty: TypeId(999),
            rule: TypingRule::CopyRead,
        }];
        let bad_ty_cert = sealed_cert(
            "bug::type_mismatch",
            &regions,
            &locals,
            &bad_ty_steps,
            &[],
        );
        assert_eq!(
            verify_type_borrow_cert(&bad_ty_cert),
            Err(CertViolation::TypeMismatch {
                step: 0,
                local: LocalId(0),
                expected: TypeId(999),
                actual: TypeId(100),
            })
        );

        // (d) Tampered BLAKE3 digest
        let good_steps = [CertStep::TypingCheck {
            local: LocalId(0),
            expected_ty: TypeId(100),
            rule: TypingRule::CopyRead,
        }];
        let mut tampered_cert = sealed_cert(
            "bug::tampered_digest",
            &regions,
            &locals,
            &good_steps,
            &[],
        );
        tampered_cert.blake3_digest[0] ^= 0x01;
        assert_eq!(verify_type_borrow_cert(&tampered_cert), Err(CertViolation::DigestMismatch));
    }

    #[test]
    fn planted_bug_use_of_expired_reference_after_end_loan_rejected() {
        let regions = standard_regions();
        let ty_val = TypeId(50);
        let ty_ref = TypeId(51);
        let locals = [
            LocalDecl {
                id: LocalId(0),
                ty: ty_val,
                ownership: OwnershipKind::Owned,
                region: RegionId(1),
                initially_live: true,
            },
            LocalDecl {
                id: LocalId(1),
                ty: ty_ref,
                ownership: OwnershipKind::Copy,
                region: RegionId(1),
                initially_live: false,
            },
        ];

        let steps = [
            CertStep::Borrow {
                loan: LoanId(0),
                dst_ref: LocalId(1),
                owner: LocalId(0),
                kind: BorrowKind::Shared,
                field_mask: FieldViewMask::ALL,
                loan_region: RegionId(1),
                ref_ty: ty_ref,
            },
            CertStep::EndLoan { loan: LoanId(0) },
            CertStep::Drop { local: LocalId(0), expected_ty: ty_val },
            // Dangling dereference of `dst_ref` after its loan ended and owner was dropped!
            CertStep::UseCopy {
                local: LocalId(1),
                expected_ty: ty_ref,
                field_mask: FieldViewMask::ALL,
            },
        ];
        let cert = sealed_cert(
            "bug::use_of_expired_ref",
            &regions,
            &locals,
            &steps,
            &[],
        );
        assert_eq!(
            verify_type_borrow_cert(&cert),
            Err(CertViolation::UseOfExpiredRef {
                step: 3,
                local: LocalId(1),
                expired_loan: LoanId(0),
            })
        );
    }
}
