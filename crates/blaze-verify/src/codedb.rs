//! Queryable content-addressed `CodeDb` foundation (Rules 3, 18, 21, 25, 73, 74).
//!
//! Stores verified code items (`ItemRecord`), their interned names, their `unsafe` obligations,
//! and directed call edges (`caller -> callee`) with **zero stored allocators**
//! (`UnmanagedVec` + `BrandedAlloc` + `DropWith`).
//!
//! Exposes strictly typed, deterministic, LLM-friendly queries (zero stringly SQL):
//! - [`CodeDb::query_unproven_unsafe`]: every item and obligation with
//!   [`UnsafeProofStatus::Unproven`].
//! - [`CodeDb::query_proof_coverage`]: aggregate [`ProofCoverageSummary`].
//! - [`CodeDb::query_spec_impact`]: proves 0 caller re-verifications on body-only edits
//!   ([`SpecChange::BodyOnly`]) and exact transitive callers on spec edits
//!   ([`SpecChange::SpecModified`]).
//! - [`CodeDb::query_hottest_unverified`]: joins live `self_cpu_ns` profile data with
//!   `proof_status` and unproven unsafe obligations, ranked hottest-first.

#![blaze::sans_io]

use blaze_own::{Alloc, BrandedAlloc, DropWith, LinearGuard, UnmanagedVec};

use crate::proof_db::{BodyDigest, CertDigest, ItemId, ProofCert, ProofKey, SpecDigest};
use crate::unsafe_prove::{AxiomReasonDigest, UnsafeObligation, UnsafeProofStatus};

/// Explicit resource bounds for [`CodeDb`] (Rule 18 `bounded-progress`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct CodeDbLimits {
    pub max_items: u32,
    pub max_edges: u32,
    pub max_obligations: u32,
    pub max_name_bytes: usize,
}

impl CodeDbLimits {
    pub const SHIPPED: CodeDbLimits = CodeDbLimits {
        max_items: 65_536,
        max_edges: 262_144,
        max_obligations: 131_072,
        max_name_bytes: 4 * 1024 * 1024,
    };

    pub const SMALLEST: CodeDbLimits = CodeDbLimits {
        max_items: 4,
        max_edges: 8,
        max_obligations: 8,
        max_name_bytes: 128,
    };
}

/// Typed error returned by [`CodeDb`] mutations and queries (Rules 3, 18, 19).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CodeDbError {
    AllocFailure,
    TooManyItems { count: u32, limit: u32 },
    TooManyEdges { count: u32, limit: u32 },
    TooManyObligations { count: u32, limit: u32 },
    NameTableExceeded { bytes: usize, limit: usize },
    NameTooLong { len: usize },
    UnknownItem { item_id: ItemId, count: u32 },
    ProofKeyMismatch { expected: ProofKey, got: ProofKey },
}

/// Byte span of an interned UTF-8 item name inside `CodeDb::names`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct NameSpan {
    pub offset: u32,
    pub len: u16,
}

/// Range of an item's [`UnsafeObligation`] records inside `CodeDb::obligations`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ObligationSpan {
    pub start: u32,
    pub len: u32,
}

/// Whole-item verification status stored in [`ItemRecord`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ItemProofStatus {
    Unverified,
    Proved {
        cert_digest: CertDigest,
        proof_key: ProofKey,
    },
    TrustedAxiom {
        reason_digest: AxiomReasonDigest,
    },
}

impl ItemProofStatus {
    #[inline]
    pub const fn is_proved(self) -> bool {
        matches!(self, ItemProofStatus::Proved { .. })
    }

    #[inline]
    pub const fn is_trusted_axiom(self) -> bool {
        matches!(self, ItemProofStatus::TrustedAxiom { .. })
    }

    #[inline]
    pub const fn is_unverified(self) -> bool {
        matches!(self, ItemProofStatus::Unverified)
    }
}

/// Content-addressed code item record stored in [`CodeDb`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ItemRecord {
    pub item_id: ItemId,
    pub name: NameSpan,
    pub body_digest: BodyDigest,
    pub spec_digest: SpecDigest,
    pub is_pure: bool,
    pub self_cpu_ns: u64,
    pub unsafe_obligations: ObligationSpan,
    pub proof_status: ItemProofStatus,
}

/// Input descriptor for [`CodeDb::add_item`].
#[derive(Clone, Copy)]
pub struct AddItemOpts<'a> {
    pub name: &'a str,
    pub body_digest: BodyDigest,
    pub spec_digest: SpecDigest,
    pub is_pure: bool,
    pub self_cpu_ns: u64,
    pub unsafe_obligations: &'a [UnsafeObligation],
    pub proof_status: ItemProofStatus,
}

/// Directed call edge (`caller -> callee`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CallEdge {
    pub caller: ItemId,
    pub callee: ItemId,
}

/// Whether an edit to a callee changed only its body or also its contract specification (Rule 73).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SpecChange {
    /// Body-only change: callee's `spec_digest` is unchanged; 0 callers require re-verification.
    BodyOnly,
    /// Specification change: transitive callers must re-verify against the new contract.
    SpecModified,
}

/// Aggregate proof coverage summary returned by [`CodeDb::query_proof_coverage`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ProofCoverageSummary {
    pub total_items: u32,
    pub proved: u32,
    pub unproven_unsafe: u32,
    pub trusted_axioms: u32,
}

/// Single hit returned by [`CodeDb::query_unproven_unsafe`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct UnprovenUnsafeHit {
    pub item_id: ItemId,
    pub obligation_index: u32,
    pub obligation: UnsafeObligation,
}

/// Owned, zero-stored-allocator result of [`CodeDb::query_unproven_unsafe`].
pub struct UnprovenUnsafeResult<'id> {
    hits: UnmanagedVec<'id, UnprovenUnsafeHit>,
}

impl<'id> UnprovenUnsafeResult<'id> {
    #[inline]
    pub fn hits(&self) -> &[UnprovenUnsafeHit] {
        self.hits.as_slice()
    }

    #[inline]
    pub fn len(&self) -> u32 {
        match u32::try_from(self.hits.len()) {
            Ok(n) => n,
            Err(_) => 0,
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.hits.is_empty()
    }

    #[inline]
    pub fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.hits.free(alloc);
    }
}

impl<'id> DropWith<&BrandedAlloc<'id, Alloc<'_>>> for UnprovenUnsafeResult<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.free(alloc);
    }
}

/// Owned, zero-stored-allocator result of [`CodeDb::query_spec_impact`].
pub struct SpecImpactResult<'id> {
    affected_callers: UnmanagedVec<'id, ItemId>,
}

impl<'id> SpecImpactResult<'id> {
    /// Transitive callers requiring re-verification, in deterministic ascending [`ItemId`] order.
    #[inline]
    pub fn affected_callers(&self) -> &[ItemId] {
        self.affected_callers.as_slice()
    }

    #[inline]
    pub fn len(&self) -> u32 {
        match u32::try_from(self.affected_callers.len()) {
            Ok(n) => n,
            Err(_) => 0,
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.affected_callers.is_empty()
    }

    #[inline]
    pub fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.affected_callers.free(alloc);
    }
}

impl<'id> DropWith<&BrandedAlloc<'id, Alloc<'_>>> for SpecImpactResult<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.free(alloc);
    }
}

/// Single row returned by [`CodeDb::query_hottest_unverified`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct HotUnverifiedEntry {
    pub item_id: ItemId,
    pub self_cpu_ns: u64,
    pub proof_status: ItemProofStatus,
    pub unproven_unsafe_count: u32,
}

/// Owned, zero-stored-allocator result of [`CodeDb::query_hottest_unverified`].
pub struct HotUnverifiedResult<'id> {
    entries: UnmanagedVec<'id, HotUnverifiedEntry>,
}

impl<'id> HotUnverifiedResult<'id> {
    #[inline]
    pub fn entries(&self) -> &[HotUnverifiedEntry] {
        self.entries.as_slice()
    }

    #[inline]
    pub fn len(&self) -> u32 {
        match u32::try_from(self.entries.len()) {
            Ok(n) => n,
            Err(_) => 0,
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    pub fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.entries.free(alloc);
    }
}

impl<'id> DropWith<&BrandedAlloc<'id, Alloc<'_>>> for HotUnverifiedResult<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.free(alloc);
    }
}

/// Content-addressed queryable code graph storing items, unsafe obligations, profile timings,
/// proof certificates, and call edges with zero stored allocators.
pub struct CodeDb<'id> {
    items: UnmanagedVec<'id, ItemRecord>,
    names: UnmanagedVec<'id, u8>,
    obligations: UnmanagedVec<'id, UnsafeObligation>,
    call_edges: UnmanagedVec<'id, CallEdge>,
    limits: CodeDbLimits,
}

impl<'id> CodeDb<'id> {
    #[inline]
    pub const fn new(limits: CodeDbLimits) -> CodeDb<'id> {
        CodeDb {
            items: UnmanagedVec::new(),
            names: UnmanagedVec::new(),
            obligations: UnmanagedVec::new(),
            call_edges: UnmanagedVec::new(),
            limits,
        }
    }

    #[inline]
    pub const fn limits(&self) -> CodeDbLimits {
        self.limits
    }

    #[inline]
    pub fn item_count(&self) -> u32 {
        match u32::try_from(self.items.len()) {
            Ok(n) => n,
            Err(_) => self.limits.max_items,
        }
    }

    #[inline]
    pub fn edge_count(&self) -> u32 {
        match u32::try_from(self.call_edges.len()) {
            Ok(n) => n,
            Err(_) => self.limits.max_edges,
        }
    }

    #[inline]
    pub fn items(&self) -> &[ItemRecord] {
        self.items.as_slice()
    }

    /// Registers a new item record and returns its dense [`ItemId`].
    pub fn add_item(
        &mut self,
        opts: AddItemOpts<'_>,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<ItemId, CodeDbError> {
        let count = self.item_count();
        if count >= self.limits.max_items {
            return Err(CodeDbError::TooManyItems { count, limit: self.limits.max_items });
        }

        let name_bytes = opts.name.as_bytes();
        let name_len =
            u16::try_from(name_bytes.len()).map_err(|_| CodeDbError::NameTooLong {
                len: name_bytes.len(),
            })?;
        let next_name_bytes = self
            .names
            .len()
            .checked_add(name_bytes.len())
            .ok_or(CodeDbError::NameTableExceeded {
                bytes: self.names.len(),
                limit: self.limits.max_name_bytes,
            })?;
        if next_name_bytes > self.limits.max_name_bytes {
            return Err(CodeDbError::NameTableExceeded {
                bytes: next_name_bytes,
                limit: self.limits.max_name_bytes,
            });
        }

        let existing_obs = u32::try_from(self.obligations.len())
            .map_err(|_| CodeDbError::TooManyObligations {
                count: self.limits.max_obligations,
                limit: self.limits.max_obligations,
            })?;
        let added_obs = u32::try_from(opts.unsafe_obligations.len()).map_err(|_| {
            CodeDbError::TooManyObligations {
                count: self.limits.max_obligations,
                limit: self.limits.max_obligations,
            }
        })?;
        let next_obs = existing_obs.saturating_add(added_obs);
        if next_obs > self.limits.max_obligations {
            return Err(CodeDbError::TooManyObligations {
                count: next_obs,
                limit: self.limits.max_obligations,
            });
        }

        let name_offset =
            u32::try_from(self.names.len()).map_err(|_| CodeDbError::NameTableExceeded {
                bytes: self.names.len(),
                limit: self.limits.max_name_bytes,
            })?;

        self.names
            .try_extend_from_slice(alloc, name_bytes)
            .map_err(|_| CodeDbError::AllocFailure)?;

        let item_id = ItemId(count);
        for &ob in opts.unsafe_obligations {
            let mut bound_ob = ob;
            bound_ob.item_id = item_id;
            self.obligations
                .try_push(alloc, bound_ob)
                .map_err(|_| CodeDbError::AllocFailure)?;
        }

        let record = ItemRecord {
            item_id,
            name: NameSpan { offset: name_offset, len: name_len },
            body_digest: opts.body_digest,
            spec_digest: opts.spec_digest,
            is_pure: opts.is_pure,
            self_cpu_ns: opts.self_cpu_ns,
            unsafe_obligations: ObligationSpan { start: existing_obs, len: added_obs },
            proof_status: opts.proof_status,
        };
        self.items.try_push(alloc, record).map_err(|_| CodeDbError::AllocFailure)?;
        Ok(item_id)
    }

    /// Adds a directed call edge (`caller -> callee`), keeping edges sorted and deduplicated.
    pub fn add_call_edge(
        &mut self,
        caller: ItemId,
        callee: ItemId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<(), CodeDbError> {
        let _ = self.item(caller)?;
        let _ = self.item(callee)?;
        let edge = CallEdge { caller, callee };
        match self.call_edges.as_slice().binary_search(&edge) {
            Ok(_) => Ok(()),
            Err(insert_pos) => {
                let count = self.edge_count();
                if count >= self.limits.max_edges {
                    return Err(CodeDbError::TooManyEdges { count, limit: self.limits.max_edges });
                }
                self.call_edges.try_push(alloc, edge).map_err(|_| CodeDbError::AllocFailure)?;
                if let Some(tail) = self.call_edges.as_mut_slice().get_mut(insert_pos..) {
                    tail.rotate_right(1);
                }
                Ok(())
            }
        }
    }

    /// Returns the [`ItemRecord`] for `item_id`.
    pub fn item(&self, item_id: ItemId) -> Result<ItemRecord, CodeDbError> {
        let idx = usize::try_from(item_id.0).map_err(|_| CodeDbError::UnknownItem {
            item_id,
            count: self.item_count(),
        })?;
        self.items
            .as_slice()
            .get(idx)
            .copied()
            .ok_or(CodeDbError::UnknownItem { item_id, count: self.item_count() })
    }

    /// Resolves an item's interned UTF-8 name.
    pub fn item_name(&self, record: &ItemRecord) -> &str {
        let start = match usize::try_from(record.name.offset) {
            Ok(v) => v,
            Err(_) => return "",
        };
        let len = usize::from(record.name.len);
        let end = match start.checked_add(len) {
            Some(v) => v,
            None => return "",
        };
        match self.names.as_slice().get(start..end) {
            Some(bytes) => match core::str::from_utf8(bytes) {
                Ok(s) => s,
                Err(_) => "",
            },
            None => "",
        }
    }

    /// Returns the slice of [`UnsafeObligation`]s attached to `record`.
    pub fn item_obligations(&self, record: &ItemRecord) -> &[UnsafeObligation] {
        let start = match usize::try_from(record.unsafe_obligations.start) {
            Ok(v) => v,
            Err(_) => return &[],
        };
        let len = match usize::try_from(record.unsafe_obligations.len) {
            Ok(v) => v,
            Err(_) => return &[],
        };
        let end = match start.checked_add(len) {
            Some(v) => v,
            None => return &[],
        };
        match self.obligations.as_slice().get(start..end) {
            Some(slice) => slice,
            None => &[],
        }
    }

    /// Mutable view of `item_id`'s [`UnsafeObligation`] slice (e.g., to discharge an obligation).
    pub fn item_obligations_mut(
        &mut self,
        item_id: ItemId,
    ) -> Result<&mut [UnsafeObligation], CodeDbError> {
        let count = self.item_count();
        let record = self.item(item_id)?;
        let start = usize::try_from(record.unsafe_obligations.start)
            .map_err(|_| CodeDbError::UnknownItem { item_id, count })?;
        let len = usize::try_from(record.unsafe_obligations.len)
            .map_err(|_| CodeDbError::UnknownItem { item_id, count })?;
        let end = start
            .checked_add(len)
            .ok_or(CodeDbError::UnknownItem { item_id, count })?;
        self.obligations
            .as_mut_slice()
            .get_mut(start..end)
            .ok_or(CodeDbError::UnknownItem { item_id, count })
    }

    /// Computes the incremental [`ProofKey`] for `item_id` using ONLY `item_id`'s body digest,
    /// its own inline spec digest, and the sorted list of its direct callees' [`SpecDigest`]s
    /// (never any callee's `body_digest`, Rule 21).
    pub fn compute_item_proof_key(
        &self,
        item_id: ItemId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<ProofKey, CodeDbError> {
        let record = self.item(item_id)?;
        let mut callee_specs =
            LinearGuard::new(UnmanagedVec::new(), move |v: UnmanagedVec<'id, SpecDigest>| {
                v.free(alloc);
            });

        // `call_edges` is sorted by `(caller, callee)`, so iterating matching edges yields callees
        // in deterministic canonical ascending `ItemId` order.
        for edge in self.call_edges.as_slice() {
            if edge.caller == item_id {
                let callee_rec = self.item(edge.callee)?;
                callee_specs
                    .try_push(alloc, callee_rec.spec_digest)
                    .map_err(|_| CodeDbError::AllocFailure)?;
            }
        }

        Ok(ProofKey::derive(record.body_digest, record.spec_digest, callee_specs.as_slice()))
    }

    /// Updates an item's implementation body digest without touching its specification digest.
    /// Invalidates ONLY `item_id`'s own proof status; callers keep their exact [`ProofKey`].
    pub fn update_item_body(
        &mut self,
        item_id: ItemId,
        new_body_digest: BodyDigest,
    ) -> Result<(), CodeDbError> {
        let count = self.item_count();
        let idx = usize::try_from(item_id.0)
            .map_err(|_| CodeDbError::UnknownItem { item_id, count })?;
        let rec = self
            .items
            .as_mut_slice()
            .get_mut(idx)
            .ok_or(CodeDbError::UnknownItem { item_id, count })?;
        rec.body_digest = new_body_digest;
        rec.proof_status = ItemProofStatus::Unverified;
        Ok(())
    }

    /// Updates an item's specification digest and invalidates `item_id`'s proof status.
    pub fn update_item_spec(
        &mut self,
        item_id: ItemId,
        new_spec_digest: SpecDigest,
    ) -> Result<(), CodeDbError> {
        let count = self.item_count();
        let idx = usize::try_from(item_id.0)
            .map_err(|_| CodeDbError::UnknownItem { item_id, count })?;
        let rec = self
            .items
            .as_mut_slice()
            .get_mut(idx)
            .ok_or(CodeDbError::UnknownItem { item_id, count })?;
        rec.spec_digest = new_spec_digest;
        rec.proof_status = ItemProofStatus::Unverified;
        Ok(())
    }

    /// Records a sealed [`ProofCert`] on `item_id` after verifying its [`ProofKey`] matches.
    pub fn attach_proof_cert(
        &mut self,
        item_id: ItemId,
        cert: ProofCert,
        expected_key: ProofKey,
    ) -> Result<(), CodeDbError> {
        if cert.proof_key() != expected_key {
            return Err(CodeDbError::ProofKeyMismatch {
                expected: expected_key,
                got: cert.proof_key(),
            });
        }
        let count = self.item_count();
        let idx = usize::try_from(item_id.0)
            .map_err(|_| CodeDbError::UnknownItem { item_id, count })?;
        let rec = self
            .items
            .as_mut_slice()
            .get_mut(idx)
            .ok_or(CodeDbError::UnknownItem { item_id, count })?;
        rec.proof_status = ItemProofStatus::Proved {
            cert_digest: cert.cert_digest(),
            proof_key: cert.proof_key(),
        };
        Ok(())
    }

    /// Records a live `self_cpu_ns` profile sample on `item_id`.
    pub fn record_self_cpu_ns(
        &mut self,
        item_id: ItemId,
        self_cpu_ns: u64,
    ) -> Result<(), CodeDbError> {
        let count = self.item_count();
        let idx = usize::try_from(item_id.0)
            .map_err(|_| CodeDbError::UnknownItem { item_id, count })?;
        let rec = self
            .items
            .as_mut_slice()
            .get_mut(idx)
            .ok_or(CodeDbError::UnknownItem { item_id, count })?;
        rec.self_cpu_ns = self_cpu_ns;
        Ok(())
    }

    // ---- Typed Queries ----

    /// Returns every item obligation with [`UnsafeProofStatus::Unproven`] in deterministic
    /// `(item_id, obligation_index)` order.
    pub fn query_unproven_unsafe(
        &self,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<UnprovenUnsafeResult<'id>, CodeDbError> {
        let mut hits = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, UnprovenUnsafeHit>| v.free(alloc),
        );

        for rec in self.items.as_slice() {
            let obs = self.item_obligations(rec);
            for (idx, &ob) in obs.iter().enumerate() {
                if ob.status.is_unproven() {
                    let ob_idx = u32::try_from(idx).unwrap_or(0);
                    hits.try_push(
                        alloc,
                        UnprovenUnsafeHit {
                            item_id: rec.item_id,
                            obligation_index: ob_idx,
                            obligation: ob,
                        },
                    )
                    .map_err(|_| CodeDbError::AllocFailure)?;
                }
            }
        }

        let raw = LinearGuard::dismiss(hits);
        Ok(UnprovenUnsafeResult { hits: raw })
    }

    /// Computes aggregate proof coverage across all items with zero allocations.
    pub fn query_proof_coverage(&self) -> ProofCoverageSummary {
        let mut total_items: u32 = 0;
        let mut proved: u32 = 0;
        let mut unproven_unsafe: u32 = 0;
        let mut trusted_axioms: u32 = 0;

        for rec in self.items.as_slice() {
            total_items = total_items.saturating_add(1);
            let obs = self.item_obligations(rec);
            let mut has_unproven = false;
            let mut has_trusted_ob = false;
            for ob in obs {
                if ob.status.is_unproven() {
                    has_unproven = true;
                } else if ob.status.is_trusted_axiom() {
                    has_trusted_ob = true;
                }
            }
            if has_unproven {
                unproven_unsafe = unproven_unsafe.saturating_add(1);
            } else if rec.proof_status.is_trusted_axiom() || has_trusted_ob {
                trusted_axioms = trusted_axioms.saturating_add(1);
            } else if rec.proof_status.is_proved() {
                proved = proved.saturating_add(1);
            }
        }

        ProofCoverageSummary { total_items, proved, unproven_unsafe, trusted_axioms }
    }

    /// Computes which callers must re-verify after editing `callee_id`.
    ///
    /// - [`SpecChange::BodyOnly`]: returns 0 callers immediately (callees' implementation bodies
    ///   are excluded from callers' [`ProofKey`]s).
    /// - [`SpecChange::SpecModified`]: iterative bounded reverse-call-graph traversal returning
    ///   every transitive caller in deterministic ascending [`ItemId`] order (zero recursion).
    pub fn query_spec_impact(
        &self,
        callee_id: ItemId,
        change: SpecChange,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<SpecImpactResult<'id>, CodeDbError> {
        let _ = self.item(callee_id)?;

        let mut affected =
            LinearGuard::new(UnmanagedVec::new(), move |v: UnmanagedVec<'id, ItemId>| {
                v.free(alloc);
            });

        if change == SpecChange::BodyOnly {
            let raw = LinearGuard::dismiss(affected);
            return Ok(SpecImpactResult { affected_callers: raw });
        }

        let item_count_usize = self.items.len();
        let mut visited =
            LinearGuard::new(UnmanagedVec::new(), move |v: UnmanagedVec<'id, u8>| {
                v.free(alloc);
            });
        visited
            .try_reserve(alloc, item_count_usize)
            .map_err(|_| CodeDbError::AllocFailure)?;
        let mut init_i = 0;
        while init_i < item_count_usize {
            visited.try_push(alloc, 0u8).map_err(|_| CodeDbError::AllocFailure)?;
            init_i += 1;
        }

        let mut worklist =
            LinearGuard::new(UnmanagedVec::new(), move |v: UnmanagedVec<'id, ItemId>| {
                v.free(alloc);
            });

        let root_idx = usize::try_from(callee_id.0).map_err(|_| CodeDbError::UnknownItem {
            item_id: callee_id,
            count: self.item_count(),
        })?;
        if let Some(slot) = visited.as_mut_slice().get_mut(root_idx) {
            *slot = 1;
        }
        worklist.try_push(alloc, callee_id).map_err(|_| CodeDbError::AllocFailure)?;

        let max_pops = self.limits.max_items;
        let mut pops: u32 = 0;
        while let Some(target) = worklist.pop() {
            pops = pops.saturating_add(1);
            if pops > max_pops {
                break;
            }
            for edge in self.call_edges.as_slice() {
                if edge.callee == target {
                    let caller_idx = match usize::try_from(edge.caller.0) {
                        Ok(v) => v,
                        Err(_) => continue,
                    };
                    let already = match visited.as_slice().get(caller_idx) {
                        Some(&flag) => flag != 0,
                        None => true,
                    };
                    if !already {
                        if let Some(slot) = visited.as_mut_slice().get_mut(caller_idx) {
                            *slot = 1;
                        }
                        affected
                            .try_push(alloc, edge.caller)
                            .map_err(|_| CodeDbError::AllocFailure)?;
                        worklist
                            .try_push(alloc, edge.caller)
                            .map_err(|_| CodeDbError::AllocFailure)?;
                    }
                }
            }
        }

        affected.as_mut_slice().sort_unstable();
        let raw = LinearGuard::dismiss(affected);
        Ok(SpecImpactResult { affected_callers: raw })
    }

    /// Joins live `self_cpu_ns` profile timings with verification status, returning up to `limit`
    /// hottest unverified items (either `ItemProofStatus::Unverified` or holding any
    /// `UnsafeProofStatus::Unproven` obligation), sorted by `self_cpu_ns` descending then
    /// `item_id` ascending.
    pub fn query_hottest_unverified(
        &self,
        limit: u32,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<HotUnverifiedResult<'id>, CodeDbError> {
        let mut entries = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, HotUnverifiedEntry>| v.free(alloc),
        );

        if limit == 0 {
            let raw = LinearGuard::dismiss(entries);
            return Ok(HotUnverifiedResult { entries: raw });
        }

        for rec in self.items.as_slice() {
            let mut unproven_count: u32 = 0;
            for ob in self.item_obligations(rec) {
                if ob.status.is_unproven() {
                    unproven_count = unproven_count.saturating_add(1);
                }
            }
            if rec.proof_status.is_unverified() || unproven_count > 0 {
                entries
                    .try_push(
                        alloc,
                        HotUnverifiedEntry {
                            item_id: rec.item_id,
                            self_cpu_ns: rec.self_cpu_ns,
                            proof_status: rec.proof_status,
                            unproven_unsafe_count: unproven_count,
                        },
                    )
                    .map_err(|_| CodeDbError::AllocFailure)?;
            }
        }

        entries.as_mut_slice().sort_unstable_by(|a, b| {
            b.self_cpu_ns.cmp(&a.self_cpu_ns).then_with(|| a.item_id.cmp(&b.item_id))
        });

        let limit_usize = usize::try_from(limit).unwrap_or(entries.len());
        if entries.len() > limit_usize {
            entries.truncate(limit_usize);
        }

        let raw = LinearGuard::dismiss(entries);
        Ok(HotUnverifiedResult { entries: raw })
    }

    /// Releases all backing buffers explicitly.
    pub fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.items.free(alloc);
        self.names.free(alloc);
        self.obligations.free(alloc);
        self.call_edges.free(alloc);
    }
}

impl<'id> DropWith<&BrandedAlloc<'id, Alloc<'_>>> for CodeDb<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.free(alloc);
    }
}
