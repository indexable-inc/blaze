//! Queryable content-addressed `CodeDb` foundation (Rules 3, 18, 21, 25, 73, 74).
//!
//! Stores verified code items (`ItemRecord`), their interned names, their `unsafe` obligations,
//! and directed call edges (`caller -> callee`) with **zero stored allocators**
//! (`CompactVec` + `BrandedAlloc` + `DropWith`).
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

use core::marker::PhantomData;

use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, Brand, BrandedAlloc, DropWith, LinearGuard, SpinMutex, SpinMutexOpts, Yield};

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
    UncheckedProof,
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
    _brand: PhantomData<Brand<'id>>,
    hits: CompactVec<UnprovenUnsafeHit>,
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
        self.hits.drop_with(*alloc.alloc());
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
    _brand: PhantomData<Brand<'id>>,
    affected_callers: CompactVec<ItemId>,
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
        self.affected_callers.drop_with(*alloc.alloc());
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
    _brand: PhantomData<Brand<'id>>,
    entries: CompactVec<HotUnverifiedEntry>,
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
        self.entries.drop_with(*alloc.alloc());
    }
}

impl<'id> DropWith<&BrandedAlloc<'id, Alloc<'_>>> for HotUnverifiedResult<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.free(alloc);
    }
}

// Key publication uses only try_lock. A concurrent writer must retry the query.
struct KeyYield;

impl Yield for KeyYield {
    fn yield_now(&self) {
        core::hint::spin_loop();
    }
}

/// Content-addressed queryable code graph storing items, unsafe obligations, profile timings,
/// proof certificates, and call edges with zero stored allocators.
pub struct CodeDb<'id> {
    _brand: PhantomData<Brand<'id>>,
    items: CompactVec<ItemRecord>,
    current_keys: CompactVec<SpinMutex<Option<ProofKey>, KeyYield>>,
    names: CompactVec<u8>,
    obligations: CompactVec<UnsafeObligation>,
    call_edges: CompactVec<CallEdge>,
    limits: CodeDbLimits,
}

impl<'id> CodeDb<'id> {
    #[inline]
    pub const fn new(limits: CodeDbLimits) -> CodeDb<'id> {
        CodeDb {
            _brand: PhantomData,
            items: CompactVec::new(),
            current_keys: CompactVec::new(),
            names: CompactVec::new(),
            obligations: CompactVec::new(),
            call_edges: CompactVec::new(),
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
        // Digest fields are public data. Require the kernel token at attachment.
        if opts.proof_status.is_proved()
            || opts.unsafe_obligations.iter().any(|ob| ob.status.is_proved())
        {
            return Err(CodeDbError::UncheckedProof);
        }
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
        let next_obs = existing_obs.checked_add(added_obs).ok_or(CodeDbError::TooManyObligations {
            count: u32::MAX,
            limit: self.limits.max_obligations,
        })?;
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

        let item_id = ItemId(count);
        with alloc = *alloc.alloc() {
            // Reserve all buffers before publishing any part of the item.
            self.items.try_reserve(1).map_err(|_| CodeDbError::AllocFailure)?;
            self.current_keys.try_reserve(1).map_err(|_| CodeDbError::AllocFailure)?;
            self.obligations.try_reserve(opts.unsafe_obligations.len())
                .map_err(|_| CodeDbError::AllocFailure)?;
            self.names.try_extend_from_slice(name_bytes).map_err(|_| CodeDbError::AllocFailure)?;
            for &ob in opts.unsafe_obligations {
                self.obligations.try_push(UnsafeObligation { item_id, ..ob })
                    .map_err(|_| CodeDbError::AllocFailure)?;
            }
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
        let slot = SpinMutex::new(SpinMutexOpts {
            name: "CodeDb proof key", value: None, yielder: KeyYield, rounds: 0,
        });
        with alloc = *alloc.alloc() { self.current_keys.try_push(slot) }
            .map_err(|_| CodeDbError::AllocFailure)?;
        with alloc = *alloc.alloc() { self.items.try_push(record) }
            .map_err(|_| CodeDbError::AllocFailure)?;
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
                with alloc = *alloc.alloc() { self.call_edges.try_insert_shift(insert_pos, edge) }
                    .map_err(|_| CodeDbError::AllocFailure)?;
                self.invalidate_proof(caller)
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
        let idx = usize::try_from(item_id.0)
            .map_err(|_| CodeDbError::UnknownItem { item_id, count })?;
        self.items.as_mut_slice().get_mut(idx)
            .ok_or(CodeDbError::UnknownItem { item_id, count })?.proof_status = ItemProofStatus::Unverified;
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

    /// Combine the item, direct callee contracts in symbol order, and the solver's
    /// ordered list of unfolded definitions. Proof callee bodies remain private.
    pub fn compute_item_proof_key(
        &self,
        item_id: ItemId,
        unfolded_specs: &[SpecDigest],
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<ProofKey, CodeDbError> {
        let record = self.item(item_id)?;
        // Dense IDs reflect registration order. Order only this caller's dependencies
        // by full symbol, breaking ties between equal names by contract digest.
        let mut callees = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<(&str, SpecDigest)>| v.drop_with(*alloc.alloc()),
        );
        let edges = self.call_edges.as_slice();
        let first = edges.partition_point(|edge| edge.caller < item_id);
        for edge in edges.iter().skip(first).take_while(|edge| edge.caller == item_id) {
            let rec = self.item(edge.callee)?;
            with alloc = *alloc.alloc() { callees.try_push((self.item_name(&rec), rec.spec_digest)) }
                .map_err(|_| CodeDbError::AllocFailure)?;
        }
        callees.as_mut_slice().sort_unstable();

        let mut callee_specs =
            LinearGuard::new(CompactVec::new(), move |v: CompactVec<SpecDigest>| {
                v.drop_with(*alloc.alloc());
            });

        for &(_, digest) in callees.as_slice() {
            with alloc = *alloc.alloc() { callee_specs.try_push(digest) }
                .map_err(|_| CodeDbError::AllocFailure)?;
        }

        let key = ProofKey::derive(
            record.body_digest, record.spec_digest, callee_specs.as_slice(), unfolded_specs,
        );
        let idx = usize::try_from(item_id.0).map_err(|_| CodeDbError::UncheckedProof)?;
        let slot = self.current_keys.as_slice().get(idx).ok_or(CodeDbError::UncheckedProof)?;
        let mut current = slot.try_lock().ok_or(CodeDbError::UncheckedProof)?;
        *current = Some(key);
        Ok(key)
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
        self.invalidate_proof(item_id)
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
        self.invalidate_proof(item_id)?;
        let mut index = 0usize;
        while let Some(&edge) = self.call_edges.as_slice().get(index) {
            index += 1;
            if edge.callee == item_id {
                self.invalidate_proof(edge.caller)?;
            }
        }
        Ok(())
    }

    fn invalidate_proof(&mut self, item_id: ItemId) -> Result<(), CodeDbError> {
        let count = self.item_count();
        let idx = usize::try_from(item_id.0)
            .map_err(|_| CodeDbError::UnknownItem { item_id, count })?;
        let slot = self.current_keys.as_mut_slice().get_mut(idx).ok_or(CodeDbError::UncheckedProof)?;
        *slot.get_mut() = None;
        for ob in self.item_obligations_mut(item_id)? {
            ob.status = UnsafeProofStatus::Unproven;
        }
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
        let record = self.item(item_id)?;
        let index = usize::try_from(item_id.0).map_err(|_| CodeDbError::UncheckedProof)?;
        let slot = self.current_keys.as_mut_slice().get_mut(index).ok_or(CodeDbError::UncheckedProof)?;
        if *slot.get_mut() != Some(expected_key) {
            return Err(CodeDbError::UncheckedProof);
        }
        let obs = self.item_obligations(&record);
        if obs.iter().any(|ob| ob.item_id != item_id || ob.status.is_unproven()) {
            return Err(CodeDbError::UncheckedProof);
        }
        if matches!(cert.witness_kind_tag(), crate::proof_db::witness_tags::BOUNDS
            | crate::proof_db::witness_tags::UNSAFE_DISCHARGE)
            && !obs.iter().any(|ob| ob.status == (UnsafeProofStatus::Proved {
                cert_digest: cert.cert_digest(),
            }))
        {
            return Err(CodeDbError::UncheckedProof);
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
            CompactVec::new(),
            move |v: CompactVec<UnprovenUnsafeHit>| v.drop_with(*alloc.alloc()),
        );

        for rec in self.items.as_slice() {
            let obs = self.item_obligations(rec);
            for (idx, &ob) in obs.iter().enumerate() {
                if ob.status.is_unproven() {
                    let ob_idx = u32::try_from(idx).unwrap_or(0);
                    with alloc = *alloc.alloc() {
                        hits.try_push(UnprovenUnsafeHit {
                            item_id: rec.item_id,
                            obligation_index: ob_idx,
                            obligation: ob,
                        })
                    }
                    .map_err(|_| CodeDbError::AllocFailure)?;
                }
            }
        }

        let raw = LinearGuard::dismiss(hits);
        Ok(UnprovenUnsafeResult { _brand: PhantomData, hits: raw })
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
            LinearGuard::new(CompactVec::new(), move |v: CompactVec<ItemId>| {
                v.drop_with(*alloc.alloc());
            });

        if change == SpecChange::BodyOnly {
            let raw = LinearGuard::dismiss(affected);
            return Ok(SpecImpactResult { _brand: PhantomData, affected_callers: raw });
        }

        let scratch = *alloc.alloc();
        let mut visited = LinearGuard::new(
            with alloc = scratch { CompactVec::try_from_elem(false, self.items.len()) }
                .map_err(|_| CodeDbError::AllocFailure)?,
            move |v: CompactVec<bool>| v.drop_with(scratch),
        );
        // Index incoming edges once. Each newly visited caller also acts as a queue entry.
        let mut incoming = LinearGuard::new(
            with alloc = scratch { CompactVec::try_from_slice(self.call_edges.as_slice()) }
                .map_err(|_| CodeDbError::AllocFailure)?,
            move |v: CompactVec<CallEdge>| v.drop_with(scratch),
        );
        incoming.as_mut_slice().sort_unstable_by_key(|edge| edge.callee);
        let edges = incoming.as_slice();
        let mut next = Some(callee_id);
        let mut cursor = 0usize;
        let count = self.item_count();
        let unknown_root = CodeDbError::UnknownItem { item_id: callee_id, count };
        let root = usize::try_from(callee_id.0).map_err(|_| unknown_root)?;
        let visited = visited.as_mut_slice();
        *visited.get_mut(root).ok_or(unknown_root)? = true;
        while let Some(target) = next {
            let start = edges.partition_point(|edge| edge.callee < target);
            for edge in edges.iter().skip(start).take_while(|edge| edge.callee == target) {
                let unknown = CodeDbError::UnknownItem { item_id: edge.caller, count };
                let index = usize::try_from(edge.caller.0).map_err(|_| unknown)?;
                let seen = visited.get_mut(index).ok_or(unknown)?;
                if !*seen {
                    *seen = true;
                    with alloc = scratch { affected.try_push(edge.caller) }
                        .map_err(|_| CodeDbError::AllocFailure)?;
                }
            }
            next = affected.as_slice().get(cursor).copied();
            cursor += 1;
        }

        affected.as_mut_slice().sort_unstable();
        let raw = LinearGuard::dismiss(affected);
        Ok(SpecImpactResult { _brand: PhantomData, affected_callers: raw })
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
            CompactVec::new(),
            move |v: CompactVec<HotUnverifiedEntry>| v.drop_with(*alloc.alloc()),
        );

        if limit == 0 {
            let raw = LinearGuard::dismiss(entries);
            return Ok(HotUnverifiedResult { _brand: PhantomData, entries: raw });
        }

        for rec in self.items.as_slice() {
            let mut unproven_count: u32 = 0;
            for ob in self.item_obligations(rec) {
                if ob.status.is_unproven() {
                    unproven_count = unproven_count.saturating_add(1);
                }
            }
            if rec.proof_status.is_unverified() || unproven_count > 0 {
                with alloc = *alloc.alloc() {
                    entries.try_push(HotUnverifiedEntry {
                        item_id: rec.item_id,
                        self_cpu_ns: rec.self_cpu_ns,
                        proof_status: rec.proof_status,
                        unproven_unsafe_count: unproven_count,
                    })
                }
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
        Ok(HotUnverifiedResult { _brand: PhantomData, entries: raw })
    }

    /// Releases all backing buffers explicitly.
    pub fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.items.drop_with(*alloc.alloc());
        self.current_keys.drop_with(*alloc.alloc());
        self.names.drop_with(*alloc.alloc());
        self.obligations.drop_with(*alloc.alloc());
        self.call_edges.drop_with(*alloc.alloc());
    }
}

impl<'id> DropWith<&BrandedAlloc<'id, Alloc<'_>>> for CodeDb<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.free(alloc);
    }
}
