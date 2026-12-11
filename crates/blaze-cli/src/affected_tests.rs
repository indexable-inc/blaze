//! Content-addressed test-to-item transitive reachability map & $O(|Affected|)$ reverse
//! dependency cone for incremental `blaze test` (Lane P7).
//!
//! Pure sans-IO core over explicit `blaze_own::Alloc` (no ambient IO, clock, env, or global
//! allocation; deterministic output by construction — rules 14, 21, 25, 75):
//!
//! 1. **Content-addressed reachability map (`TestReachabilityMap`):** maps each `#[test]`
//!    [`ItemKey`] to its suite/row identity, its last verified pass digest (`PassDigest`), and a
//!    compact reverse CSR (`ReverseEdgeCsr`: `callee_node -> sorted caller_nodes`) over all
//!    transitively reachable items (`ItemKey` + `ItemDigest` covering `ItemBodyHash`,
//!    `ItemSigHash`, and `CodeRecord` identity) under a crate/workspace `ConfigDigest`.
//! 2. **$O(|Affected|)$ reverse transitive closure (`compute_affected_tests`):** given changed
//!    `ItemKey`s (or items whose digests moved), runs a single-visit reverse BFS over
//!    `ReverseEdgeCsr` touching ONLY nodes reachable from the changed set, and marks ONLY tests
//!    in the reverse cone as affected (skipping unaffected passing tests in microseconds).
//! 3. **Soundness invariants:**
//!    - Any test whose own body/sig/code digest changed is ALWAYS re-run.
//!    - Any test whose transitive callee (1-hop, 2-hop, ..., k-hop) changed is ALWAYS re-run.
//!    - Any crate config/feature/env/grants/tools digest change (`ConfigDigest`) invalidates and
//!      re-runs all tests in the suite.
//!    - Any test that failed, was unverified, or was `NotKept` on the previous run is NEVER
//!      skipped on retry — even when zero items changed.
//! 4. **Canonical binary codec (`BZAC` v1) & CAS persistence:** deterministic byte-for-byte
//!    serialization persisted in `blaze_cas::plain::Lent` under `Namespace::LOCAL`, plus
//!    `moved_postings` / `skipped_unaffected` integration with `TestLoop` and `TestCache`.

use core::fmt;

use blaze_cas::Key as CasKey;
use blaze_cas::plain::{Lent, LentError, Namespace};
use blaze_core::Driver;
use blaze_ids::{ContentId, Hasher};
use blaze_keyed::kind::{Kind as _, TestIndex};
use blaze_own::{AVec, Alloc, Bump, Vec};
use blaze_run::TestId;
use blaze_run::plan::{Basis, Outcome};
use blaze_run::postings::{self, Ask, Postings, PostingsError};
use blaze_typeck::ItemKey;

use crate::store::plain_place::StoreAlloc;
use crate::store::roots;
use crate::test_args::TestSelectionMode;
use crate::test_cache::{CacheError, CheckoutHash};

/// Magic header for canonical `TestReachabilityMap` CAS records (`BZAC`).
pub(crate) const CONE_MAGIC: [u8; 4] = *b"BZAC";
/// Binary format version of `BZAC` records.
pub(crate) const CONE_VERSION: u32 = 1;
/// Hard cap on decoded nodes/edges/tests per suite record to prevent hostile OOM (rule 18).
const MAX_CONE_NODES: usize = 1 << 20;
const MAX_CONE_EDGES: usize = 1 << 22;
const MAX_CONE_TESTS: usize = 1 << 19;

const CONE_PTR_KEY_DOMAIN: &str = "blaze test affected cone ptr 1";
const CONE_RECORD_KEY_DOMAIN: &str = "blaze test affected cone record 1";
const CONE_ROOT_ID_DOMAIN: &str = "blaze test affected cone root 1";
const PASS_DIGEST_DOMAIN: &str = "blaze test affected pass digest 1";

/// Content digest for a single item (`ItemBodyHash` + `ItemSigHash` + `CodeRecord` identity).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub(crate) struct ItemDigest(pub [u8; 32]);

/// Content digest covering crate config, features, target, edition, env facts, grants, and tools.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub(crate) struct ConfigDigest(pub [u8; 32]);

/// Content digest proving a test passed against a specific `(test_item, config_digest, cone_digests)`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub(crate) struct PassDigest(pub [u8; 32]);

/// Last recorded execution verdict of a test entry in [`TestReachabilityMap`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum TestPassState {
    /// Never passed under the current cone schema.
    Unverified,
    /// Passed with a verified pass digest covering the test, config, and reachable items.
    Passed { pass_digest: PassDigest },
    /// Failed on the previous run — MUST ALWAYS be re-run on retry.
    Failed,
    /// Passed impurely (`NotKept`) — MUST ALWAYS be re-run.
    NotKept,
}

/// Exact causal explanation for why a test was scheduled to execute or skipped as unaffected.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum AffectReason {
    /// The test's own `ItemKey` or body/signature/code digest changed.
    OwnBodyChanged,
    /// At least one transitive callee in the test's dependency cone changed.
    TransitiveCalleeChanged,
    /// Crate/suite config, features, grants, env, or tools digest changed.
    ConfigChanged,
    /// Test failed on the previous run and must never be skipped on retry.
    PreviouslyFailed,
    /// Test has no prior verified pass record.
    Unverified,
    /// Test's recorded pass digest does not match its current cone digest.
    PassDigestMismatch,
    /// Previous pass was `NotKept` (impure) and cannot be skipped.
    NotKeptLastRun,
    /// Caller forced full execution (`--all` / `--run-all` / `--no-cache`).
    ForceAll,
    /// Unchanged passing test with zero intersection with the affected reverse cone.
    UnaffectedSkipped,
}

/// One `#[test]` row tracked inside [`TestReachabilityMap`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct TestConeEntry {
    pub test_item: ItemKey,
    pub test_id: TestId,
    pub suite_idx: u32,
    pub row_idx: u32,
    pub last_state: TestPassState,
}

/// Compact Compressed Sparse Row (CSR) reverse adjacency graph: `callee_node -> sorted callers`.
pub(crate) struct ReverseEdgeCsr<'a> {
    /// Length `node_count + 1`; callers of node `u` live at `callers[offsets[u]..offsets[u + 1]]`.
    pub offsets: AVec<'a, u32>,
    /// Sorted, deduplicated caller dense node indices for each callee node.
    pub callers: AVec<'a, u32>,
}

impl ReverseEdgeCsr<'_> {
    #[inline]
    pub(crate) fn callers_of(&self, callee_node: u32) -> &[u32] {
        let Ok(idx) = usize::try_from(callee_node) else { return &[] };
        let (Some(&start), Some(&end)) = (self.offsets.get(idx), self.offsets.get(idx + 1)) else {
            return &[];
        };
        let (Ok(s), Ok(e)) = (usize::try_from(start), usize::try_from(end)) else { return &[] };
        self.callers.get(s..e).unwrap_or(&[])
    }
}

/// Content-addressed test-to-item reachability map for a suite or workspace snapshot.
pub(crate) struct TestReachabilityMap<'a> {
    pub config_digest: ConfigDigest,
    /// Strictly sorted, deduplicated item keys; dense node index `i` identifies `node_items[i]`.
    pub node_items: AVec<'a, ItemKey>,
    /// Parallel to `node_items`: last verified digest of each node.
    pub node_digests: AVec<'a, ItemDigest>,
    /// Reverse CSR (`callee_node -> caller_nodes`) for $O(|Affected|)$ reverse transitive closure.
    pub reverse_csr: ReverseEdgeCsr<'a>,
    /// Canonically sorted by `(suite_idx, row_idx, test_item)`.
    pub tests: AVec<'a, TestConeEntry>,
}

#[cfg(test)]
impl<'a> TestReachabilityMap<'a> {
    pub(crate) fn empty(config_digest: ConfigDigest, alloc: Alloc<'a>) -> Self {
        let mut offsets = Vec::with_capacity_in(1, alloc);
        offsets.push(0);
        Self {
            config_digest,
            node_items: Vec::new_in(alloc),
            node_digests: Vec::new_in(alloc),
            reverse_csr: ReverseEdgeCsr { offsets, callers: Vec::new_in(alloc) },
            tests: Vec::new_in(alloc),
        }
    }
}

impl<'a> TestReachabilityMap<'a> {
    #[inline]
    pub(crate) fn node_of(&self, item: ItemKey) -> Option<u32> {
        let idx = self.node_items.binary_search_by_key(&item.0, |k| k.0).ok()?;
        u32::try_from(idx).ok()
    }

    #[inline]
    pub(crate) fn digest_of(&self, node: u32) -> Option<ItemDigest> {
        let idx = usize::try_from(node).ok()?;
        self.node_digests.get(idx).copied()
    }

    /// Encodes this map into canonical deterministic `BZAC` v1 bytes.
    pub(crate) fn encode<'b>(&self, alloc: Alloc<'b>) -> AVec<'b, u8> {
        let node_count = u32::try_from(self.node_items.len()).unwrap_or(u32::MAX);
        let edge_count = u32::try_from(self.reverse_csr.callers.len()).unwrap_or(u32::MAX);
        let test_count = u32::try_from(self.tests.len()).unwrap_or(u32::MAX);
        let estimated = 52usize
            .saturating_add(self.node_items.len().saturating_mul(48))
            .saturating_add(self.reverse_csr.offsets.len().saturating_mul(4))
            .saturating_add(self.reverse_csr.callers.len().saturating_mul(4))
            .saturating_add(self.tests.len().saturating_mul(92));
        let mut out = Vec::with_capacity_in(estimated, alloc);
        out.extend_from_slice(&CONE_MAGIC);
        out.extend_from_slice(&CONE_VERSION.to_le_bytes());
        out.extend_from_slice(&self.config_digest.0);
        out.extend_from_slice(&node_count.to_le_bytes());
        out.extend_from_slice(&edge_count.to_le_bytes());
        out.extend_from_slice(&test_count.to_le_bytes());

        for (&item, &digest) in self.node_items.iter().zip(self.node_digests.iter()) {
            out.extend_from_slice(&item.0.to_le_bytes());
            out.extend_from_slice(&digest.0);
        }
        for &off in self.reverse_csr.offsets.iter() {
            out.extend_from_slice(&off.to_le_bytes());
        }
        for &caller in self.reverse_csr.callers.iter() {
            out.extend_from_slice(&caller.to_le_bytes());
        }
        for entry in self.tests.iter() {
            out.extend_from_slice(&entry.test_item.0.to_le_bytes());
            out.extend_from_slice(&entry.test_id.0);
            out.extend_from_slice(&entry.suite_idx.to_le_bytes());
            out.extend_from_slice(&entry.row_idx.to_le_bytes());
            match entry.last_state {
                TestPassState::Unverified => {
                    out.push(0);
                    out.extend_from_slice(&[0u8; 32]);
                }
                TestPassState::Passed { pass_digest } => {
                    out.push(1);
                    out.extend_from_slice(&pass_digest.0);
                }
                TestPassState::Failed => {
                    out.push(2);
                    out.extend_from_slice(&[0u8; 32]);
                }
                TestPassState::NotKept => {
                    out.push(3);
                    out.extend_from_slice(&[0u8; 32]);
                }
            }
        }
        out
    }

    /// Decodes canonical `BZAC` v1 bytes with strict bounds, monotonicity, and invariant checks.
    pub(crate) fn decode(bytes: &[u8], alloc: Alloc<'a>) -> Result<Self, ConeCodecError> {
        let mut cursor = ByteCursor::new(bytes);
        let magic = cursor.take_array::<4>()?;
        if magic != CONE_MAGIC {
            return Err(ConeCodecError::BadMagic);
        }
        let version = cursor.take_u32()?;
        if version != CONE_VERSION {
            return Err(ConeCodecError::UnsupportedVersion { found: version });
        }
        let config_digest = ConfigDigest(cursor.take_array::<32>()?);
        let node_count = usize::try_from(cursor.take_u32()?).map_err(|_| ConeCodecError::LimitExceeded { what: "nodes" })?;
        let edge_count = usize::try_from(cursor.take_u32()?).map_err(|_| ConeCodecError::LimitExceeded { what: "edges" })?;
        let test_count = usize::try_from(cursor.take_u32()?).map_err(|_| ConeCodecError::LimitExceeded { what: "tests" })?;
        if node_count > MAX_CONE_NODES {
            return Err(ConeCodecError::LimitExceeded { what: "nodes" });
        }
        if edge_count > MAX_CONE_EDGES {
            return Err(ConeCodecError::LimitExceeded { what: "edges" });
        }
        if test_count > MAX_CONE_TESTS {
            return Err(ConeCodecError::LimitExceeded { what: "tests" });
        }

        let mut node_items = Vec::with_capacity_in(node_count, alloc);
        let mut node_digests = Vec::with_capacity_in(node_count, alloc);
        let mut prev_item: Option<u128> = None;
        for _ in 0..node_count {
            let raw = u128::from_le_bytes(cursor.take_array::<16>()?);
            if let Some(prev) = prev_item
                && raw <= prev
            {
                return Err(ConeCodecError::UnsortedNodes);
            }
            prev_item = Some(raw);
            let digest = ItemDigest(cursor.take_array::<32>()?);
            node_items.push(ItemKey(raw));
            node_digests.push(digest);
        }

        let mut offsets = Vec::with_capacity_in(node_count + 1, alloc);
        let mut prev_off = 0u32;
        for idx in 0..=node_count {
            let off = cursor.take_u32()?;
            if idx == 0 && off != 0 {
                return Err(ConeCodecError::CorruptCsr);
            }
            if off < prev_off {
                return Err(ConeCodecError::CorruptCsr);
            }
            prev_off = off;
            offsets.push(off);
        }
        if usize::try_from(prev_off).ok() != Some(edge_count) {
            return Err(ConeCodecError::CorruptCsr);
        }

        let mut callers = Vec::with_capacity_in(edge_count, alloc);
        let node_count_u32 = u32::try_from(node_count).map_err(|_| ConeCodecError::LimitExceeded { what: "nodes" })?;
        for _ in 0..edge_count {
            let caller = cursor.take_u32()?;
            if caller >= node_count_u32 {
                return Err(ConeCodecError::CorruptCsr);
            }
            callers.push(caller);
        }

        let mut tests = Vec::with_capacity_in(test_count, alloc);
        for _ in 0..test_count {
            let test_item = ItemKey(u128::from_le_bytes(cursor.take_array::<16>()?));
            let test_id = TestId(cursor.take_array::<32>()?);
            let suite_idx = cursor.take_u32()?;
            let row_idx = cursor.take_u32()?;
            let tag = cursor.take_u8()?;
            let digest_bytes = cursor.take_array::<32>()?;
            let last_state = match tag {
                0 => TestPassState::Unverified,
                1 => TestPassState::Passed { pass_digest: PassDigest(digest_bytes) },
                2 => TestPassState::Failed,
                3 => TestPassState::NotKept,
                other => return Err(ConeCodecError::UnknownStateTag { tag: other }),
            };
            tests.push(TestConeEntry { test_item, test_id, suite_idx, row_idx, last_state });
        }

        if cursor.remaining() != 0 {
            return Err(ConeCodecError::TrailingBytes { count: cursor.remaining() });
        }
        Ok(Self {
            config_digest,
            node_items,
            node_digests,
            reverse_csr: ReverseEdgeCsr { offsets, callers },
            tests,
        })
    }
}

/// Typed codec error returned when decoding a `BZAC` reachability record fails.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ConeCodecError {
    Truncated,
    BadMagic,
    UnsupportedVersion { found: u32 },
    LimitExceeded { what: &'static str },
    UnsortedNodes,
    CorruptCsr,
    UnknownStateTag { tag: u8 },
    TrailingBytes { count: usize },
}

impl fmt::Display for ConeCodecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            ConeCodecError::Truncated => f.write_str("affected-test cone record is truncated"),
            ConeCodecError::BadMagic => f.write_str("affected-test cone record has invalid BZAC magic"),
            ConeCodecError::UnsupportedVersion { found } => {
                write!(f, "affected-test cone record has unsupported version {found} (expected {CONE_VERSION})")
            }
            ConeCodecError::LimitExceeded { what } => {
                write!(f, "affected-test cone record exceeds bounded {what} cap")
            }
            ConeCodecError::UnsortedNodes => f.write_str("affected-test cone record nodes are not strictly sorted"),
            ConeCodecError::CorruptCsr => f.write_str("affected-test cone record reverse CSR offsets or indices are corrupt"),
            ConeCodecError::UnknownStateTag { tag } => {
                write!(f, "affected-test cone record has unknown pass-state tag {tag}")
            }
            ConeCodecError::TrailingBytes { count } => {
                write!(f, "affected-test cone record has {count} unexpected trailing bytes")
            }
        }
    }
}

struct ByteCursor<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> ByteCursor<'a> {
    const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, at: 0 }
    }

    const fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.at)
    }

    fn take_u8(&mut self) -> Result<u8, ConeCodecError> {
        let Some(&b) = self.bytes.get(self.at) else {
            return Err(ConeCodecError::Truncated);
        };
        self.at += 1;
        Ok(b)
    }

    fn take_u32(&mut self) -> Result<u32, ConeCodecError> {
        Ok(u32::from_le_bytes(self.take_array::<4>()?))
    }

    fn take_array<const N: usize>(&mut self) -> Result<[u8; N], ConeCodecError> {
        let end = self.at.checked_add(N).ok_or(ConeCodecError::Truncated)?;
        let slice = self.bytes.get(self.at..end).ok_or(ConeCodecError::Truncated)?;
        self.at = end;
        let mut arr = [0u8; N];
        arr.copy_from_slice(slice);
        Ok(arr)
    }
}

/// Deterministic builder for [`TestReachabilityMap`].
pub(crate) struct TestConeBuilder<'a> {
    items: AVec<'a, (ItemKey, ItemDigest)>,
    edges: AVec<'a, (ItemKey, ItemKey)>,
    tests: AVec<'a, TestConeEntry>,
}

impl<'a> TestConeBuilder<'a> {
    pub(crate) fn new(alloc: Alloc<'a>) -> Self {
        Self {
            items: Vec::new_in(alloc),
            edges: Vec::new_in(alloc),
            tests: Vec::new_in(alloc),
        }
    }

    pub(crate) fn add_item(&mut self, item: ItemKey, digest: ItemDigest) {
        self.items.push((item, digest));
    }

    /// Records a directed dependency edge `caller -> callee`.
    pub(crate) fn add_edge(&mut self, caller: ItemKey, callee: ItemKey) {
        if caller != callee {
            self.edges.push((caller, callee));
        }
    }

    pub(crate) fn add_test(&mut self, entry: TestConeEntry) {
        self.tests.push(entry);
    }

    /// Builds a canonically sorted, deduplicated [`TestReachabilityMap`] with dense reverse CSR.
    pub(crate) fn build(mut self, config_digest: ConfigDigest, alloc: Alloc<'a>) -> TestReachabilityMap<'a> {
        // Ensure every item referenced in edges or tests has a node slot even if not explicitly added.
        let extra_len = self.edges.len().saturating_mul(2).saturating_add(self.tests.len());
        let mut all_items: AVec<'a, (ItemKey, ItemDigest, bool)> =
            Vec::with_capacity_in(self.items.len().saturating_add(extra_len), alloc);
        for &(item, digest) in self.items.iter() {
            all_items.push((item, digest, true));
        }
        for &(caller, callee) in self.edges.iter() {
            all_items.push((caller, ItemDigest::default(), false));
            all_items.push((callee, ItemDigest::default(), false));
        }
        for entry in self.tests.iter() {
            all_items.push((entry.test_item, ItemDigest::default(), false));
        }
        // Explicit digests sort before synthetic placeholders (`true > false` -> descending bool),
        // with digest tie-breaking for total-order determinism regardless of insertion order.
        all_items.sort_unstable_by(|a, b| {
            a.0.0
                .cmp(&b.0.0)
                .then_with(|| b.2.cmp(&a.2))
                .then_with(|| a.1.0.cmp(&b.1.0))
        });

        let mut node_items = Vec::new_in(alloc);
        let mut node_digests = Vec::new_in(alloc);
        for &(item, digest, _) in all_items.iter() {
            if node_items.last().copied() == Some(item) {
                continue;
            }
            node_items.push(item);
            node_digests.push(digest);
        }

        let node_count = node_items.len();
        // Reverse pairs: (callee_node, caller_node).
        let mut rev_pairs: AVec<'a, (u32, u32)> = Vec::with_capacity_in(self.edges.len(), alloc);
        for &(caller, callee) in self.edges.iter() {
            if let (Ok(c_idx), Ok(t_idx)) = (
                node_items.binary_search_by_key(&caller.0, |k| k.0),
                node_items.binary_search_by_key(&callee.0, |k| k.0),
            ) && let (Ok(c_u32), Ok(t_u32)) = (u32::try_from(c_idx), u32::try_from(t_idx))
            {
                rev_pairs.push((t_u32, c_u32));
            }
        }
        rev_pairs.sort_unstable();
        rev_pairs.dedup();

        let mut offsets = Vec::with_capacity_in(node_count + 1, alloc);
        let mut callers = Vec::with_capacity_in(rev_pairs.len(), alloc);
        offsets.push(0u32);
        let mut cursor = 0usize;
        for callee in 0..node_count {
            let callee_u32 = u32::try_from(callee).unwrap_or(u32::MAX);
            while let Some(&(t, c)) = rev_pairs.get(cursor) {
                if t != callee_u32 {
                    break;
                }
                callers.push(c);
                cursor += 1;
            }
            offsets.push(u32::try_from(callers.len()).unwrap_or(u32::MAX));
        }

        let pass_state_ord = |state: TestPassState| -> (u8, [u8; 32]) {
            match state {
                TestPassState::Unverified => (0, [0u8; 32]),
                TestPassState::Passed { pass_digest } => (1, pass_digest.0),
                TestPassState::Failed => (2, [0u8; 32]),
                TestPassState::NotKept => (3, [0u8; 32]),
            }
        };
        self.tests.sort_unstable_by(|a, b| {
            a.suite_idx
                .cmp(&b.suite_idx)
                .then_with(|| a.row_idx.cmp(&b.row_idx))
                .then_with(|| a.test_item.0.cmp(&b.test_item.0))
                .then_with(|| a.test_id.0.cmp(&b.test_id.0))
                .then_with(|| pass_state_ord(a.last_state).cmp(&pass_state_ord(b.last_state)))
        });
        self.tests.dedup_by(|a, b| a.suite_idx == b.suite_idx && a.row_idx == b.row_idx && a.test_item == b.test_item);

        TestReachabilityMap {
            config_digest,
            node_items,
            node_digests,
            reverse_csr: ReverseEdgeCsr { offsets, callers },
            tests: self.tests,
        }
    }
}

/// Computes the canonical pass digest for a test given its config and sorted cone item digests.
pub(crate) fn compute_test_pass_digest(
    test_item: ItemKey,
    config_digest: ConfigDigest,
    cone_items: &[(ItemKey, ItemDigest)],
) -> PassDigest {
    let mut h = Hasher::new(PASS_DIGEST_DOMAIN);
    h.part(&test_item.0.to_le_bytes());
    h.part(&config_digest.0);
    for &(item, digest) in cone_items {
        h.part(&item.0.to_le_bytes());
        h.part(&digest.0);
    }
    PassDigest(h.finish().0)
}

/// Decision for a single test emitted by [`compute_affected_tests`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct AffectedDecision {
    pub test_item: ItemKey,
    pub test_id: TestId,
    pub suite_idx: u32,
    pub row_idx: u32,
    pub run: bool,
    pub reason: AffectReason,
}

/// Complete affected-test execution plan returned by [`compute_affected_tests`].
#[must_use]
pub(crate) struct AffectedPlan<'a> {
    pub decisions: AVec<'a, AffectedDecision>,
    pub tests_executed_planned: u64,
    pub tests_skipped_unaffected: u64,
    pub visited_nodes: u64,
    pub reverse_edges_traversed: u64,
}

impl AffectedPlan<'_> {
    pub(crate) fn is_affected(&self, suite_idx: u32, row_idx: u32) -> bool {
        self.decisions
            .iter()
            .find(|d| d.suite_idx == suite_idx && d.row_idx == row_idx)
            .map_or(true, |d| d.run)
    }

    #[cfg(test)]
    pub(crate) fn should_skip_unaffected(&self, test_id: TestId) -> bool {
        self.decisions
            .iter()
            .find(|d| d.test_id == test_id)
            .is_some_and(|d| !d.run && d.reason == AffectReason::UnaffectedSkipped)
    }

    #[cfg(test)]
    pub(crate) fn decision_for(&self, test_id: TestId) -> Option<AffectedDecision> {
        self.decisions.iter().find(|d| d.test_id == test_id).copied()
    }
}

/// Planted-bug switches strictly for `blaze-sim` oracle control tests (rules 43, 53).
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum AffectedPlant {
    None,
    /// Stops reverse BFS after 1 hop, dropping 2-hop+ transitive reverse edges.
    DropTwoHopReverseEdges,
    /// Erroneously skips tests whose previous run failed when zero items changed.
    SkipPreviouslyFailed,
    /// Ignores `ConfigDigest` mismatches.
    IgnoreConfigDigest,
}

#[inline]
fn bit_get(bits: &[u64], idx: usize) -> bool {
    bits.get(idx / 64).is_some_and(|&word| (word & (1u64 << (idx % 64))) != 0)
}

#[inline]
fn bit_set(bits: &mut [u64], idx: usize) -> bool {
    if let Some(word) = bits.get_mut(idx / 64) {
        let mask = 1u64 << (idx % 64);
        let was_set = (*word & mask) != 0;
        *word |= mask;
        !was_set
    } else {
        false
    }
}

/// Computes the exact set of affected tests in $O(|Affected|)$ time via reverse transitive BFS
/// over `map.reverse_csr`.
pub(crate) fn compute_affected_tests<'a>(
    map: &TestReachabilityMap<'_>,
    current_config: ConfigDigest,
    changed_items: &[ItemKey],
    current_item_digests: &[(ItemKey, ItemDigest)],
    mode: TestSelectionMode,
    #[cfg(test)] plant: AffectedPlant,
    alloc: Alloc<'a>,
) -> AffectedPlan<'a> {
    let mut decisions = Vec::with_capacity_in(map.tests.len(), alloc);

    if mode == TestSelectionMode::ForceAll {
        let mut executed = 0u64;
        for entry in map.tests.iter() {
            decisions.push(AffectedDecision {
                test_item: entry.test_item,
                test_id: entry.test_id,
                suite_idx: entry.suite_idx,
                row_idx: entry.row_idx,
                run: true,
                reason: AffectReason::ForceAll,
            });
            executed = executed.saturating_add(1);
        }
        return AffectedPlan {
            decisions,
            tests_executed_planned: executed,
            tests_skipped_unaffected: 0,
            visited_nodes: 0,
            reverse_edges_traversed: 0,
        };
    }

    #[cfg(test)]
    let config_changed = plant != AffectedPlant::IgnoreConfigDigest && current_config != map.config_digest;
    #[cfg(not(test))]
    let config_changed = current_config != map.config_digest;

    if config_changed {
        let mut executed = 0u64;
        for entry in map.tests.iter() {
            decisions.push(AffectedDecision {
                test_item: entry.test_item,
                test_id: entry.test_id,
                suite_idx: entry.suite_idx,
                row_idx: entry.row_idx,
                run: true,
                reason: AffectReason::ConfigChanged,
            });
            executed = executed.saturating_add(1);
        }
        return AffectedPlan {
            decisions,
            tests_executed_planned: executed,
            tests_skipped_unaffected: 0,
            visited_nodes: 0,
            reverse_edges_traversed: 0,
        };
    }

    let node_count = map.node_items.len();
    let word_count = node_count.div_ceil(64).max(1);
    let mut direct_bits: AVec<'a, u64> = Vec::with_capacity_in(word_count, alloc);
    direct_bits.resize(word_count, 0);
    let mut visited_bits: AVec<'a, u64> = Vec::with_capacity_in(word_count, alloc);
    visited_bits.resize(word_count, 0);

    // Queue entries: (dense_node_idx, hop_depth).
    let mut queue: AVec<'a, (u32, u32)> = Vec::new_in(alloc);
    let mut unknown_changed = false;

    for &item in changed_items {
        if let Some(node) = map.node_of(item) {
            let idx = usize::try_from(node).unwrap_or(usize::MAX);
            bit_set(direct_bits.as_mut_slice(), idx);
            if bit_set(visited_bits.as_mut_slice(), idx) {
                queue.push((node, 0));
            }
        } else {
            unknown_changed = true;
        }
    }
    for &(item, digest) in current_item_digests {
        if let Some(node) = map.node_of(item)
            && map.digest_of(node) != Some(digest)
        {
            let idx = usize::try_from(node).unwrap_or(usize::MAX);
            bit_set(direct_bits.as_mut_slice(), idx);
            if bit_set(visited_bits.as_mut_slice(), idx) {
                queue.push((node, 0));
            }
        }
    }

    let mut head = 0usize;
    let mut visited_nodes = u64::try_from(queue.len()).unwrap_or(u64::MAX);
    let mut reverse_edges_traversed = 0u64;
    while let Some(&(node, depth)) = queue.get(head) {
        head += 1;
        #[cfg(test)]
        if plant == AffectedPlant::DropTwoHopReverseEdges && depth >= 1 {
            continue;
        }
        let next_depth = depth.saturating_add(1);
        for &caller in map.reverse_csr.callers_of(node) {
            reverse_edges_traversed = reverse_edges_traversed.saturating_add(1);
            let idx = usize::try_from(caller).unwrap_or(usize::MAX);
            if bit_set(visited_bits.as_mut_slice(), idx) {
                visited_nodes = visited_nodes.saturating_add(1);
                queue.push((caller, next_depth));
            }
        }
    }

    let mut executed = 0u64;
    let mut skipped = 0u64;
    for entry in map.tests.iter() {
        let (run, reason) = match map.node_of(entry.test_item) {
            None => (true, if unknown_changed { AffectReason::OwnBodyChanged } else { AffectReason::Unverified }),
            Some(node) => {
                let idx = usize::try_from(node).unwrap_or(usize::MAX);
                if bit_get(direct_bits.as_slice(), idx) {
                    (true, AffectReason::OwnBodyChanged)
                } else if bit_get(visited_bits.as_slice(), idx) {
                    (true, AffectReason::TransitiveCalleeChanged)
                } else {
                    match entry.last_state {
                        TestPassState::Passed { pass_digest } if pass_digest != PassDigest::default() => {
                            (false, AffectReason::UnaffectedSkipped)
                        }
                        TestPassState::Passed { .. } => (true, AffectReason::PassDigestMismatch),
                        TestPassState::Failed => {
                            #[cfg(test)]
                            if plant == AffectedPlant::SkipPreviouslyFailed {
                                (false, AffectReason::UnaffectedSkipped)
                            } else {
                                (true, AffectReason::PreviouslyFailed)
                            }
                            #[cfg(not(test))]
                            (true, AffectReason::PreviouslyFailed)
                        }
                        TestPassState::Unverified => (true, AffectReason::Unverified),
                        TestPassState::NotKept => (true, AffectReason::NotKeptLastRun),
                    }
                }
            }
        };
        if run {
            executed = executed.saturating_add(1);
        } else {
            skipped = skipped.saturating_add(1);
        }
        decisions.push(AffectedDecision {
            test_item: entry.test_item,
            test_id: entry.test_id,
            suite_idx: entry.suite_idx,
            row_idx: entry.row_idx,
            run,
            reason,
        });
    }

    AffectedPlan {
        decisions,
        tests_executed_planned: executed,
        tests_skipped_unaffected: skipped,
        visited_nodes,
        reverse_edges_traversed,
    }
}

/// Computes the mutable pointer key naming the latest `BZAC` reachability cone for `(suite_id, checkout)`.
pub(crate) fn cone_ptr_key(suite_id: ContentId, checkout: CheckoutHash) -> CasKey {
    let mut h = Hasher::new(CONE_PTR_KEY_DOMAIN);
    h.id(&suite_id).id(&checkout.0);
    CasKey(h.finish())
}

/// Computes the immutable content-addressed record key for canonical `BZAC` bytes (Rule 21:
/// keying the record by its exact payload bytes makes `TwoValues` conflicts under `TestIndex::TAG`
/// impossible by construction across edits, pass/fail flips, and suite reorderings).
pub(crate) fn cone_record_key(encoded: &[u8]) -> CasKey {
    CasKey(ContentId::of(CONE_RECORD_KEY_DOMAIN, encoded))
}

/// Computes the GC root id pinning `[cone_ptr_key, cone_record_key]` under `TestSuite` lifetime,
/// disjoint from `TestCache::suite_root_id`.
fn cone_root_id(suite_id: ContentId, checkout: CheckoutHash) -> ContentId {
    let mut h = Hasher::new(CONE_ROOT_ID_DOMAIN);
    h.id(&suite_id).id(&checkout.0);
    h.finish()
}

/// Loads the latest persisted `BZAC` reachability map for `(suite_id, checkout)` via its
/// mutable `TestIndex::TAG` pointer in `Lent`.
/// Returns `Ok(None)` when absent, evicted (`TargetGone`), or when bytes fail schema validation
/// (triggering a sound rebuild).
pub(crate) fn load_suite_cone<'a, D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    suite_id: ContentId,
    checkout: CheckoutHash,
    alloc: Alloc<'a>,
) -> Result<Option<TestReachabilityMap<'a>>, LentError> {
    let ptr_key = cone_ptr_key(suite_id, checkout);
    let record_key = match lent.pointed(TestIndex::TAG, &ptr_key) {
        Ok(Some(key)) => key,
        Ok(None) | Err(LentError::TargetGone { .. }) => return Ok(None),
        Err(why) => return Err(why),
    };
    let Some(record) = lent.get(&record_key)? else {
        return Ok(None);
    };
    if record.tag != TestIndex::TAG {
        return Ok(None);
    }
    Ok(TestReachabilityMap::decode(record.bytes, alloc).ok())
}

/// Persists a `BZAC` reachability map for `(suite_id, checkout)` into `Lent` (`Namespace::LOCAL`)
/// as a content-addressed `TestIndex::TAG` record referenced by a mutable pointer and pinned under
/// a `TestSuite` root, preventing Rule-21 `TwoValues` conflicts and GC eviction by construction.
pub(crate) fn save_suite_cone<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    suite_id: ContentId,
    checkout: CheckoutHash,
    map: &TestReachabilityMap<'_>,
    alloc: Alloc<'_>,
) -> Result<CasKey, CacheError> {
    let encoded = map.encode(alloc);
    let record_key = cone_record_key(encoded.as_slice());
    let ptr_key = cone_ptr_key(suite_id, checkout);
    lent.put(&record_key, Namespace::LOCAL, TestIndex::TAG, encoded.as_slice()).map_err(CacheError::Store)?;
    lent.point(TestIndex::TAG, &ptr_key, &record_key).map_err(CacheError::Store)?;
    let root_id = cone_root_id(suite_id, checkout);
    roots::keep_test_suite(lent, &root_id, &[ptr_key, record_key]).map_err(CacheError::Root)?;
    Ok(record_key)
}

/// A suite's postings map each observed function or read to every test whose pass depended
/// on it. When there are several suites, combine only the postings for asks that moved.
/// The returned index also includes rows excluded by filters so their old passes can be
/// marked unsettled before advancing the snapshot.
pub(crate) fn moved_postings<'a>(
    moved: &[Ask],
    suites: &[Postings<'a>],
    bump: Bump<'a>,
) -> Result<Postings<'a>, PostingsError> {
    if moved.is_empty() {
        return Ok(Postings::EMPTY);
    }
    match suites {
        [] => return Ok(Postings::EMPTY),
        [postings] => return Ok(*postings),
        _ => {}
    }
    let alloc = bump.alloc();
    let mut pairs: AVec<'a, (Ask, TestId)> = Vec::new_in(alloc);
    let mut named: AVec<'a, TestId> = Vec::new_in(alloc);
    for &ask in moved {
        for postings in suites {
            named.clear();
            postings.tests_of(ask, &mut named);
            pairs.extend(named.iter().map(|&test| (ask, test)));
        }
    }
    if pairs.is_empty() {
        return Ok(Postings::EMPTY);
    }
    let encoded = postings::encode(pairs.as_slice(), alloc)?;
    let mut held = Vec::with_capacity_in(encoded.len(), bump);
    held.extend_from_slice(encoded.as_slice());
    Postings::open(held.into_bump_slice())
}

/// A kept pass whose recorded reads stayed unchanged. A pass at a previously seen address
/// after re-answering moved reads is a cache hit, but the planner did visit an affected test.
pub(crate) const fn skipped_unaffected(outcome: Outcome) -> bool {
    matches!(outcome, Outcome::Cached(Basis::Unchanged))
}

#[cfg(test)]
mod tests {
    use blaze_sim::{Broke, Config, Tape, check as sim_check, control};

    use super::*;

    fn make_item(id: u128) -> ItemKey {
        ItemKey(id + 1)
    }

    fn make_digest(seed: u64) -> ItemDigest {
        ItemDigest(Hasher::new("test item digest").part(&seed.to_le_bytes()).finish().0)
    }

    fn make_config(seed: u64) -> ConfigDigest {
        ConfigDigest(Hasher::new("test config digest").part(&seed.to_le_bytes()).finish().0)
    }

    fn make_test_id(idx: u32) -> TestId {
        TestId(Hasher::new("test id").part(&idx.to_le_bytes()).finish().0)
    }

    /// Reference brute-force oracle: computes full forward reachability from every test across all
    /// edges and checks every soundness rule independently of the CSR reverse-BFS implementation.
    fn brute_force_oracle_should_run(
        test_idx: usize,
        test_item: ItemKey,
        last_state: TestPassState,
        edges: &[(ItemKey, ItemKey)],
        changed: &[ItemKey],
        old_config: ConfigDigest,
        new_config: ConfigDigest,
        mode: TestSelectionMode,
    ) -> bool {
        let _ = test_idx;
        if mode == TestSelectionMode::ForceAll || old_config != new_config {
            return true;
        }
        match last_state {
            TestPassState::Failed | TestPassState::Unverified | TestPassState::NotKept => return true,
            TestPassState::Passed { pass_digest } if pass_digest == PassDigest::default() => return true,
            TestPassState::Passed { .. } => {}
        }
        // Forward transitive closure from `test_item`.
        let mut stack = std::vec::Vec::new();
        let mut seen = std::vec::Vec::new();
        stack.push(test_item);
        seen.push(test_item);
        while let Some(cur) = stack.pop() {
            if changed.contains(&cur) {
                return true;
            }
            for &(caller, callee) in edges {
                if caller == cur && !seen.contains(&callee) {
                    seen.push(callee);
                    stack.push(callee);
                }
            }
        }
        false
    }

    /// Rule 26: persisted `BZAC` reachability map round-trips byte-for-byte and refuses corrupt inputs.
    #[test]
    fn reachability_map_codec_round_trips_byte_for_byte_and_rejects_corrupt_bytes() {
        let alloc = blaze_own::testing::heap().alloc();
        let cfg = make_config(7);
        let mut builder = TestConeBuilder::new(alloc);
        let leaf = make_item(10);
        let mid = make_item(20);
        let test_fn = make_item(30);
        builder.add_item(leaf, make_digest(10));
        builder.add_item(mid, make_digest(20));
        builder.add_item(test_fn, make_digest(30));
        builder.add_edge(test_fn, mid);
        builder.add_edge(mid, leaf);
        let pass = compute_test_pass_digest(test_fn, cfg, &[(leaf, make_digest(10)), (mid, make_digest(20))]);
        builder.add_test(TestConeEntry {
            test_item: test_fn,
            test_id: make_test_id(0),
            suite_idx: 0,
            row_idx: 0,
            last_state: TestPassState::Passed { pass_digest: pass },
        });
        let map = builder.build(cfg, alloc);
        let bytes1 = map.encode(alloc);
        let decoded = TestReachabilityMap::decode(bytes1.as_slice(), alloc).expect("valid BZAC decode");
        let bytes2 = decoded.encode(alloc);
        assert_eq!(bytes1.as_slice(), bytes2.as_slice(), "BZAC codec must round-trip byte-for-byte");

        assert_eq!(TestReachabilityMap::decode(&[], alloc).err(), Some(ConeCodecError::Truncated));
        let mut bad_magic = bytes1.as_slice().to_vec();
        bad_magic[0] = b'X';
        assert_eq!(TestReachabilityMap::decode(&bad_magic, alloc).err(), Some(ConeCodecError::BadMagic));
        let mut bad_ver = bytes1.as_slice().to_vec();
        bad_ver[4..8].copy_from_slice(&99u32.to_le_bytes());
        assert_eq!(
            TestReachabilityMap::decode(&bad_ver, alloc).err(),
            Some(ConeCodecError::UnsupportedVersion { found: 99 })
        );
        let mut trailing = bytes1.as_slice().to_vec();
        trailing.push(0xAB);
        assert_eq!(
            TestReachabilityMap::decode(&trailing, alloc).err(),
            Some(ConeCodecError::TrailingBytes { count: 1 })
        );
    }

    /// Synthetic 200-test multi-hop call-graph DST:
    /// - 200 tests (`0..200`)
    /// - 100 mid-tier helpers (`200..300`), each called by 2 tests
    /// - 100 leaf functions (`300..400`), each called by 1 mid-tier helper (2-hop transitive chain!)
    /// - 1 shared core utility (`400`), called by a drawn subset of mid-tier helpers
    fn run_200_test_cone_case(tape: &Tape, plant: AffectedPlant) -> Result<(), Broke> {
        const NUM_TESTS: usize = 200;
        const MID_BASE: u128 = 200;
        const LEAF_BASE: u128 = 300;
        const SHARED_CORE: u128 = 400;

        let alloc = blaze_own::testing::heap().alloc();
        let old_cfg = make_config(1);
        let mut builder = TestConeBuilder::new(alloc);
        let mut edges = std::vec::Vec::new();
        let mut entries = std::vec::Vec::with_capacity(NUM_TESTS);

        for i in 0..=400u128 {
            builder.add_item(make_item(i), make_digest(u64::try_from(i).unwrap_or(0) + 1));
        }

        // Wire 200 tests -> 100 mid helpers -> 100 leaves (2-hop transitive cone: ~2 tests/leaf).
        for t in 0..NUM_TESTS {
            let t_item = make_item(t as u128);
            let mid_item = make_item(MID_BASE + (t / 2) as u128);
            let leaf_item = make_item(LEAF_BASE + (t / 2) as u128);
            builder.add_edge(t_item, mid_item);
            edges.push((t_item, mid_item));
            if t % 2 == 0 {
                builder.add_edge(mid_item, leaf_item);
                edges.push((mid_item, leaf_item));
            }
        }

        // Wire a deterministic group of mid helpers (first `shared_fanout`) into `SHARED_CORE`.
        let shared_fanout = tape.int_in(4..=40, "shared_core_mid_fanout") as usize;
        let core_item = make_item(SHARED_CORE);
        for m in 0..shared_fanout {
            let mid_item = make_item(MID_BASE + m as u128);
            builder.add_edge(mid_item, core_item);
            edges.push((mid_item, core_item));
        }

        // Draw prior pass states: mostly Passed, plus 0..=3 previously failed tests.
        let prev_failed_count = tape.int_in(0..=3, "prev_failed_count") as usize;
        let mut failed_indices = std::vec::Vec::new();
        for _ in 0..prev_failed_count {
            failed_indices.push(tape.below(NUM_TESTS as u64, "failed_test_idx") as usize);
        }

        for t in 0..NUM_TESTS {
            let t_item = make_item(t as u128);
            let last_state = if failed_indices.contains(&t) {
                TestPassState::Failed
            } else {
                let pass = compute_test_pass_digest(t_item, old_cfg, &[(t_item, make_digest(t as u64 + 1))]);
                TestPassState::Passed { pass_digest: pass }
            };
            let entry = TestConeEntry {
                test_item: t_item,
                test_id: make_test_id(u32::try_from(t).unwrap_or(0)),
                suite_idx: 0,
                row_idx: u32::try_from(t).unwrap_or(0),
                last_state,
            };
            entries.push(entry);
            builder.add_test(entry);
        }

        let map = builder.build(old_cfg, alloc);
        // Scenario kind: 0 = single leaf edit, 1 = shared core edit, 2 = config change, 3 = no edit (retry failed).
        let scenario = tape.below(4, "edit_scenario");
        let (new_cfg, changed): (ConfigDigest, std::vec::Vec<ItemKey>) = match scenario {
            0 => {
                let leaf_idx = tape.below(100, "edited_leaf_idx");
                (old_cfg, std::vec![make_item(LEAF_BASE + leaf_idx as u128)])
            }
            1 => (old_cfg, std::vec![core_item]),
            2 => (make_config(2), std::vec::Vec::new()),
            _ => (old_cfg, std::vec::Vec::new()),
        };

        let plan = compute_affected_tests(
            &map,
            new_cfg,
            changed.as_slice(),
            &[],
            TestSelectionMode::SmartAffected,
            plant,
            alloc,
        );

        // Compare every single one of the 200 tests against the brute-force run-all oracle.
        for (t, entry) in entries.iter().enumerate() {
            let expected_run = brute_force_oracle_should_run(
                t,
                entry.test_item,
                entry.last_state,
                edges.as_slice(),
                changed.as_slice(),
                old_cfg,
                new_cfg,
                TestSelectionMode::SmartAffected,
            );
            let got = plan.is_affected(entry.suite_idx, entry.row_idx);
            if got != expected_run {
                return Err(Broke::Oracle(std::format!(
                    "scenario={scenario} test={t}: affected cone decided run={got} but brute-force oracle required run={expected_run}"
                )));
            }
        }

        // Fast-path & O(|Affected|) assertions (Rule 23: test-the-cause!).
        if scenario == 0 && prev_failed_count == 0 {
            if plan.tests_skipped_unaffected <= 190 {
                return Err(Broke::Oracle(std::format!(
                    "leaf edit skipped only {} unaffected tests (expected > 190)",
                    plan.tests_skipped_unaffected
                )));
            }
            if plan.tests_executed_planned != 2 {
                return Err(Broke::Oracle(std::format!(
                    "leaf edit planned {} tests (expected exactly 2)",
                    plan.tests_executed_planned
                )));
            }
            if plan.visited_nodes > 8 {
                return Err(Broke::Oracle(std::format!(
                    "reverse BFS visited {} nodes on a 2-test leaf edit (must be O(|Affected|))",
                    plan.visited_nodes
                )));
            }
        }
        if scenario == 1 && prev_failed_count == 0 {
            let want = u64::try_from(shared_fanout * 2).unwrap_or(u64::MAX);
            if plan.tests_executed_planned != want {
                return Err(Broke::Oracle(std::format!(
                    "shared core edit planned {} tests (expected {want})",
                    plan.tests_executed_planned
                )));
            }
        }
        Ok(())
    }

    /// The invariant: over 200-test call graphs with leaf edits, shared-core edits, config edits,
    /// and previously-failed retries, `compute_affected_tests` matches the brute-force run-all
    /// oracle 100% while skipping > 190 unaffected tests in O(|Affected|) work on leaf edits.
    #[test]
    fn dst_affected_200_test_call_graph_matches_oracle() {
        sim_check(Config::cases(128), |tape| run_200_test_cone_case(tape, AffectedPlant::None));
    }

    #[test]
    fn the_oracle_catches_dropped_two_hop_reverse_edges() {
        control(
            Config::cases(128),
            AffectedPlant::None,
            AffectedPlant::DropTwoHopReverseEdges,
            "affected cone decided run=false",
            run_200_test_cone_case,
        );
    }

    #[test]
    fn the_oracle_catches_skipped_previously_failed_test() {
        control(
            Config::cases(128),
            AffectedPlant::None,
            AffectedPlant::SkipPreviouslyFailed,
            "affected cone decided run=false",
            run_200_test_cone_case,
        );
    }

    #[test]
    fn the_oracle_catches_ignored_config_digest() {
        control(
            Config::cases(128),
            AffectedPlant::None,
            AffectedPlant::IgnoreConfigDigest,
            "affected cone decided run=false",
            run_200_test_cone_case,
        );
    }

    /// Regression + Rule-21/23 planted-bug control for post-test reachability cone writeback
    /// (`TestIndex::TAG`, kind 20):
    /// 1. Saving mutated cones across edits, pass/fail flips, and reversed insertion order under
    ///    the same `(suite_id, checkout)` MUST NEVER trigger Rule-21 `StoreError::TwoValues`.
    /// 2. `load_suite_cone` MUST hit the latest cone after edits AND survive `Liveness::Reached`
    ///    GC compaction cycles (pinned via `roots::keep_test_suite`).
    /// 3. Planted control (pre-fix direct `cone_ptr_key` put without content-addressed record +
    ///    pointer): MUST fail with `StoreError::TwoValues` on `TestIndex::TAG` (kind 20).
    #[test]
    fn suite_cone_writeback_prevents_rule21_two_values_hits_across_edits_and_survives_gc() {
        use core::time::Duration;

        use blaze_cas::plain::{GRACE_NS, LEASE_NS, Liveness, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};

        use crate::store::plain_place::{Facts, after_answer, config, open, test_cx};

        let alloc = blaze_own::testing::heap().alloc();
        let open_proc = |sim: Sim, nonce: u64| {
            let mut cfg = config(
                FileName::new("store").expect("dir"),
                &StoreSettings::default(),
                Facts { boot: Some(1), nonce },
                alloc,
            );
            cfg.liveness = Liveness::Reached;
            open(sim, cfg, alloc).expect("open store")
        };

        let build_cone = |cfg_seed: u64, digest_seed: u64, passed: bool, reversed: bool| {
            let cfg = make_config(cfg_seed);
            let mut builder = TestConeBuilder::new(alloc);
            let anchor = make_item(1);
            let t0 = make_item(10);
            let t1 = make_item(11);
            let d_anchor = make_digest(digest_seed);
            let d_anchor_alt = make_digest(digest_seed + 50);
            let d0 = make_digest(digest_seed + 1);
            let d1 = make_digest(digest_seed + 2);
            // Insert duplicate `anchor` keys with distinct digests in opposite order to directly
            // exercise `TestConeBuilder::build`'s total-order digest tie-breaker.
            if reversed {
                builder.add_item(anchor, d_anchor_alt);
                builder.add_item(t1, d1);
                builder.add_item(t0, d0);
                builder.add_item(anchor, d_anchor);
                builder.add_edge(t1, anchor);
                builder.add_edge(t0, anchor);
            } else {
                builder.add_item(anchor, d_anchor);
                builder.add_item(t0, d0);
                builder.add_item(t1, d1);
                builder.add_item(anchor, d_anchor_alt);
                builder.add_edge(t0, anchor);
                builder.add_edge(t1, anchor);
            }
            let make_entry = |item, digest, row_idx| {
                let state = if passed {
                    TestPassState::Passed {
                        pass_digest: compute_test_pass_digest(item, cfg, &[(item, digest)]),
                    }
                } else {
                    TestPassState::Failed
                };
                TestConeEntry {
                    test_item: item,
                    test_id: make_test_id(row_idx),
                    suite_idx: 0,
                    row_idx,
                    last_state: state,
                }
            };
            if reversed {
                builder.add_test(make_entry(t1, d1, 1));
                builder.add_test(make_entry(t0, d0, 0));
            } else {
                builder.add_test(make_entry(t0, d0, 0));
                builder.add_test(make_entry(t1, d1, 1));
            }
            builder.build(cfg, alloc)
        };

        let suite_id = ContentId::of("test cone suite", b"ix-core/lib");
        let unrooted_suite_id = ContentId::of("test cone suite unrooted", b"ix-core/unrooted");
        let checkout = CheckoutHash(ContentId::of("test cone checkout", b"/ws/ix"));

        // 1. Save passing cone v1, commit, and verify warm load hit.
        let sim = Sim::new(42, Faults::default());
        let lent1 = open_proc(sim, 1);
        let cone_v1 = build_cone(1, 100, true, false);
        let key_v1 = save_suite_cone(&lent1, suite_id, checkout, &cone_v1, alloc).expect("save cone v1");
        after_answer(&test_cx(), &lent1, 0).expect("commit v1");
        let sim = lent1.into_store().into_driver();

        // 2. Reopen, verify load hits v1, then write mutated failing cone v2 under the SAME
        //    `(suite_id, checkout)` — must NEVER hit Rule-21 `TwoValues`!
        let lent2 = open_proc(sim, 2);
        let loaded_v1 = load_suite_cone(&lent2, suite_id, checkout, alloc)
            .expect("load v1")
            .expect("v1 cone must hit after commit");
        assert_eq!(loaded_v1.encode(alloc).as_slice(), cone_v1.encode(alloc).as_slice());

        let cone_v2 = build_cone(2, 200, false, false);
        let key_v2 = save_suite_cone(&lent2, suite_id, checkout, &cone_v2, alloc)
            .expect("mutated cone v2 under same (suite_id, checkout) must never hit Rule-21 TwoValues");
        assert_ne!(key_v1, key_v2, "distinct cone payloads must produce distinct content-addressed record keys");

        // Re-saving logically identical v2 with reversed insertion order (including duplicate
        // `ItemKey` with differing digests) must yield identical key & canonical bytes.
        let cone_v2_rev = build_cone(2, 200, false, true);
        let key_v2_rev = save_suite_cone(&lent2, suite_id, checkout, &cone_v2_rev, alloc)
            .expect("canonical re-save must succeed as Put::Same");
        assert_eq!(key_v2, key_v2_rev, "TestConeBuilder must produce insertion-order-independent canonical bytes");

        // Unrooted control (Rule 23): write an identical-shape cone WITHOUT `roots::keep_test_suite`
        // so we prove GC compaction actually sweeps unrooted cones while keeping the rooted one alive.
        let unrooted_cone = build_cone(9, 900, true, false);
        let unrooted_bytes = unrooted_cone.encode(alloc);
        let unrooted_rec_key = cone_record_key(unrooted_bytes.as_slice());
        let unrooted_ptr_key = cone_ptr_key(unrooted_suite_id, checkout);
        lent2
            .put(&unrooted_rec_key, Namespace::LOCAL, TestIndex::TAG, unrooted_bytes.as_slice())
            .expect("put unrooted cone");
        lent2
            .point(TestIndex::TAG, &unrooted_ptr_key, &unrooted_rec_key)
            .expect("point unrooted cone");

        after_answer(&test_cx(), &lent2, 0).expect("commit v2");
        let mut sim = lent2.into_store().into_driver();

        // 3. Run two full `Liveness::Reached` GC compaction rounds past lease + grace and prove
        //    the rooted cone survives while the unrooted control is swept.
        sim.advance(Duration::from_nanos(LEASE_NS.max(GRACE_NS)) + Duration::from_secs(60));
        let gc1 = open_proc(sim, 3);
        let _ = gc1.compact_foreground(32).expect("gc1");
        let mut sim = gc1.into_store().into_driver();
        sim.advance(Duration::from_nanos(GRACE_NS) + Duration::from_secs(60));
        let gc2 = open_proc(sim, 4);
        let _ = gc2.compact_foreground(32).expect("gc2");
        let sim = gc2.into_store().into_driver();

        let lent3 = open_proc(sim, 5);
        let loaded_v2 = load_suite_cone(&lent3, suite_id, checkout, alloc)
            .expect("load v2 after GC")
            .expect("latest rooted suite cone must survive Liveness::Reached GC compaction");
        assert_eq!(loaded_v2.encode(alloc).as_slice(), cone_v2.encode(alloc).as_slice());
        assert!(
            load_suite_cone(&lent3, unrooted_suite_id, checkout, alloc)
                .expect("load unrooted control after GC")
                .is_none(),
            "unrooted control cone must be swept by Liveness::Reached GC (proving roots::keep_test_suite is load-bearing)",
        );

        // 4. Planted-bug control (Rule 23): writing two different cone payloads across runs
        //    directly under a static `(suite_id, checkout)` key (pre-fix design) MUST fail with
        //    Rule-21 `TwoValues` on `TestIndex::TAG` (kind 20).
        let direct_key = CasKey(Hasher::new("planted direct cone key").id(&suite_id).id(&checkout.0).finish());
        let bytes_v1 = cone_v1.encode(alloc);
        let bytes_v2 = cone_v2.encode(alloc);
        lent3
            .put(&direct_key, Namespace::LOCAL, TestIndex::TAG, bytes_v1.as_slice())
            .expect("initial direct put");
        after_answer(&test_cx(), &lent3, 0).expect("commit planted v1");
        let sim = lent3.into_store().into_driver();
        let lent4 = open_proc(sim, 6);
        let conflict = lent4.put(&direct_key, Namespace::LOCAL, TestIndex::TAG, bytes_v2.as_slice());
        match conflict {
            Err(LentError::TwoValues { two, .. }) => {
                assert_eq!(two.tag, TestIndex::TAG, "planted conflict must report TestIndex::TAG (kind 20)");
            }
            other => panic!("planted direct-key control must fail with Rule-21 TwoValues on kind 20, got {other:?}"),
        }
    }
}
