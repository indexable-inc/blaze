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
//!    `ReverseEdgeCsr` touching only nodes reachable from the changed set. Before skipping,
//!    separately verify the full sorted dependency cone of each candidate pass.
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

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate alloc;
#[cfg(test)]
extern crate std;

use core::alloc::Allocator;
use core::fmt;

use blaze_cas::Key as CasKey;
use blaze_cas::plain::{Lent, LentError, Namespace};
use blaze_cli_cmd::test_args::TestSelectionMode;
use blaze_core::Driver;
use blaze_ids::{ContentId, Hasher};
use blaze_keyed::kind::{Kind as _, TestIndex};
use blaze_own::{Alloc, Bump};
use blaze_run::TestId;
use blaze_run::plan::{Basis, Outcome};
use blaze_run::postings::{self, Ask, Postings, PostingsError};
use blaze_tool_rt::guarded::{Scratch, dedup_sorted, dedup_sorted_by_key};
use blaze_typeck::ItemKey;

/// Magic header for canonical `TestReachabilityMap` CAS records (`BZAC`).
pub const CONE_MAGIC: [u8; 4] = *b"BZAC";
/// Binary format version of `BZAC` records.
pub const CONE_VERSION: u32 = 1;
/// Hard cap on decoded nodes/edges/tests per suite record to prevent hostile OOM (rule 18).
const MAX_CONE_NODES: usize = 1 << 20;
const MAX_CONE_EDGES: usize = 1 << 22;
const MAX_CONE_TESTS: usize = 1 << 19;

// Every node has a key, digest and CSR offset. The final offset follows the nodes.
fn cone_payload_len(nodes: usize, edges: usize, tests: usize) -> usize {
    nodes.saturating_mul(16 + 32 + 4)
        .saturating_add(4)
        .saturating_add(edges.saturating_mul(4))
        .saturating_add(tests.saturating_mul(16 + 32 + 4 + 4 + 1 + 32))
}

const CONE_PTR_KEY_DOMAIN: &str = "blaze test affected cone ptr 1";
const CONE_RECORD_KEY_DOMAIN: &str = "blaze test affected cone record 1";
const CONE_ROOT_ID_DOMAIN: &str = "blaze test affected cone root 1";
const PASS_DIGEST_DOMAIN: &str = "blaze test affected pass digest 1";

/// Content digest for a single item (`ItemBodyHash` + `ItemSigHash` + `CodeRecord` identity).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct ItemDigest(pub [u8; 32]);

/// Content digest covering crate config, features, target, edition, env facts, grants, and tools.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct ConfigDigest(pub [u8; 32]);

/// Content digest proving a test passed against a specific `(test_item, config_digest, cone_digests)`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct PassDigest(pub [u8; 32]);

/// Last recorded execution verdict of a test entry in [`TestReachabilityMap`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TestPassState {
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
pub enum AffectReason {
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
pub struct TestConeEntry {
    pub test_item: ItemKey,
    pub test_id: TestId,
    pub suite_idx: u32,
    pub row_idx: u32,
    pub last_state: TestPassState,
}

impl TestConeEntry {
    fn identity(&self) -> (u32, u32) {
        (self.suite_idx, self.row_idx)
    }
}

/// Compact Compressed Sparse Row (CSR) reverse adjacency graph: `callee_node -> sorted callers`.
pub struct ReverseEdgeCsr<'a> {
    /// Length `node_count + 1`; callers of node `u` live at `callers[offsets[u]..offsets[u + 1]]`.
    pub offsets: Scratch<'a, u32>,
    /// Sorted, deduplicated caller dense node indices for each callee node.
    pub callers: Scratch<'a, u32>,
}

impl ReverseEdgeCsr<'_> {
    #[inline]
    pub fn callers_of(&self, callee_node: u32) -> &[u32] {
        let Ok(idx) = usize::try_from(callee_node) else { return &[] };
        let (Some(&start), Some(&end)) = (self.offsets.get(idx), self.offsets.get(idx + 1)) else {
            return &[];
        };
        let (Ok(s), Ok(e)) = (usize::try_from(start), usize::try_from(end)) else { return &[] };
        self.callers.get(s..e).unwrap_or(&[])
    }
}

/// Content-addressed test-to-item reachability map for a suite or workspace snapshot.
pub struct TestReachabilityMap<'a> {
    pub config_digest: ConfigDigest,
    /// Strictly sorted, deduplicated item keys; dense node index `i` identifies `node_items[i]`.
    pub node_items: Scratch<'a, ItemKey>,
    /// Parallel to `node_items`: last verified digest of each node.
    pub node_digests: Scratch<'a, ItemDigest>,
    /// Reverse CSR (`callee_node -> caller_nodes`) for $O(|Affected|)$ reverse transitive closure.
    pub reverse_csr: ReverseEdgeCsr<'a>,
    /// Strictly sorted by `(suite_idx, row_idx)`.
    pub tests: Scratch<'a, TestConeEntry>,
}

#[cfg(test)]
impl<'a> TestReachabilityMap<'a> {
    pub fn empty(config_digest: ConfigDigest, alloc: Alloc<'a>) -> Self {
        let mut offsets = with alloc = alloc { Scratch::with_capacity(1) };
        with alloc = alloc { offsets.push(0); }
        Self {
            config_digest,
            node_items: with alloc = alloc { Scratch::new() },
            node_digests: with alloc = alloc { Scratch::new() },
            reverse_csr: ReverseEdgeCsr { offsets, callers: with alloc = alloc { Scratch::new() } },
            tests: with alloc = alloc { Scratch::new() },
        }
    }
}

impl<'a> TestReachabilityMap<'a> {
    #[inline]
    pub fn node_of(&self, item: ItemKey) -> Option<u32> {
        let idx = self.node_items.binary_search_by_key(&item.0, |k| k.0).ok()?;
        u32::try_from(idx).ok()
    }

    #[inline]
    pub fn digest_of(&self, node: u32) -> Option<ItemDigest> {
        let idx = usize::try_from(node).ok()?;
        self.node_digests.get(idx).copied()
    }

    /// Encodes this map into canonical deterministic `BZAC` v1 bytes.
    pub fn encode<'b>(&self) -> Scratch<'b, u8> using alloc: Alloc<'b> {
        let node_count = u32::try_from(self.node_items.len()).unwrap_or(u32::MAX);
        let edge_count = u32::try_from(self.reverse_csr.callers.len()).unwrap_or(u32::MAX);
        let test_count = u32::try_from(self.tests.len()).unwrap_or(u32::MAX);
        let payload = cone_payload_len(self.node_items.len(), self.reverse_csr.callers.len(), self.tests.len());
        let mut out = Scratch::with_capacity(52usize.saturating_add(payload));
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
    pub fn decode(bytes: &[u8]) -> Result<Self, ConeCodecError> using alloc: Alloc<'a> {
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
        if cursor.remaining() < cone_payload_len(node_count, edge_count, test_count) {
            return Err(ConeCodecError::Truncated);
        }

        let mut node_items = Scratch::with_capacity(node_count);
        let mut node_digests = Scratch::with_capacity(node_count);
        let mut prev_item: Option<u128> = None;
        for _ in 0..node_count {
            let raw = u128::from_le_bytes(cursor.take_array::<16>()?);
            if prev_item.map_or(false, |prev| raw <= prev) {
                return Err(ConeCodecError::UnsortedNodes);
            }
            prev_item = Some(raw);
            let digest = ItemDigest(cursor.take_array::<32>()?);
            node_items.push(ItemKey(raw));
            node_digests.push(digest);
        }

        let mut offsets = Scratch::with_capacity(node_count + 1);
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

        let mut callers = Scratch::with_capacity(edge_count);
        let node_count_u32 = u32::try_from(node_count).map_err(|_| ConeCodecError::LimitExceeded { what: "nodes" })?;
        let mut start = 0;
        for &end in offsets.iter().skip(1) {
            let mut previous = None;
            for _ in start..end {
                let caller = cursor.take_u32()?;
                if caller >= node_count_u32 || previous.is_some_and(|prev| caller <= prev) {
                    return Err(ConeCodecError::CorruptCsr);
                }
                callers.push(caller);
                previous = Some(caller);
            }
            start = end;
        }

        let mut tests = Scratch::with_capacity(test_count);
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
            if tag != 1 && digest_bytes != [0; 32] {
                return Err(ConeCodecError::NonzeroPadding);
            }
            if node_items.binary_search(&test_item).is_err() {
                return Err(ConeCodecError::MissingTestNode);
            }
            let entry = TestConeEntry { test_item, test_id, suite_idx, row_idx, last_state };
            if tests.last().is_some_and(|prev: &TestConeEntry| prev.identity() >= entry.identity()) {
                return Err(ConeCodecError::UnsortedTests);
            }
            tests.push(entry);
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
pub enum ConeCodecError {
    Truncated,
    BadMagic,
    UnsupportedVersion { found: u32 },
    LimitExceeded { what: &'static str },
    UnsortedNodes,
    UnsortedTests,
    MissingTestNode,
    NonzeroPadding,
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
            ConeCodecError::UnsortedTests => f.write_str("affected-test identities are not strictly sorted"),
            ConeCodecError::MissingTestNode => f.write_str("affected-test item is missing from the cone"),
            ConeCodecError::NonzeroPadding => f.write_str("non-passing test has nonzero pass digest bytes"),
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
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<ByteCursor<'_>>() == 16);

impl<'a> ByteCursor<'a> {
    const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes }
    }

    const fn remaining(&self) -> usize {
        self.bytes.len()
    }

    fn take_u8(&mut self) -> Result<u8, ConeCodecError> {
        let (&b, rest) = self.bytes.split_first().ok_or(ConeCodecError::Truncated)?;
        self.bytes = rest;
        Ok(b)
    }

    fn take_u32(&mut self) -> Result<u32, ConeCodecError> {
        Ok(u32::from_le_bytes(self.take_array::<4>()?))
    }

    fn take_array<const N: usize>(&mut self) -> Result<[u8; N], ConeCodecError> {
        let slice = self.bytes.get(..N).ok_or(ConeCodecError::Truncated)?;
        self.bytes = self.bytes.get(N..).ok_or(ConeCodecError::Truncated)?;
        let mut arr = [0u8; N];
        arr.copy_from_slice(slice);
        Ok(arr)
    }
}

/// Deterministic builder for [`TestReachabilityMap`].
pub struct TestConeBuilder<'a> {
    alloc: Alloc<'a>,
    items: Scratch<'a, (ItemKey, ItemDigest)>,
    edges: Scratch<'a, (ItemKey, ItemKey)>,
    tests: Scratch<'a, TestConeEntry>,
}

impl<'a> TestConeBuilder<'a> {
    pub fn new(alloc: Alloc<'a>) -> Self {
        Self {
            alloc,
            items: with alloc = alloc { Scratch::new() },
            edges: with alloc = alloc { Scratch::new() },
            tests: with alloc = alloc { Scratch::new() },
        }
    }

    pub fn add_item(&mut self, item: ItemKey, digest: ItemDigest) {
        with alloc = self.alloc { self.items.push((item, digest)); }
    }

    /// Records a directed dependency edge `caller -> callee`.
    pub fn add_edge(&mut self, caller: ItemKey, callee: ItemKey) {
        if caller != callee {
            with alloc = self.alloc { self.edges.push((caller, callee)); }
        }
    }

    pub fn add_test(&mut self, entry: TestConeEntry) {
        with alloc = self.alloc { self.tests.push(entry); }
    }

    /// Builds a canonically sorted, deduplicated [`TestReachabilityMap`] with dense reverse CSR.
    pub fn build(mut self, config_digest: ConfigDigest, alloc: Alloc<'a>) -> TestReachabilityMap<'a> {
        // Ensure every item referenced in edges or tests has a node slot even if not explicitly added.
        let extra_len = self.edges.len().saturating_mul(2).saturating_add(self.tests.len());
        let mut all_items: Scratch<'a, (ItemKey, ItemDigest, bool)> =
            with alloc = alloc { Scratch::with_capacity(self.items.len().saturating_add(extra_len)) };
        for &(item, digest) in self.items.iter() {
            with alloc = alloc { all_items.push((item, digest, true)); }
        }
        for &(caller, callee) in self.edges.iter() {
            with alloc = alloc { all_items.push((caller, ItemDigest::default(), false)); }
            with alloc = alloc { all_items.push((callee, ItemDigest::default(), false)); }
        }
        for entry in self.tests.iter() {
            with alloc = alloc { all_items.push((entry.test_item, ItemDigest::default(), false)); }
        }
        // Explicit digests sort before synthetic placeholders (`true > false` -> descending bool),
        // with digest tie-breaking for total-order determinism regardless of insertion order.
        all_items.sort_unstable_by(|a, b| {
            a.0.0
                .cmp(&b.0.0)
                .then_with(|| b.2.cmp(&a.2))
                .then_with(|| a.1.0.cmp(&b.1.0))
        });

        let mut node_items = with alloc = alloc { Scratch::new() };
        let mut node_digests = with alloc = alloc { Scratch::new() };
        for &(item, digest, _) in all_items.iter() {
            if node_items.last().copied() == Some(item) {
                continue;
            }
            with alloc = alloc { node_items.push(item); }
            with alloc = alloc { node_digests.push(digest); }
        }

        let node_count = node_items.len();
        // Reverse pairs: (callee_node, caller_node).
        let mut rev_pairs: Scratch<'a, (u32, u32)> = with alloc = alloc { Scratch::with_capacity(self.edges.len()) };
        for &(caller, callee) in self.edges.iter() {
            if let (Ok(c_idx), Ok(t_idx)) = (
                node_items.binary_search_by_key(&caller.0, |k| k.0),
                node_items.binary_search_by_key(&callee.0, |k| k.0),
            ) {
                if let (Ok(c_u32), Ok(t_u32)) = (u32::try_from(c_idx), u32::try_from(t_idx)) {
                    with alloc = alloc { rev_pairs.push((t_u32, c_u32)); }
                }
            }
        }
        rev_pairs.sort_unstable();
        dedup_sorted(&mut rev_pairs);

        let mut offsets = with alloc = alloc { Scratch::with_capacity(node_count + 1) };
        let mut callers = with alloc = alloc { Scratch::with_capacity(rev_pairs.len()) };
        with alloc = alloc { offsets.push(0u32); }
        let mut cursor = 0usize;
        for callee in 0..node_count {
            let callee_u32 = u32::try_from(callee).unwrap_or(u32::MAX);
            while let Some(&(t, c)) = rev_pairs.get(cursor) {
                if t != callee_u32 {
                    break;
                }
                with alloc = alloc { callers.push(c); }
                cursor += 1;
            }
            with alloc = alloc { offsets.push(u32::try_from(callers.len()).unwrap_or(u32::MAX)); }
        }

        self.tests.sort_unstable_by_key(|entry| (entry.identity(), entry.test_item, entry.test_id.0));
        for group in self.tests.as_mut_slice().chunk_by_mut(|a, b| a.identity() == b.identity()) {
            if let Some((first, rest)) = group.split_first_mut() {
                if rest.iter().any(|other| *other != *first) {
                    first.last_state = TestPassState::Unverified;
                }
            }
        }
        dedup_sorted_by_key(&mut self.tests, TestConeEntry::identity);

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
pub fn compute_test_pass_digest(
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
pub struct AffectedDecision {
    pub test_item: ItemKey,
    pub test_id: TestId,
    pub suite_idx: u32,
    pub row_idx: u32,
    pub run: bool,
    pub reason: AffectReason,
}

/// Complete affected-test execution plan returned by [`compute_affected_tests`].
#[must_use]
pub struct AffectedPlan<'a> {
    pub decisions: Scratch<'a, AffectedDecision>,
    pub tests_executed_planned: u64,
    pub tests_skipped_unaffected: u64,
    pub visited_nodes: u64,
    pub reverse_edges_traversed: u64,
}

impl AffectedPlan<'_> {
    pub fn is_affected(&self, suite_idx: u32, row_idx: u32) -> bool {
        match self.decisions.binary_search_by_key(&(suite_idx, row_idx), |d| (d.suite_idx, d.row_idx)) {
            Ok(at) => self.decisions.get(at).is_none_or(|d| d.run),
            Err(_) => true,
        }
    }

    #[cfg(test)]
    pub fn should_skip_unaffected(&self, test_id: TestId) -> bool {
        self.decisions
            .iter()
            .find(|d| d.test_id == test_id)
            .is_some_and(|d| !d.run && d.reason == AffectReason::UnaffectedSkipped)
    }

    #[cfg(test)]
    pub fn decision_for(&self, test_id: TestId) -> Option<AffectedDecision> {
        self.decisions.iter().find(|d| d.test_id == test_id).copied()
    }
}

/// Planted-bug switches strictly for `blaze-sim` oracle control tests (rules 43, 53).
#[cfg(any(test, feature = "test-support"))]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AffectedPlant {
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
    bits.get(idx / 64).map_or(false, |&word| (word & (1u64 << (idx % 64))) != 0)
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

/// Transpose once for all pass checks. Each row end becomes its start as callees are inserted.
struct ForwardCone<'a> {
    offsets: Scratch<'a, usize>,
    callees: Scratch<'a, usize>,
    seen: Scratch<'a, usize>,
    queue: Scratch<'a, usize>,
    items: Scratch<'a, (ItemKey, ItemDigest)>,
}

impl<'a> ForwardCone<'a> {
    fn new(map: &TestReachabilityMap<'_>) -> Option<Self> using alloc: Alloc<'a> {
        let count = map.node_items.len();
        let reverse = &map.reverse_csr;
        if reverse.offsets.len() != count.checked_add(1)? || reverse.offsets.first() != Some(&0) {
            return None;
        }
        let mut offsets = Scratch::new();
        offsets.resize(count, 0usize);
        for &caller in reverse.callers.iter() {
            let Ok(idx) = usize::try_from(caller) else { return None };
            *offsets.get_mut(idx)? += 1;
        }
        let mut end = 0;
        for offset in offsets.iter_mut() {
            end += *offset;
            *offset = end;
        }
        offsets.push(end);
        let mut callees = Scratch::new();
        callees.resize(end, 0usize);
        let mut start = 0;
        for (callee, &limit) in reverse.offsets.iter().skip(1).enumerate() {
            let Ok(limit) = usize::try_from(limit) else { return None };
            for &caller in reverse.callers.get(start..limit)? {
                let Ok(idx) = usize::try_from(caller) else { return None };
                let slot = offsets.get_mut(idx)?;
                *slot = slot.checked_sub(1)?;
                *callees.get_mut(*slot)? = callee;
            }
            start = limit;
        }
        if start != end {
            return None;
        }
        let mut seen = Scratch::new();
        seen.resize(count, usize::MAX);
        Some(Self { offsets, callees, seen, queue: Scratch::new(), items: Scratch::new() })
    }

    fn digest(
        &mut self,
        map: &TestReachabilityMap<'_>,
        root: usize,
        generation: usize,
    ) -> Option<PassDigest> using alloc: Alloc<'a> {
        self.queue.clear();
        self.items.clear();
        self.queue.push(root);
        *self.seen.get_mut(root)? = generation;
        let mut head = 0;
        while let Some(&node) = self.queue.get(head) {
            head += 1;
            let digest = *map.node_digests.get(node)?;
            if digest == ItemDigest::default() {
                return None;
            }
            self.items.push((*map.node_items.get(node)?, digest));
            let start = *self.offsets.get(node)?;
            let end = *self.offsets.get(node + 1)?;
            for &callee in self.callees.get(start..end)? {
                let stamp = self.seen.get_mut(callee)?;
                if *stamp != generation {
                    *stamp = generation;
                    self.queue.push(callee);
                }
            }
        }
        self.items.sort_unstable_by_key(|pair| pair.0);
        Some(compute_test_pass_digest(*map.node_items.get(root)?, map.config_digest, self.items.as_slice()))
    }
}

/// Mark changed cones by reverse BFS, then verify candidate passes against their dependencies.
pub fn compute_affected_tests<'a>(
    map: &TestReachabilityMap<'_>,
    current_config: ConfigDigest,
    changed_items: &[ItemKey],
    current_item_digests: &[(ItemKey, ItemDigest)],
    mode: TestSelectionMode,
    alloc: Alloc<'a>,
) -> AffectedPlan<'a> {
    compute_affected_tests_inner(
        map,
        current_config,
        changed_items,
        current_item_digests,
        mode,
        #[cfg(any(test, feature = "test-support"))]
        AffectedPlant::None,
        alloc,
    )
}

/// Fault injection for the cone and CLI JIT simulation oracles.
#[cfg(any(test, feature = "test-support"))]
#[inline]
pub fn compute_affected_tests_with_plant<'a>(
    map: &TestReachabilityMap<'_>,
    current_config: ConfigDigest,
    changed_items: &[ItemKey],
    current_item_digests: &[(ItemKey, ItemDigest)],
    mode: TestSelectionMode,
    plant: AffectedPlant,
    alloc: Alloc<'a>,
) -> AffectedPlan<'a> {
    compute_affected_tests_inner(map, current_config, changed_items, current_item_digests, mode, plant, alloc)
}

fn compute_affected_tests_inner<'a>(
    map: &TestReachabilityMap<'_>,
    current_config: ConfigDigest,
    changed_items: &[ItemKey],
    current_item_digests: &[(ItemKey, ItemDigest)],
    mode: TestSelectionMode,
    #[cfg(any(test, feature = "test-support"))] plant: AffectedPlant,
    alloc: Alloc<'a>,
) -> AffectedPlan<'a> {
    let mut decisions = with alloc = alloc { Scratch::with_capacity(map.tests.len()) };

    if mode == TestSelectionMode::ForceAll {
        let mut executed = 0u64;
        for entry in map.tests.iter() {
            with alloc = alloc {
                decisions.push(AffectedDecision {
                    test_item: entry.test_item,
                    test_id: entry.test_id,
                    suite_idx: entry.suite_idx,
                    row_idx: entry.row_idx,
                    run: true,
                    reason: AffectReason::ForceAll,
                });
            }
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

    let config_changed = current_config != map.config_digest;
    #[cfg(any(test, feature = "test-support"))]
    let config_changed = config_changed && plant != AffectedPlant::IgnoreConfigDigest;

    if config_changed {
        let mut executed = 0u64;
        for entry in map.tests.iter() {
            with alloc = alloc {
                decisions.push(AffectedDecision {
                    test_item: entry.test_item,
                    test_id: entry.test_id,
                    suite_idx: entry.suite_idx,
                    row_idx: entry.row_idx,
                    run: true,
                    reason: AffectReason::ConfigChanged,
                });
            }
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
    let word_count = (node_count / 64 + usize::from(node_count % 64 != 0)).max(1);
    let mut direct_bits: Scratch<'a, u64> = with alloc = alloc { Scratch::with_capacity(word_count) };
    with alloc = alloc { direct_bits.resize(word_count, 0); }
    let mut visited_bits: Scratch<'a, u64> = with alloc = alloc { Scratch::with_capacity(word_count) };
    with alloc = alloc { visited_bits.resize(word_count, 0); }

    // Queue entries: (dense_node_idx, hop_depth).
    let mut queue: Scratch<'a, (u32, u32)> = with alloc = alloc { Scratch::new() };
    let mut unknown_changed = false;

    for &item in changed_items {
        if let Some(node) = map.node_of(item) {
            let idx = usize::try_from(node).unwrap_or(usize::MAX);
            bit_set(direct_bits.as_mut_slice(), idx);
            if bit_set(visited_bits.as_mut_slice(), idx) {
                with alloc = alloc { queue.push((node, 0)); }
            }
        } else {
            unknown_changed = true;
        }
    }
    for &(item, digest) in current_item_digests {
        if let Some(node) = map.node_of(item).filter(|&node| map.digest_of(node) != Some(digest)) {
            let idx = usize::try_from(node).unwrap_or(usize::MAX);
            bit_set(direct_bits.as_mut_slice(), idx);
            if bit_set(visited_bits.as_mut_slice(), idx) {
                with alloc = alloc { queue.push((node, 0)); }
            }
        }
    }

    let mut head = 0usize;
    let mut visited_nodes = u64::try_from(queue.len()).unwrap_or(u64::MAX);
    let mut reverse_edges_traversed = 0u64;
    while let Some(&(node, depth)) = queue.get(head) {
        head += 1;
        #[cfg(any(test, feature = "test-support"))]
        if plant == AffectedPlant::DropTwoHopReverseEdges && depth >= 1 {
            continue;
        }
        let next_depth = depth.saturating_add(1);
        for &caller in map.reverse_csr.callers_of(node) {
            reverse_edges_traversed = reverse_edges_traversed.saturating_add(1);
            let idx = usize::try_from(caller).unwrap_or(usize::MAX);
            if bit_set(visited_bits.as_mut_slice(), idx) {
                visited_nodes = visited_nodes.saturating_add(1);
                with alloc = alloc { queue.push((caller, next_depth)); }
            }
        }
    }

    let mut executed = 0u64;
    let mut skipped = 0u64;
    // All differing current digests and config changes already force execution above.
    // The remaining candidates therefore use the recorded digests as their current values.
    let mut forward = with alloc = alloc { ForwardCone::new(map) };
    for (generation, entry) in map.tests.iter().enumerate() {
        let (run, reason) = match map.node_of(entry.test_item) {
            None if matches!(entry.last_state, TestPassState::Passed { .. }) => (true, AffectReason::PassDigestMismatch),
            None => (true, if unknown_changed { AffectReason::OwnBodyChanged } else { AffectReason::Unverified }),
            Some(node) => {
                let idx = usize::try_from(node).unwrap_or(usize::MAX);
                if bit_get(direct_bits.as_slice(), idx) {
                    (true, AffectReason::OwnBodyChanged)
                } else if bit_get(visited_bits.as_slice(), idx) {
                    (true, AffectReason::TransitiveCalleeChanged)
                } else {
                    match entry.last_state {
                        TestPassState::Passed { pass_digest } => {
                            let expected = forward.as_mut().and_then(|cone| {
                                with alloc = alloc { cone.digest(map, idx, generation) }
                            });
                            if pass_digest != PassDigest::default() && expected == Some(pass_digest) {
                                (false, AffectReason::UnaffectedSkipped)
                            } else {
                                (true, AffectReason::PassDigestMismatch)
                            }
                        }
                        #[cfg(any(test, feature = "test-support"))]
                        TestPassState::Failed if plant == AffectedPlant::SkipPreviouslyFailed => {
                            (false, AffectReason::UnaffectedSkipped)
                        }
                        TestPassState::Failed => (true, AffectReason::PreviouslyFailed),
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
        with alloc = alloc {
            decisions.push(AffectedDecision {
                test_item: entry.test_item,
                test_id: entry.test_id,
                suite_idx: entry.suite_idx,
                row_idx: entry.row_idx,
                run,
                reason,
            });
        }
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
pub fn cone_ptr_key(suite_id: ContentId, checkout: ContentId) -> CasKey {
    let mut h = Hasher::new(CONE_PTR_KEY_DOMAIN);
    h.id(&suite_id).id(&checkout);
    CasKey(h.finish())
}

/// Computes the immutable content-addressed record key for canonical `BZAC` bytes (Rule 21:
/// keying the record by its exact payload bytes makes `TwoValues` conflicts under `TestIndex::TAG`
/// impossible by construction across edits, pass/fail flips, and suite reorderings).
pub fn cone_record_key(encoded: &[u8]) -> CasKey {
    CasKey(ContentId::of(CONE_RECORD_KEY_DOMAIN, encoded))
}

/// Computes the GC root id pinning `[cone_ptr_key, cone_record_key]` under `TestSuite` lifetime,
/// disjoint from `TestCache::suite_root_id`.
pub fn cone_root_id(suite_id: ContentId, checkout: ContentId) -> ContentId {
    let mut h = Hasher::new(CONE_ROOT_ID_DOMAIN);
    h.id(&suite_id).id(&checkout);
    h.finish()
}

/// Loads the latest persisted `BZAC` reachability map for `(suite_id, checkout)` via its
/// mutable `TestIndex::TAG` pointer in `Lent`.
/// Returns `Ok(None)` when absent, evicted (`TargetGone`), or when bytes fail schema validation
/// (triggering a sound rebuild).
pub fn load_suite_cone<'a, D: Driver, A: Allocator + Clone>(
    lent: &Lent<D, A>,
    suite_id: ContentId,
    checkout: ContentId,
    alloc: Alloc<'a>,
) -> Result<Option<TestReachabilityMap<'a>>, LentError> {
    match load_suite_cone_checked(lent, suite_id, checkout, alloc)? {
        LoadedCone::Hit(map) => Ok(Some(map)),
        LoadedCone::Missing => Ok(None),
        // No invalid cone can justify skipping a test. Force a rebuild for every codec failure.
        LoadedCone::Corrupt(_cause) => Ok(None),
    }
}

/// The cone available for selection, or why it needs rebuilding.
pub enum LoadedCone<'a> {
    Hit(TestReachabilityMap<'a>),
    Missing,
    Corrupt(ConeCodecError),
}

/// Preserves the decode failure for callers that distinguish a corrupt record from a miss.
pub fn load_suite_cone_checked<'a, D: Driver, A: Allocator + Clone>(
    lent: &Lent<D, A>,
    suite_id: ContentId,
    checkout: ContentId,
    alloc: Alloc<'a>,
) -> Result<LoadedCone<'a>, LentError> {
    let ptr_key = cone_ptr_key(suite_id, checkout);
    let record_key = match lent.pointed(TestIndex::TAG, &ptr_key) {
        Ok(Some(key)) => key,
        Ok(None) | Err(LentError::TargetGone { .. }) => return Ok(LoadedCone::Missing),
        Err(why) => return Err(why),
    };
    let Some(record) = lent.get(&record_key)? else {
        return Ok(LoadedCone::Missing);
    };
    if record.tag != TestIndex::TAG {
        return Ok(LoadedCone::Missing);
    }
    let decoded = with alloc = alloc { TestReachabilityMap::decode(record.bytes) };
    Ok(match decoded {
        Ok(map) => LoadedCone::Hit(map),
        Err(cause) => LoadedCone::Corrupt(cause),
    })
}

/// Stores the canonical record and advances its mutable pointer.
/// The caller must pin the returned [pointer, record] keys under the suite root.
pub fn save_suite_cone_unrooted<D: Driver, A: Allocator + Clone>(
    lent: &Lent<D, A>,
    suite_id: ContentId,
    checkout: ContentId,
    map: &TestReachabilityMap<'_>,
    alloc: Alloc<'_>,
) -> Result<[CasKey; 2], LentError> {
    let encoded = with alloc = alloc { map.encode() };
    let record_key = cone_record_key(encoded.as_slice());
    let ptr_key = cone_ptr_key(suite_id, checkout);
    lent.put(&record_key, Namespace::LOCAL, TestIndex::TAG, encoded.as_slice())?;
    lent.point(TestIndex::TAG, &ptr_key, &record_key)?;
    Ok([ptr_key, record_key])
}

/// A suite's postings map each observed function or read to every test whose pass depended
/// on it. When there are several suites, combine only the postings for asks that moved.
/// The returned index also includes rows excluded by filters so their old passes can be
/// marked unsettled before advancing the snapshot.
pub fn moved_postings<'a>(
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
        [_, _, ..] => {}
    }
    let alloc = bump.alloc();
    let mut pairs: Scratch<'a, (Ask, TestId)> = with alloc = alloc { Scratch::new() };
    // Postings::tests_of writes to its allocator-parameterized output buffer.
    let mut named = blaze_own::Vec::new_in(alloc);
    for &ask in moved {
        for postings in suites {
            named.clear();
            postings.tests_of(ask, &mut named);
            with alloc = alloc {
                pairs.extend_from_iter(named.iter().map(|&test| (ask, test)));
            }
        }
    }
    if pairs.is_empty() {
        return Ok(Postings::EMPTY);
    }
    let encoded = postings::encode(pairs.as_slice(), alloc)?;
    Postings::open(bump.alloc_slice_copy(encoded.as_slice()))
}

/// A kept pass whose recorded reads stayed unchanged. A pass at a previously seen address
/// after re-answering moved reads is a cache hit, but the planner did visit an affected test.
pub const fn skipped_unaffected(outcome: Outcome) -> bool {
    matches!(outcome, Outcome::Cached(Basis::Unchanged))
}

#[cfg(test)]
mod tests {
    use blaze_sim::{Broke, Config, Tape, check as sim_check, control};

    use super::{
        AffectReason, AffectedPlant, ConeCodecError, ConfigDigest, Hasher, ItemDigest, ItemKey, PassDigest,
        TestConeBuilder, TestConeEntry, TestId, TestPassState, TestReachabilityMap,
        TestSelectionMode, compute_affected_tests_with_plant, compute_test_pass_digest,
    };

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
        map: &TestReachabilityMap<'_>,
        test_item: ItemKey,
        last_state: TestPassState,
        edges: &[(ItemKey, ItemKey)],
        changed: &[ItemKey],
        old_config: ConfigDigest,
        new_config: ConfigDigest,
        mode: TestSelectionMode,
    ) -> bool {
        if mode == TestSelectionMode::ForceAll || old_config != new_config {
            return true;
        }
        let TestPassState::Passed { pass_digest } = last_state else { return true };
        // Forward transitive closure from `test_item`.
        let mut stack = alloc::vec::Vec::new();
        let mut seen = alloc::vec::Vec::new();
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
        seen.sort_unstable();
        let mut items = alloc::vec::Vec::new();
        for item in seen {
            let Some(digest) = map.node_of(item).and_then(|node| map.digest_of(node)) else { return true };
            if digest == ItemDigest::default() {
                return true;
            }
            items.push((item, digest));
        }
        pass_digest == PassDigest::default() || pass_digest != compute_test_pass_digest(test_item, new_config, &items)
    }

    #[test]
    fn only_complete_matching_passes_survive_duplicate_rows_and_cycles() {
        let alloc = blaze_own::testing::heap().alloc();
        let cfg = make_config(1);
        let root = make_item(1);
        let leaf = make_item(0);
        let items = [(leaf, make_digest(0)), (root, make_digest(1))];
        let pass_digest = compute_test_pass_digest(root, cfg, &items);
        let entry = TestConeEntry {
            test_item: root,
            test_id: make_test_id(0),
            suite_idx: 1,
            row_idx: 0,
            last_state: TestPassState::Passed { pass_digest },
        };
        let mut builder = TestConeBuilder::new(alloc);
        for (item, digest) in items {
            builder.add_item(item, digest);
        }
        builder.add_edge(root, leaf);
        builder.add_edge(leaf, root);
        builder.add_test(entry);
        builder.add_test(entry);
        builder.add_test(TestConeEntry { row_idx: 1, ..entry });
        builder.add_test(TestConeEntry { row_idx: 1, last_state: TestPassState::Failed, ..entry });
        builder.add_test(TestConeEntry {
            row_idx: 2,
            last_state: TestPassState::Passed { pass_digest: PassDigest([42; 32]) },
            ..entry
        });
        let mut map = builder.build(cfg, alloc);
        let plan = super::compute_affected_tests(&map, cfg, &[], &[], TestSelectionMode::SmartAffected, alloc);
        assert_eq!(plan.decisions.len(), 3);
        assert!(!plan.is_affected(1, 0));
        assert!(plan.is_affected(1, 1));
        assert!(plan.is_affected(1, 2));
        assert!(plan.is_affected(1, 3));
        assert_eq!(plan.decisions.get(1).map(|d| d.reason), Some(AffectReason::Unverified));
        assert_eq!(plan.decisions.get(2).map(|d| d.reason), Some(AffectReason::PassDigestMismatch));
        map.node_digests.truncate(1);
        let plan = super::compute_affected_tests(&map, cfg, &[], &[], TestSelectionMode::SmartAffected, alloc);
        assert_eq!(plan.decisions.first().map(|d| d.reason), Some(AffectReason::PassDigestMismatch));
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
        builder.add_edge(test_fn, leaf);
        let pass = compute_test_pass_digest(test_fn, cfg, &[(leaf, make_digest(10)), (mid, make_digest(20)), (test_fn, make_digest(30))]);
        builder.add_test(TestConeEntry {
            test_item: test_fn,
            test_id: make_test_id(0),
            suite_idx: 0,
            row_idx: 0,
            last_state: TestPassState::Passed { pass_digest: pass },
        });
        let mut map = builder.build(cfg, alloc);
        let bytes1 = with alloc = alloc { map.encode() };
        let decoded = with alloc = alloc {
            TestReachabilityMap::decode(bytes1.as_slice())
                .unwrap_or_else(|why| panic!("valid BZAC decode failed: {why}"))
        };
        let bytes2 = with alloc = alloc { decoded.encode() };
        assert_eq!(bytes1.as_slice(), bytes2.as_slice(), "BZAC codec must round-trip byte-for-byte");

        let decode_error = |bytes: &[u8]| with alloc = alloc { TestReachabilityMap::decode(bytes).err() };
        assert_eq!(decode_error(&[]), Some(ConeCodecError::Truncated));
        let failed = TestConeEntry {
            test_item: mid,
            test_id: make_test_id(1),
            suite_idx: 0,
            row_idx: 1,
            last_state: TestPassState::Failed,
        };
        with alloc = alloc { map.tests.push(failed); }
        let mut padded = with alloc = alloc { map.encode() };
        if let Some(byte) = padded.last_mut() {
            *byte = 1;
        }
        assert_eq!(decode_error(padded.as_slice()), Some(ConeCodecError::NonzeroPadding));
        let encoded_error = |map: &TestReachabilityMap<'_>| with alloc = alloc {
            decode_error(map.encode().as_slice())
        };
        if let Some(row) = map.tests.last_mut() {
            row.test_item = make_item(99);
        }
        assert_eq!(encoded_error(&map), Some(ConeCodecError::MissingTestNode));
        if let Some(row) = map.tests.last_mut() {
            *row = TestConeEntry { row_idx: 0, ..failed };
        }
        assert_eq!(encoded_error(&map), Some(ConeCodecError::UnsortedTests));
        if let Some([first, second, ..]) = map.reverse_csr.callers.get_mut(..) {
            *second = *first;
        }
        assert_eq!(encoded_error(&map), Some(ConeCodecError::CorruptCsr));
        let counting = blaze_own::testing::Counting::new(blaze_own::testing::TestHeap);
        let erased = blaze_own::Erased::new(&counting);
        let short = &bytes1[..bytes1.len() - 1];
        let error = with alloc = erased.handle() { TestReachabilityMap::decode(short).err() };
        assert_eq!(error, Some(ConeCodecError::Truncated));
        assert_eq!(counting.allocations(), 0, "check the whole payload before reserving graph columns");
        let mut bad_magic = bytes1.as_slice().to_vec();
        bad_magic[0] = b'X';
        assert_eq!(decode_error(&bad_magic), Some(ConeCodecError::BadMagic));
        let mut bad_ver = bytes1.as_slice().to_vec();
        bad_ver[4..8].copy_from_slice(&99u32.to_le_bytes());
        assert_eq!(
            decode_error(&bad_ver),
            Some(ConeCodecError::UnsupportedVersion { found: 99 })
        );
        let mut trailing = bytes1.as_slice().to_vec();
        trailing.push(0xAB);
        assert_eq!(
            decode_error(&trailing),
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
        let mut edges = alloc::vec::Vec::new();
        let mut entries = alloc::vec::Vec::with_capacity(NUM_TESTS);

        for i in 0..=400u128 {
            builder.add_item(make_item(i), make_digest(u64::try_from(i).unwrap_or(0) + 1));
        }

        // Wire 200 tests -> 100 mid helpers -> 100 leaves (2-hop transitive cone: ~2 tests/leaf).
        for t in 0..NUM_TESTS {
            let t_item = make_item(blaze_int::Cast::<usize, u128>::widen(t));
            let mid_item = make_item(MID_BASE + blaze_int::Cast::<usize, u128>::widen(t / 2));
            let leaf_item = make_item(LEAF_BASE + blaze_int::Cast::<usize, u128>::widen(t / 2));
            builder.add_edge(t_item, mid_item);
            edges.push((t_item, mid_item));
            if t % 2 == 0 {
                builder.add_edge(mid_item, leaf_item);
                edges.push((mid_item, leaf_item));
            }
        }

        // Wire a deterministic group of mid helpers (first `shared_fanout`) into `SHARED_CORE`.
        let shared_fanout = tape.int_in(4usize..=40, "shared_core_mid_fanout");
        let core_item = make_item(SHARED_CORE);
        for m in 0..shared_fanout {
            let mid_item = make_item(MID_BASE + blaze_int::Cast::<usize, u128>::widen(m));
            builder.add_edge(mid_item, core_item);
            edges.push((mid_item, core_item));
        }

        // Draw prior pass states: mostly Passed, plus 0..=3 previously failed tests.
        let prev_failed_count = tape.int_in(0usize..=3, "prev_failed_count");
        let mut failed_indices = alloc::vec::Vec::new();
        for _ in 0..prev_failed_count {
            failed_indices.push(tape.index(NUM_TESTS, "failed_test_idx"));
        }

        for t in 0..NUM_TESTS {
            let t_item = make_item(blaze_int::Cast::<usize, u128>::widen(t));
            let last_state = if failed_indices.contains(&t) {
                TestPassState::Failed
            } else {
                let group = blaze_int::Cast::<usize, u128>::widen(t / 2);
                let mut items = alloc::vec::Vec::new();
                for id in [t_item.0 - 1, MID_BASE + group, LEAF_BASE + group, SHARED_CORE] {
                    if id != SHARED_CORE || t / 2 < shared_fanout {
                        let seed = u64::try_from(id).map_err(|_| Broke::Oracle(alloc::format!("invalid fixture id {id}")))?;
                        items.push((make_item(id), make_digest(seed + 1)));
                    }
                }
                let pass = compute_test_pass_digest(t_item, old_cfg, &items);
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
        let (new_cfg, changed): (ConfigDigest, alloc::vec::Vec<ItemKey>) = match scenario {
            0 => {
                let leaf_idx = tape.below(100, "edited_leaf_idx");
                (old_cfg, alloc::vec![make_item(LEAF_BASE + u128::from(leaf_idx))])
            }
            1 => (old_cfg, alloc::vec![core_item]),
            2 => (make_config(2), alloc::vec::Vec::new()),
            3.. => (old_cfg, alloc::vec::Vec::new()),
        };

        let plan = compute_affected_tests_with_plant(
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
                &map,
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
                return Err(Broke::Oracle(alloc::format!(
                    "scenario={scenario} test={t}: affected cone decided run={got} but brute-force oracle required run={expected_run}"
                )));
            }
        }

        // Fast-path & O(|Affected|) assertions (Rule 23: test-the-cause!).
        if scenario == 0 && prev_failed_count == 0 {
            if plan.tests_skipped_unaffected <= 190 {
                return Err(Broke::Oracle(alloc::format!(
                    "leaf edit skipped only {} unaffected tests (expected > 190)",
                    plan.tests_skipped_unaffected
                )));
            }
            if plan.tests_executed_planned != 2 {
                return Err(Broke::Oracle(alloc::format!(
                    "leaf edit planned {} tests (expected exactly 2)",
                    plan.tests_executed_planned
                )));
            }
            if plan.visited_nodes > 8 {
                return Err(Broke::Oracle(alloc::format!(
                    "reverse BFS visited {} nodes on a 2-test leaf edit (must be O(|Affected|))",
                    plan.visited_nodes
                )));
            }
        }
        if scenario == 1 && prev_failed_count == 0 {
            let want = u64::try_from(shared_fanout * 2).unwrap_or(u64::MAX);
            if plan.tests_executed_planned != want {
                return Err(Broke::Oracle(alloc::format!(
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
}
