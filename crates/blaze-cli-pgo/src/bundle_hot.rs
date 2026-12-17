//! Sans-IO PGO `--bundle=hot` symbol filter and call-graph hot-set planner (Rules 3, 14, 18, 23).
//!
//! Compiles hot functions and mandatory roots in parallel. Calls to omitted functions
//! terminate with a diagnostic in the bundled executable.
//!
//! A positive BPG1 profile selects the shortest ranked prefix covering 95% of execution
//! weight. Without samples, keep the depth-two entry spine and bounded compiler/runtime
//! paths. Both modes always admit mandatory roots and static/TLS data.

use blaze_emit::{OptTier, opt::pgo::automatic_opt_tier};
use blaze_ladder::body_ids::RowKind;
use blaze_lir::pgo::{BodyWeight, PgoSiteTable, SiteEntry};
use blaze_own::Alloc;
use blaze_profile::heat::{ParetoConfig, ParetoHotSet, WeightedSymbol};
#[cfg(test)]
use blaze_tool_rt::guarded::Scratch;

use crate::store::PgoStoreError;

/// Explicit bundle closure scope for `blaze build --bundle=<hot|all>` (Rule 3, Rule 30).
///
/// Intentionally does NOT implement `Default` so internal entry points must specify the exact
/// bundle closure scope explicitly rather than silently compiling 200k+ cold symbols.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum BundleScope {
    /// Embed the hot function set and mandatory roots in a self-contained executable.
    Hot = 0,
    /// Embed all reachable JIT code in a self-contained portable executable.
    All = 1,
}

impl BundleScope {
    /// Parses CLI `--bundle=<SCOPE>` strictly (refuses unknown values loudly, Rule 3).
    pub fn parse(raw: &str) -> Option<Self> {
        match raw {
            "hot" => Some(Self::Hot),
            "all" => Some(Self::All),
            _ => None,
        }
    }

    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Hot => "hot",
            Self::All => "all",
        }
    }
}

/// Default call-graph depth bound when no `BPG1` PGO profile exists yet.
pub const DEFAULT_FALLBACK_MAX_DEPTH: u32 = 6;

/// Default hot crates compiled up to [`DEFAULT_FALLBACK_MAX_DEPTH`] when no `BPG1` exists yet.
pub const DEFAULT_FALLBACK_HOT_CRATES: &[&str] = &[
    "blaze-cli",
    "blaze-ladder",
    "blaze-emit",
    "blaze-cas",
];

/// Immediate entry spine depth always compiled hot during fallback mode so entry shims,
/// argument parsing, and top-level dispatch start with zero cold traps.
pub const FALLBACK_ENTRY_SPINE_DEPTH: u32 = 2;

/// Emitted for an absent profile or one without effective samples.
pub const FALLBACK_NO_BPG1_NOTICE: &str = "note: bundle=hot: no positive BPG1 weights; using the depth-2 entry spine and hot crates through max_depth=6 (blaze-cli, blaze-ladder, blaze-emit, blaze-cas)";

/// Tuning parameters for `--bundle=hot`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct HotBundleConfig {
    pub max_hot_symbols: usize,
    pub fallback_max_depth: u32,
    pub fallback_hot_crates: &'static [&'static str],
    pub fast_dev: bool,
}

impl HotBundleConfig {
    pub const DEFAULT: Self = Self {
        // Coverage alone limits the default set. An explicit budget may cap it further.
        max_hot_symbols: usize::MAX,
        fallback_max_depth: DEFAULT_FALLBACK_MAX_DEPTH,
        fallback_hot_crates: DEFAULT_FALLBACK_HOT_CRATES,
        fast_dev: false,
    };

    pub const fn with_fast_dev(mut self, fast_dev: bool) -> Self {
        self.fast_dev = fast_dev;
        self
    }
}

/// Why a function was admitted into the hot compiled set.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HotReason {
    EntryRoot,
    PgoHot,
    FallbackEntrySpine,
    FallbackHotCrateDepth,
}

/// Per-row classification for a hot bundle walk.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HotRowDecision {
    AdmitData,
    CompileHot {
        reason: HotReason,
        opt_tier: OptTier,
    },
    SkipColdLazy,
}

/// Summary telemetry emitted by `--bundle=hot` and reported in `--stats`.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct HotBundleSummary {
    pub total_reachable: usize,
    pub hot_selected: usize,
    pub hot_compiled: usize,
    pub hot_cached: usize,
    pub cold_skipped: usize,
    pub pgo_hot_hits: usize,
    pub fast_dev_bodies: usize,
    pub balanced_bodies: usize,
    pub used_pgo: bool,
    pub fast_dev: bool,
    pub walk_ns: u64,
    pub verify_ns: u64,
}

/// Decode canonicalizes bodies by body ID and sites by (caller, instruction).
/// As in [`PgoSiteTable::body_weight`], an explicit body observation, even zero,
/// overrides all of its sites.
fn effective_weights<'a>(
    mut bodies: &'a [BodyWeight],
    mut sites: &'a [SiteEntry],
) -> impl Iterator<Item = WeightedSymbol> + 'a {
    core::iter::from_fn(move || loop {
        let id = match (bodies.first(), sites.first()) {
            (Some(body), Some(site)) => body.body.min(site.caller),
            (Some(body), None) => body.body,
            (None, Some(site)) => site.caller,
            (None, None) => return None,
        };
        let mut weight = 0u64;
        while let Some((site, rest)) = sites.split_first() {
            if site.caller != id {
                break;
            }
            weight = weight.saturating_add(site.weight);
            sites = rest;
        }
        if let Some((body, rest)) = bodies.split_first() {
            if body.body == id {
                weight = body.weight;
                bodies = rest;
            }
        }
        if weight != 0 {
            return Some(WeightedSymbol { symbol: id.0, weight });
        }
    })
}

/// Sans-IO hot-symbol classifier for `--bundle=hot`.
pub struct HotBundlePolicy {
    config: HotBundleConfig,
    hot_set: ParetoHotSet<'static>,
}

impl HotBundlePolicy {
    /// Builds a [`HotBundlePolicy`] from optional persisted `BPG1` PGO bytes.
    ///
    /// Corrupt `BPG1` bytes are refused loudly (Rule 3). An absent or empty `BPG1` profile
    /// selects the explicit entry-bounded fallback (`uses_pgo() == false`, [`Self::fallback_notice`]
    /// returns `Some(...)`).
    pub fn from_pgo_bytes(
        pgo_bytes: Option<&[u8]>,
        config: HotBundleConfig,
        alloc: Alloc<'static>,
    ) -> Result<Self, PgoStoreError> {
        let table = pgo_bytes
            .map(|bytes| PgoSiteTable::decode(bytes, alloc))
            .transpose()
            .map_err(PgoStoreError::Decode)?;
        let (bodies, sites): (&[BodyWeight], &[SiteEntry]) = match &table {
            Some(profile) => (profile.body_entries(), profile.site_entries()),
            None => (&[], &[]),
        };
        let hot_set = ParetoHotSet::from_canonical_weights(
            effective_weights(bodies, sites),
            ParetoConfig::DEFAULT.with_max_symbols(config.max_hot_symbols),
            alloc,
        )
        .map_err(|err| PgoStoreError::Portable(err.message()))?;
        Ok(Self { config, hot_set })
    }

    #[inline]
    pub fn uses_pgo(&self) -> bool {
        // An explicit zero budget can select nothing even when samples exist.
        self.hot_set.stats().positive_symbol_count != 0
    }

    /// Returns the explicit loud notice to print when no `BPG1` profile was available.
    #[inline]
    pub fn fallback_notice(&self) -> Option<&'static str> {
        (!self.uses_pgo()).then_some(FALLBACK_NO_BPG1_NOTICE)
    }

    pub fn for_walk(&self, reserved_functions: usize) -> HotBundleWalkPolicy<'_> {
        HotBundleWalkPolicy {
            policy: self,
            row_function_budget: self.config.max_hot_symbols.saturating_sub(reserved_functions),
        }
    }
}

/// Function budget remaining for walk rows after reserving generated specials.
pub struct HotBundleWalkPolicy<'p> {
    policy: &'p HotBundlePolicy,
    row_function_budget: usize,
}

impl HotBundleWalkPolicy<'_> {
    /// Normalizes crate identifiers (`blaze_cli` / `blaze-cli`) before checking the hot crate set.
    fn is_fallback_hot_crate(&self, crate_name: &str) -> bool {
        self.policy.config.fallback_hot_crates.iter().any(|&hot| {
            hot.len() == crate_name.len()
                && hot
                    .bytes()
                    .zip(crate_name.bytes())
                    .all(|(a, b)| a == b || (a == b'-' && b == b'_') || (a == b'_' && b == b'-'))
        })
    }

    /// Data dependencies do not spend the function budget. Mandatory function roots spend
    /// that budget first and remain admissible even when they exhaust it.
    pub fn classify_row(
        &self,
        symbol: [u8; 32],
        crate_name: Option<&str>,
        depth: u32,
        is_root: bool,
        kind: RowKind,
        hot_selected_so_far: usize,
    ) -> HotRowDecision {
        let config = self.policy.config;
        match kind {
            RowKind::Static | RowKind::ThreadLocal => return HotRowDecision::AdmitData,
            RowKind::Instance => {}
        }
        if !is_root && hot_selected_so_far >= self.row_function_budget {
            return HotRowDecision::SkipColdLazy;
        }
        if self.policy.hot_set.contains(&symbol) {
            return HotRowDecision::CompileHot {
                reason: HotReason::PgoHot,
                opt_tier: automatic_opt_tier(true, false, config.fast_dev),
            };
        }
        if is_root {
            return HotRowDecision::CompileHot {
                reason: HotReason::EntryRoot,
                opt_tier: OptTier::FastDev,
            };
        }
        if self.policy.uses_pgo() {
            return HotRowDecision::SkipColdLazy;
        }
        if depth <= config.fallback_max_depth {
            if depth <= FALLBACK_ENTRY_SPINE_DEPTH {
                return HotRowDecision::CompileHot {
                    reason: HotReason::FallbackEntrySpine,
                    opt_tier: OptTier::FastDev,
                };
            }
            if crate_name.map_or(false, |c| self.is_fallback_hot_crate(c)) {
                return HotRowDecision::CompileHot {
                    reason: HotReason::FallbackHotCrateDepth,
                    opt_tier: OptTier::FastDev,
                };
            }
        }
        HotRowDecision::SkipColdLazy
    }
}

/// Sans-IO synthetic node descriptor for BFS hot-closure planning and causal tests.
#[cfg(test)]
pub(crate) struct ReachNode<'a> {
    pub(crate) symbol: [u8; 32],
    pub(crate) crate_name: &'a str,
    pub(crate) kind: RowKind,
    pub(crate) callees: &'a [usize],
}

/// Pure BFS closure filter over `nodes` starting from `root_indices` using `policy`.
/// Returns `(compiled_node_indices, HotBundleSummary)`.
#[cfg(test)]
pub(crate) fn plan_hot_closure<'a>(
    nodes: &[ReachNode<'_>],
    root_indices: &[usize],
    policy: &HotBundlePolicy,
    alloc: Alloc<'a>,
) -> (Scratch<'a, usize>, HotBundleSummary) {
    let mut visited = with alloc = alloc {
        let mut visited = Scratch::with_capacity(nodes.len());
        visited.resize(nodes.len(), false);
        visited
    };
    let mut queue = with alloc = alloc { Scratch::with_capacity(nodes.len()) };
    for &root in root_indices {
        if root < nodes.len() && !visited[root] {
            visited[root] = true;
            with alloc = alloc { queue.push((root, 0u32)); }
        }
    }

    let mut head = 0usize;
    let mut compiled = with alloc = alloc { Scratch::new() };
    let mut hot_selected = 0usize;
    let mut cold_skipped = 0usize;
    let mut pgo_hot_hits = 0usize;
    let mut fast_dev_bodies = 0usize;
    let mut balanced_bodies = 0usize;

    let walk_policy = policy.for_walk(0);
    while head < queue.len() {
        let (idx, depth) = queue[head];
        head += 1;
        let node = &nodes[idx];
        let decision = walk_policy.classify_row(
            node.symbol,
            Some(node.crate_name),
            depth,
            depth == 0,
            node.kind,
            hot_selected,
        );
        match decision {
            HotRowDecision::AdmitData => with alloc = alloc { compiled.push(idx) },
            HotRowDecision::CompileHot { reason, opt_tier } => {
                hot_selected += 1;
                if reason == HotReason::PgoHot {
                    pgo_hot_hits += 1;
                }
                match opt_tier {
                    OptTier::FastDev => fast_dev_bodies += 1,
                    OptTier::Balanced | OptTier::Release => balanced_bodies += 1,
                }
                with alloc = alloc { compiled.push(idx); }
            }
            HotRowDecision::SkipColdLazy => {
                cold_skipped += 1;
                continue;
            }
        }
        for &callee in node.callees {
            if callee < nodes.len() && !visited[callee] {
                visited[callee] = true;
                with alloc = alloc { queue.push((callee, depth.saturating_add(1))); }
            }
        }
    }

    let summary = HotBundleSummary {
        total_reachable: queue.len(),
        hot_selected,
        hot_compiled: hot_selected,
        hot_cached: 0,
        cold_skipped,
        pgo_hot_hits,
        fast_dev_bodies,
        balanced_bodies,
        used_pgo: policy.uses_pgo(),
        fast_dev: policy.config.fast_dev,
        walk_ns: 0,
        verify_ns: 0,
    };
    (compiled, summary)
}

#[cfg(test)]
mod tests {
    use super::{
        BodyWeight, BundleScope, FALLBACK_NO_BPG1_NOTICE, HotBundleConfig, HotBundlePolicy,
        HotReason, HotRowDecision, OptTier, PgoSiteTable, PgoStoreError, ReachNode, RowKind,
        Scratch, SiteEntry, effective_weights, plan_hot_closure,
    };

    fn sym(id: u32) -> [u8; 32] {
        let mut out = [0u8; 32];
        out[..4].copy_from_slice(&id.to_le_bytes());
        out
    }

    fn body(id: u32, weight: u64) -> BodyWeight {
        BodyWeight { body: blaze_lir::body::BodyId(sym(id)), weight }
    }

    fn site(id: u32, site_inst: u32, weight: u64) -> SiteEntry {
        SiteEntry { caller: blaze_lir::body::BodyId(sym(id)), site_inst, weight }
    }

    fn profile(bodies: &[BodyWeight], sites: &[SiteEntry], config: HotBundleConfig) -> HotBundlePolicy {
        let alloc = blaze_own::testing::heap().alloc();
        let bytes = PgoSiteTable::new_in(sites, bodies, 1, alloc).encode(alloc);
        HotBundlePolicy::from_pgo_bytes(Some(bytes.as_slice()), config, alloc)
            .unwrap_or_else(|e| panic!("BPG1 policy: {e}"))
    }

    fn classify(policy: &HotBundlePolicy, id: u32, root: bool) -> HotRowDecision {
        policy.for_walk(0).classify_row(sym(id), None, 1, root, RowKind::Instance, 0)
    }

    #[test]
    fn bpg1_selects_the_shortest_prefix_and_caps_only_hot_tiers_in_fast_dev() {
        for (fast_dev, opt_tier) in [(false, OptTier::Release), (true, OptTier::Balanced)] {
            let config = HotBundleConfig::DEFAULT.with_fast_dev(fast_dev);
            let policy = profile(&[body(1, 94), body(2, 4), body(3, 2), body(4, 0)], &[], config);
            assert!(policy.uses_pgo());
            assert!(policy.fallback_notice().is_none());
            assert_eq!(policy.hot_set.stats().selected_weight, 98);
            let hot = HotRowDecision::CompileHot { reason: HotReason::PgoHot, opt_tier };
            assert_eq!(classify(&policy, 1, true), hot);
            assert_eq!(classify(&policy, 2, false), hot);
            assert_eq!(classify(&policy, 3, false), HotRowDecision::SkipColdLazy);
            assert_eq!(
                classify(&policy, 4, true),
                HotRowDecision::CompileHot { reason: HotReason::EntryRoot, opt_tier: OptTier::FastDev }
            );
        }
    }

    #[test]
    fn body_overrides_sites_and_site_only_callers_sum_in_any_order() {
        let mut bodies = [body(1, 0), body(3, 5)];
        let mut sites = [site(1, 0, 800), site(2, 0, 60), site(2, 1, 35), site(3, 0, 700)];
        let policy = profile(&bodies, &sites, HotBundleConfig::DEFAULT);
        assert_eq!(policy.hot_set.stats().total_weight, 100);
        assert_eq!(policy.hot_set.as_slice(), &[sym(2)]);
        bodies.reverse();
        sites.reverse();
        let reversed = profile(&bodies, &sites, HotBundleConfig::DEFAULT);
        assert_eq!(policy.hot_set.stats(), reversed.hot_set.stats());
        for id in 1..=3 {
            assert_eq!(classify(&policy, id, false), classify(&reversed, id, false));
        }
        let saturated = profile(&[], &[site(1, 0, u64::MAX), site(1, 1, 1)], HotBundleConfig::DEFAULT);
        assert_eq!(saturated.hot_set.stats().total_weight, u128::from(u64::MAX));
    }

    #[test]
    fn merged_weights_match_decoded_lookup_across_duplicate_and_interleaved_rows() {
        let alloc = blaze_own::testing::heap().alloc();
        let bytes = PgoSiteTable::new_in(
            &[site(4, 1, 9), site(2, 1, 30), site(3, 0, 99), site(2, 0, 10), site(2, 1, 5)],
            &[body(5, 8), body(1, 4), body(3, 0), body(1, 6)],
            1,
            alloc,
        )
        .encode(alloc);
        let table = PgoSiteTable::decode(bytes.as_slice(), alloc)
            .unwrap_or_else(|e| panic!("BPG1 decode: {e}"));
        let mut merged = effective_weights(table.body_entries(), table.site_entries());
        for id in [1, 2, 4, 5] {
            let Some(row) = merged.next() else { panic!("missing positive caller {id}") };
            assert_eq!(row.symbol, sym(id));
            assert_eq!(row.weight, table.body_weight(blaze_lir::body::BodyId(row.symbol)));
        }
        assert!(merged.next().is_none());
    }

    #[test]
    fn profile_coverage_includes_all_observations_before_any_budget() {
        let alloc = blaze_own::testing::heap().alloc();
        let bodies = with alloc = alloc {
            let mut bodies = Scratch::with_capacity(6_000);
            bodies.extend_from_iter((0..6_000).map(|id| body(id, 1)));
            bodies
        };
        let policy = profile(bodies.as_slice(), &[], HotBundleConfig::DEFAULT);
        assert_eq!(policy.hot_set.len(), 5_700);
        let capped = profile(
            bodies.as_slice(), &[],
            HotBundleConfig { max_hot_symbols: 3, ..HotBundleConfig::DEFAULT },
        );
        assert_eq!(capped.hot_set.stats().total_weight, 6_000);
        assert!(capped.hot_set.stats().budget_capped);
        assert_eq!(capped.hot_set.len(), 3);
        let zero = profile(
            &[body(1, 1)], &[],
            HotBundleConfig { max_hot_symbols: 0, ..HotBundleConfig::DEFAULT },
        );
        assert!(zero.uses_pgo());
        assert!(zero.fallback_notice().is_none());
        assert!(zero.hot_set.is_empty());
        assert_eq!(classify(&zero, 1, false), HotRowDecision::SkipColdLazy);
        assert_eq!(
            classify(&zero, 1, true),
            HotRowDecision::CompileHot { reason: HotReason::EntryRoot, opt_tier: OptTier::FastDev }
        );
    }

    #[test]
    fn damaged_bpg1_digest_is_not_a_missing_profile() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut bytes = PgoSiteTable::new_in(&[], &[body(1, 5)], 1, alloc).encode(alloc);
        let Some(digest) = bytes.last_mut() else { panic!("missing digest") };
        *digest ^= 1;
        match HotBundlePolicy::from_pgo_bytes(Some(bytes.as_slice()), HotBundleConfig::DEFAULT, alloc) {
            Err(PgoStoreError::Decode(blaze_lir::pgo::PgoRecordError::BadDigest)) => {}
            Err(other) => panic!("expected BPG1 digest failure, got {other}"),
            Ok(_) => panic!("accepted a profile with a damaged BPG1 digest"),
        }
    }

    fn node(id: u32, kind: RowKind, callees: &[usize]) -> ReachNode<'_> {
        ReachNode { symbol: sym(id), crate_name: "cold_dep", kind, callees }
    }

    #[test]
    fn skipped_parent_stops_discovery_even_for_a_hot_descendant() {
        let policy = profile(&[body(3, 1)], &[], HotBundleConfig::DEFAULT);
        let nodes = [
            node(1, RowKind::Instance, &[1]),
            node(2, RowKind::Instance, &[2, 3]),
            node(3, RowKind::Instance, &[]),
            node(4, RowKind::Instance, &[]),
        ];
        let (compiled, summary) = plan_hot_closure(&nodes, &[0], &policy, blaze_own::testing::heap().alloc());
        assert_eq!(compiled.as_slice(), &[0]);
        assert_eq!(summary.total_reachable, 2);
        assert_eq!(summary.cold_skipped, 1);
        assert_eq!(summary.pgo_hot_hits, 0);
    }

    #[test]
    fn static_and_tls_data_leave_the_function_budget_intact() {
        let config = HotBundleConfig { max_hot_symbols: 2, ..HotBundleConfig::DEFAULT };
        let policy = profile(&[body(4, 1)], &[], config);
        let nodes = [
            node(1, RowKind::Instance, &[1, 2, 3]),
            node(2, RowKind::Static, &[]),
            node(3, RowKind::ThreadLocal, &[]),
            node(4, RowKind::Instance, &[]),
        ];
        let (compiled, summary) = plan_hot_closure(&nodes, &[0], &policy, blaze_own::testing::heap().alloc());
        assert_eq!(compiled.as_slice(), &[0, 1, 2, 3]);
        assert_eq!(summary.hot_selected, 2);
        assert_eq!(summary.fast_dev_bodies, 1);
        assert_eq!(summary.balanced_bodies, 1);
        assert_eq!(summary.pgo_hot_hits, 1);
        // Reserve one shim and one TLS function, exhausting the budget.
        let walk = policy.for_walk(2);
        assert_eq!(walk.classify_row(sym(4), None, 1, false, RowKind::Instance, 0), HotRowDecision::SkipColdLazy);
        assert!(matches!(
            walk.classify_row(sym(4), None, 0, true, RowKind::Instance, 0),
            HotRowDecision::CompileHot { reason: HotReason::PgoHot, opt_tier: OptTier::Release }
        ));
    }

    #[test]
    fn absent_empty_and_zero_profiles_keep_exactly_the_entry_spine_in_cold_crates() {
        let config = HotBundleConfig::DEFAULT;
        let alloc = blaze_own::testing::heap().alloc();
        let nodes = [
            node(1, RowKind::Instance, &[1]),
            node(2, RowKind::Instance, &[2]),
            node(3, RowKind::Instance, &[3]),
            node(4, RowKind::Instance, &[4]),
            node(5, RowKind::Instance, &[]),
        ];
        for policy in [
            HotBundlePolicy::from_pgo_bytes(None, config, alloc)
                .unwrap_or_else(|e| panic!("absent profile: {e}")),
            profile(&[], &[], config),
            profile(&[body(1, 0)], &[site(1, 0, 42)], config),
        ] {
            assert!(!policy.uses_pgo());
            assert_eq!(policy.fallback_notice(), Some(FALLBACK_NO_BPG1_NOTICE));
            let (compiled, summary) = plan_hot_closure(&nodes, &[0], &policy, alloc);
            assert_eq!(compiled.as_slice(), &[0, 1, 2]);
            assert_eq!(summary.fast_dev_bodies, 3);
            assert_eq!(summary.total_reachable, 4);
            assert_eq!(summary.cold_skipped, 1);
        }
    }

    #[test]
    fn fallback_extends_only_hot_crates_through_depth_six() {
        let alloc = blaze_own::testing::heap().alloc();
        let policy = HotBundlePolicy::from_pgo_bytes(None, HotBundleConfig::DEFAULT.with_fast_dev(true), alloc)
            .unwrap_or_else(|e| panic!("fallback policy: {e}"));
        let Some(notice) = policy.fallback_notice() else { panic!("missing fallback notice") };
        assert!(notice.contains("max_depth=6") && notice.contains("blaze-cli"));
        let walk = policy.for_walk(0);
        let at = |name, depth| walk.classify_row(sym(1), Some(name), depth, false, RowKind::Instance, 0);
        for name in ["blaze_ladder", "blaze-cli", "blaze_emit", "blaze-cas"] {
            assert_eq!(
                at(name, 6),
                HotRowDecision::CompileHot { reason: HotReason::FallbackHotCrateDepth, opt_tier: OptTier::FastDev }
            );
            assert_eq!(at(name, 7), HotRowDecision::SkipColdLazy);
        }
        assert_eq!(at("blaze-cli-extra", 3), HotRowDecision::SkipColdLazy);
    }

    #[test]
    fn function_budget_reserves_specials_and_keeps_mandatory_rows() {
        let alloc = blaze_own::testing::heap().alloc();
        let config = HotBundleConfig { max_hot_symbols: 4, ..HotBundleConfig::DEFAULT };
        let policy = HotBundlePolicy::from_pgo_bytes(None, config, alloc)
            .unwrap_or_else(|e| panic!("fallback policy: {e}"));
        let walk = policy.for_walk(2);
        let decide = |kind, root, functions| walk.classify_row(sym(1), None, 1, root, kind, functions);
        assert!(matches!(decide(RowKind::Instance, false, 1), HotRowDecision::CompileHot { .. }));
        assert_eq!(decide(RowKind::Instance, false, 2), HotRowDecision::SkipColdLazy);
        assert!(matches!(
            decide(RowKind::Instance, true, 2),
            HotRowDecision::CompileHot { reason: HotReason::EntryRoot, .. }
        ));
        assert_eq!(decide(RowKind::Static, false, 2), HotRowDecision::AdmitData);
        assert_eq!(decide(RowKind::ThreadLocal, false, 2), HotRowDecision::AdmitData);
    }

    #[test]
    fn bundle_scope_parse_is_strict_and_explicit() {
        assert_eq!(BundleScope::parse("hot"), Some(BundleScope::Hot));
        assert_eq!(BundleScope::parse("all"), Some(BundleScope::All));
        assert_eq!(BundleScope::parse(""), None);
        assert_eq!(BundleScope::parse("full"), None);
        assert_eq!(BundleScope::Hot.as_str(), "hot");
        assert_eq!(BundleScope::All.as_str(), "all");
    }
}
