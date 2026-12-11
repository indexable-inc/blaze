//! Sans-IO PGO `--bundle=hot` symbol filter and call-graph hot-set planner (Rules 3, 14, 18, 23).
//!
//! Compiles hot functions and mandatory roots in parallel. Calls to omitted functions
//! terminate with a diagnostic in the bundled executable.
//!
//! - When a workspace `BPG1` PGO profile (or merged `--pgo-profile`) is present: selects entry
//!   roots, statics/TLS, and every positive-weight PGO-hot symbol (ranked descending by weight up
//!   to [`DEFAULT_HOT_MAX_SYMBOLS`]), skipping all cold symbols.
//! - When no `BPG1` profile exists yet: fails loudly with an informative notice and falls back
//!   explicitly to an entry-bounded shallow call-graph (`max_depth = 6`) restricted to the hot
//!   compiler/runtime crates (`blaze-cli`, `blaze-ladder`, `blaze-air`, `blaze-emit`, `blaze-cas`)
//!   plus the immediate depth-2 entry spine.

use blaze_emit::OptTier;
use blaze_hash::{FixedState, Set, SetOpts};
use blaze_ladder::body_ids::RowKind;
#[cfg(test)]
use blaze_own::AVec;
use blaze_own::{Alloc, Vec};

/// Explicit bundle closure scope for `blaze build --bundle=<hot|all>` (Rule 3, Rule 30).
///
/// Intentionally does NOT implement `Default` so internal entry points must specify the exact
/// bundle closure scope explicitly rather than silently compiling 200k+ cold symbols.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub(crate) enum BundleScope {
    /// Embed the hot function set and mandatory roots in a self-contained executable.
    Hot = 0,
    /// Embed all reachable JIT code in a self-contained portable executable.
    All = 1,
}

impl BundleScope {
    /// Parses CLI `--bundle=<SCOPE>` strictly (refuses unknown values loudly, Rule 3).
    pub(crate) fn parse(raw: &str) -> Option<Self> {
        match raw {
            "hot" => Some(Self::Hot),
            "all" => Some(Self::All),
            _ => None,
        }
    }

    #[inline]
    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            Self::Hot => "hot",
            Self::All => "all",
        }
    }
}

/// Default function budget for `--bundle=hot`. Mandatory roots are always admitted.
pub(crate) const DEFAULT_HOT_MAX_SYMBOLS: usize = 5_000;

/// Default call-graph depth bound when no `BPG1` PGO profile exists yet.
pub(crate) const DEFAULT_FALLBACK_MAX_DEPTH: u32 = 6;

/// Default hot crates compiled up to [`DEFAULT_FALLBACK_MAX_DEPTH`] when no `BPG1` exists yet.
pub(crate) const DEFAULT_FALLBACK_HOT_CRATES: &[&str] = &[
    "blaze-cli",
    "blaze-ladder",
    "blaze-air",
    "blaze-emit",
    "blaze-cas",
];

/// Immediate entry spine depth always compiled hot during fallback mode so entry shims,
/// argument parsing, and top-level dispatch start with zero cold traps.
pub(crate) const FALLBACK_ENTRY_SPINE_DEPTH: u32 = 2;

/// Loud, explicit diagnostic emitted when `--bundle=hot` runs before any `BPG1` profile exists.
pub(crate) const FALLBACK_NO_BPG1_NOTICE: &str = "note: bundle=hot: no BPG1 PGO profile found; falling back to entry-bounded call-graph (max_depth=6) + hot crates (blaze-cli, blaze-ladder, blaze-air, blaze-emit, blaze-cas)";

/// Tuning parameters for `--bundle=hot`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct HotBundleConfig {
    pub(crate) max_hot_symbols: usize,
    pub(crate) fallback_max_depth: u32,
    pub(crate) fallback_hot_crates: &'static [&'static str],
    pub(crate) fast_dev: bool,
}

impl HotBundleConfig {
    pub(crate) const DEFAULT: Self = Self {
        max_hot_symbols: DEFAULT_HOT_MAX_SYMBOLS,
        fallback_max_depth: DEFAULT_FALLBACK_MAX_DEPTH,
        fallback_hot_crates: DEFAULT_FALLBACK_HOT_CRATES,
        fast_dev: false,
    };

    pub(crate) const fn with_fast_dev(mut self, fast_dev: bool) -> Self {
        self.fast_dev = fast_dev;
        self
    }
}

/// Why a function was admitted into the hot compiled set.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum HotReason {
    EntryRoot,
    PgoHot,
    FallbackEntrySpine,
    FallbackHotCrateDepth,
}

/// Per-row classification for a hot bundle walk.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum HotRowDecision {
    AdmitData,
    CompileHot {
        reason: HotReason,
        opt_tier: OptTier,
    },
    SkipColdLazy,
}

/// Summary telemetry emitted by `--bundle=hot` and reported in `--stats`.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub(crate) struct HotBundleSummary {
    pub(crate) total_reachable: usize,
    pub(crate) hot_selected: usize,
    pub(crate) hot_compiled: usize,
    pub(crate) hot_cached: usize,
    pub(crate) cold_skipped: usize,
    pub(crate) pgo_hot_hits: usize,
    pub(crate) fast_dev_bodies: usize,
    pub(crate) balanced_bodies: usize,
    pub(crate) used_pgo: bool,
    pub(crate) fast_dev: bool,
    pub(crate) walk_ns: u64,
    pub(crate) verify_ns: u64,
}

/// Sans-IO hot-symbol classifier for `--bundle=hot`.
pub(crate) struct HotBundlePolicy {
    config: HotBundleConfig,
    pgo_hot_symbols: Option<Set<[u8; 32], FixedState, Alloc<'static>>>,
}

impl HotBundlePolicy {
    /// Builds a [`HotBundlePolicy`] from optional persisted `BPG1` PGO bytes.
    ///
    /// Corrupt `BPG1` bytes are refused loudly (Rule 3). An absent or empty `BPG1` profile
    /// selects the explicit entry-bounded fallback (`uses_pgo() == false`, [`Self::fallback_notice`]
    /// returns `Some(...)`).
    pub(crate) fn from_pgo_bytes(
        pgo_bytes: Option<&[u8]>,
        config: HotBundleConfig,
        alloc: Alloc<'static>,
    ) -> Result<Self, crate::pgo_store::PgoStoreError> {
        let Some(bytes) = pgo_bytes else {
            return Ok(Self { config, pgo_hot_symbols: None });
        };
        let hot_map = crate::pgo_store::hot_symbols_in(bytes, alloc)
            .map_err(crate::pgo_store::PgoStoreError::Decode)?;
        if hot_map.is_empty() {
            return Ok(Self { config, pgo_hot_symbols: None });
        }
        let mut ranked: Vec<([u8; 32], u64), Alloc<'static>> =
            Vec::with_capacity_in(hot_map.len(), alloc);
        for (&sym, &weight) in hot_map.iter() {
            if weight > 0 {
                ranked.push((sym, weight));
            }
        }
        if ranked.is_empty() {
            return Ok(Self { config, pgo_hot_symbols: None });
        }
        // Deterministic descending weight order (tie-broken lexicographically by symbol bytes, Rule 25).
        ranked.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        let keep = ranked.len().min(config.max_hot_symbols);
        let mut set: Set<[u8; 32], FixedState, Alloc<'static>> =
            Set::new(SetOpts { hasher: FixedState, alloc, capacity: Some(keep) });
        for &(sym, _) in ranked.iter().take(keep) {
            set.insert(sym);
        }
        Ok(Self {
            config,
            pgo_hot_symbols: Some(set),
        })
    }

    #[inline]
    pub(crate) fn uses_pgo(&self) -> bool {
        self.pgo_hot_symbols.is_some()
    }

    #[cfg(test)]
    #[inline]
    pub(crate) fn pgo_entry_count(&self) -> usize {
        self.pgo_hot_symbols.as_ref().map_or(0, |symbols| symbols.len())
    }

    #[cfg(test)]
    #[inline]
    pub(crate) fn config(&self) -> HotBundleConfig {
        self.config
    }

    /// Returns the explicit loud notice to print when no `BPG1` profile was available.
    #[inline]
    pub(crate) fn fallback_notice(&self) -> Option<&'static str> {
        (!self.uses_pgo()).then_some(FALLBACK_NO_BPG1_NOTICE)
    }

    pub(super) fn for_walk(&self, reserved_functions: usize) -> HotBundleWalkPolicy<'_> {
        HotBundleWalkPolicy {
            policy: self,
            row_function_budget: self.config.max_hot_symbols.saturating_sub(reserved_functions),
        }
    }
}

/// Function budget remaining for walk rows after reserving generated specials.
pub(super) struct HotBundleWalkPolicy<'p> {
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
    pub(super) fn classify_row(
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
        if is_root {
            return HotRowDecision::CompileHot {
                reason: HotReason::EntryRoot,
                opt_tier: OptTier::for_function(config.fast_dev, false, self.policy.uses_pgo()),
            };
        }
        if hot_selected_so_far >= self.row_function_budget {
            return HotRowDecision::SkipColdLazy;
        }
        if let Some(pgo_set) = &self.policy.pgo_hot_symbols {
            if pgo_set.contains(&symbol) {
                return HotRowDecision::CompileHot {
                    reason: HotReason::PgoHot,
                    opt_tier: OptTier::for_function(config.fast_dev, false, true),
                };
            }
            return HotRowDecision::SkipColdLazy;
        }
        if depth <= config.fallback_max_depth {
            if depth <= FALLBACK_ENTRY_SPINE_DEPTH {
                return HotRowDecision::CompileHot {
                    reason: HotReason::FallbackEntrySpine,
                    opt_tier: OptTier::for_function(config.fast_dev, false, false),
                };
            }
            if crate_name.is_some_and(|c| self.is_fallback_hot_crate(c)) {
                return HotRowDecision::CompileHot {
                    reason: HotReason::FallbackHotCrateDepth,
                    opt_tier: OptTier::for_function(config.fast_dev, false, false),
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
) -> (AVec<'a, usize>, HotBundleSummary) {
    let mut visited = Vec::with_capacity_in(nodes.len(), alloc);
    visited.resize(nodes.len(), false);
    let mut depth_of = Vec::with_capacity_in(nodes.len(), alloc);
    depth_of.resize(nodes.len(), u32::MAX);
    let mut is_root = Vec::with_capacity_in(nodes.len(), alloc);
    is_root.resize(nodes.len(), false);
    let mut queue: Vec<usize, Alloc<'a>> = Vec::with_capacity_in(nodes.len(), alloc);

    for &r in root_indices {
        if r < nodes.len() && !visited[r] {
            visited[r] = true;
            depth_of[r] = 0;
            is_root[r] = true;
            queue.push(r);
        }
    }

    let mut head = 0usize;
    let mut compiled = Vec::new_in(alloc);
    let mut hot_selected = 0usize;
    let mut cold_skipped = 0usize;
    let mut pgo_hot_hits = 0usize;
    let mut fast_dev_bodies = 0usize;
    let mut balanced_bodies = 0usize;

    let walk_policy = policy.for_walk(0);
    while head < queue.len() {
        let idx = queue[head];
        head += 1;
        let node = &nodes[idx];
        let depth = depth_of[idx];
        let decision = walk_policy.classify_row(
            node.symbol,
            Some(node.crate_name),
            depth,
            is_root[idx],
            node.kind,
            hot_selected,
        );
        match decision {
            HotRowDecision::AdmitData => compiled.push(idx),
            HotRowDecision::CompileHot { reason, opt_tier } => {
                hot_selected += 1;
                if reason == HotReason::PgoHot {
                    pgo_hot_hits += 1;
                }
                match opt_tier {
                    OptTier::FastDev => fast_dev_bodies += 1,
                    OptTier::Balanced | OptTier::Release => balanced_bodies += 1,
                }
                compiled.push(idx);
            }
            HotRowDecision::SkipColdLazy => {
                cold_skipped += 1;
            }
        }
        // Traverse full reachability graph so `total_reachable` counts all reachable symbols.
        for &callee in node.callees {
            if callee < nodes.len() && !visited[callee] {
                visited[callee] = true;
                depth_of[callee] = depth.saturating_add(1);
                queue.push(callee);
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
        fast_dev: policy.config().fast_dev,
        walk_ns: 0,
        verify_ns: 0,
    };
    (compiled, summary)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sym(id: u32) -> [u8; 32] {
        let mut out = [0u8; 32];
        out[..4].copy_from_slice(&id.to_le_bytes());
        out
    }

    /// Rule 23 causal proof for `--bundle=hot` with `BPG1` PGO:
    /// - Filters out cold symbols (`compiled_count < total_reachable`, `cold_skipped > 0`)
    /// - Keeps EVERY PGO-hot symbol and entry root present (`pgo_hot_hits == hot_count > 0`)
    /// - Routes hot symbols to `OptTier::Balanced` and cold/fallback to `OptTier::FastDev`.
    #[test]
    fn bundle_hot_pgo_filters_cold_symbols_while_retaining_every_hot_symbol() {
        let alloc = blaze_own::testing::heap().alloc();

        // Build a 100-node reachable call graph:
        // - nodes 0..2: entry roots
        // - nodes 2..14 (12 nodes): PGO-hot symbols recorded in BPG1
        // - nodes 14..100 (86 nodes): cold symbols to omit
        let mut callee_lists = Vec::with_capacity_in(100, alloc);
        for i in 0..100usize {
            let mut edges = Vec::new_in(alloc);
            if i == 0 {
                edges.push(1);
                for h in 2..14 {
                    edges.push(h);
                }
                for c in 14..30 {
                    edges.push(c);
                }
            } else if i < 99 {
                edges.push(i + 1);
            }
            callee_lists.push(edges);
        }
        let mut nodes = Vec::with_capacity_in(100, alloc);
        for i in 0..100usize {
            nodes.push(ReachNode {
                symbol: sym(i as u32 + 1),
                crate_name: if i % 2 == 0 { "blaze-cli" } else { "regex_automata" },
                kind: RowKind::Instance,
                callees: callee_lists[i].as_slice(),
            });
        }

        // Encode genuine BPG1 PGO bytes for nodes 2..14.
        let mut counts = Vec::new_in(alloc);
        for h in 2..14usize {
            counts.push((nodes[h].symbol, 500 + h as u32));
        }
        let bpg1 = crate::pgo_store::merge_jit_call_counts(None, counts.as_slice(), &[], alloc)
            .expect("encode BPG1");

        let policy = HotBundlePolicy::from_pgo_bytes(
            Some(bpg1.as_slice()),
            HotBundleConfig::DEFAULT,
            alloc,
        )
        .expect("load policy from BPG1");
        assert!(policy.uses_pgo());
        assert_eq!(policy.pgo_entry_count(), 12);
        assert!(policy.fallback_notice().is_none());

        let (compiled, summary) = plan_hot_closure(nodes.as_slice(), &[0, 1], &policy, alloc);
        assert_eq!(summary.total_reachable, 100);
        assert!(
            summary.hot_compiled < summary.total_reachable,
            "bundle-hot must filter cold symbols: compiled={} total={}",
            summary.hot_compiled,
            summary.total_reachable
        );
        assert_eq!(summary.hot_compiled, 14, "2 roots + 12 PGO-hot symbols");
        assert_eq!(summary.cold_skipped, 86, "all 86 cold symbols must stay lazy");
        assert_eq!(summary.pgo_hot_hits, 12, "hot_hits must match all 12 BPG1 symbols");
        assert!(summary.used_pgo);

        // Every root and every PGO-hot symbol must be present; zero cold symbols compiled.
        for must_have in 0..14usize {
            assert!(
                compiled.as_slice().contains(&must_have),
                "hot/root node {must_have} must be compiled"
            );
        }
        for cold in 14..100usize {
            assert!(
                !compiled.as_slice().contains(&cold),
                "cold node {cold} must NOT be compiled eagerly"
            );
        }

        // Verify OptTier assignment: PGO-hot gets Balanced, cold is SkipColdLazy.
        assert_eq!(
            policy.for_walk(0).classify_row(nodes[2].symbol, Some("blaze-cli"), 1, false, RowKind::Instance, 0),
            HotRowDecision::CompileHot { reason: HotReason::PgoHot, opt_tier: OptTier::Balanced }
        );
        assert_eq!(
            policy.for_walk(0).classify_row(nodes[50].symbol, Some("blaze-cli"), 1, false, RowKind::Instance, 0),
            HotRowDecision::SkipColdLazy
        );
    }

    /// Rule 23 causal proof for `--bundle=hot` fallback when no `BPG1` exists yet:
    /// - Emits a loud informative fallback notice
    /// - Compiles depth <= 6 in hot crates (`blaze-cli`, `blaze-ladder`, `blaze-air`, `blaze-emit`, `blaze-cas`)
    /// - Skips cold crates past depth 2 and any symbol past depth 6!
    #[test]
    fn bundle_hot_fallback_without_bpg1_bounds_depth_and_hot_crates() {
        let alloc = blaze_own::testing::heap().alloc();
        let policy = HotBundlePolicy::from_pgo_bytes(None, HotBundleConfig::DEFAULT.with_fast_dev(true), alloc)
            .expect("fallback policy");
        assert!(!policy.uses_pgo());
        let notice = policy.fallback_notice().expect("fallback must emit loud notice");
        assert!(notice.contains("max_depth=6"), "{notice}");
        assert!(notice.contains("blaze-cli"), "{notice}");

        // Chain of depth 0..9 in `blaze_ladder` (underscore variant) + side branch in cold crate at depth 3.
        let nodes = [
            ReachNode { symbol: sym(1), crate_name: "blaze_cli", kind: RowKind::Instance, callees: &[1] },     // depth 0 (root)
            ReachNode { symbol: sym(2), crate_name: "blaze_cli", kind: RowKind::Instance, callees: &[2] },     // depth 1 (spine)
            ReachNode { symbol: sym(3), crate_name: "cold_dep", kind: RowKind::Instance, callees: &[3, 4] },   // depth 2 (spine)
            ReachNode { symbol: sym(4), crate_name: "cold_dep", kind: RowKind::Instance, callees: &[] },       // depth 3 (cold crate -> skip!)
            ReachNode { symbol: sym(5), crate_name: "blaze_ladder", kind: RowKind::Instance, callees: &[5] },  // depth 3 (hot crate -> compile)
            ReachNode { symbol: sym(6), crate_name: "blaze-air", kind: RowKind::Instance, callees: &[6] },     // depth 4 (hot crate -> compile)
            ReachNode { symbol: sym(7), crate_name: "blaze-emit", kind: RowKind::Instance, callees: &[7] },    // depth 5 (hot crate -> compile)
            ReachNode { symbol: sym(8), crate_name: "blaze-cas", kind: RowKind::Instance, callees: &[8] },     // depth 6 (hot crate -> compile)
            ReachNode { symbol: sym(9), crate_name: "blaze-cas", kind: RowKind::Instance, callees: &[] },      // depth 7 (> max_depth -> skip!)
        ];

        let (compiled, summary) = plan_hot_closure(&nodes, &[0], &policy, alloc);
        assert_eq!(summary.total_reachable, 9);
        assert_eq!(summary.hot_compiled, 7, "depth 0..6 in hot crates + depth<=2 spine");
        assert_eq!(summary.cold_skipped, 2, "cold crate at depth 3 + hot crate at depth 7 skipped");
        assert!(!compiled.as_slice().contains(&3), "cold crate at depth 3 must be skipped");
        assert!(!compiled.as_slice().contains(&8), "depth 7 (> max_depth=6) must be skipped");
        assert!(compiled.as_slice().contains(&7), "depth 6 in blaze-cas must be kept");
        assert_eq!(
            policy.for_walk(0).classify_row(sym(5), Some("blaze_ladder"), 3, false, RowKind::Instance, 0),
            HotRowDecision::CompileHot { reason: HotReason::FallbackHotCrateDepth, opt_tier: OptTier::FastDev }
        );
    }

    #[test]
    fn function_budget_reserves_specials_and_keeps_mandatory_rows() {
        let alloc = blaze_own::testing::heap().alloc();
        let config = HotBundleConfig { max_hot_symbols: 4, ..HotBundleConfig::DEFAULT };
        let policy = HotBundlePolicy::from_pgo_bytes(None, config, alloc).expect("fallback policy");
        let walk = policy.for_walk(2);
        let classify = |kind, root, functions| walk.classify_row(sym(1), None, 1, root, kind, functions);
        assert!(matches!(classify(RowKind::Instance, false, 1), HotRowDecision::CompileHot { .. }));
        assert_eq!(classify(RowKind::Instance, false, 2), HotRowDecision::SkipColdLazy);
        assert!(matches!(
            classify(RowKind::Instance, true, 2),
            HotRowDecision::CompileHot { reason: HotReason::EntryRoot, .. }
        ));
        assert_eq!(classify(RowKind::Static, false, 2), HotRowDecision::AdmitData);
        assert_eq!(classify(RowKind::ThreadLocal, false, 2), HotRowDecision::AdmitData);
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
