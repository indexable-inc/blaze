//! Dependency-ready scheduling, causal failure attribution and cluster ranking.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use blaze_hash::fnv1a_64;

use super::{
    CrateSpec, SemVer, SparseIndexCache,
    ledger::{CompilerLayer, FailKind, PassLayer, crate_id},
    normalize_error_text, semver_matches, shell_arg,
};

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) enum ScheduleOrder {
    #[default]
    Curriculum,
    Downloads,
    Fastest,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct CrateScheduleMeta {
    pub(crate) loc: u64,
    pub(crate) prior_elapsed_ms: Option<u64>,
    pub(crate) download_rank: usize,
    pub(crate) weight: u64,
}

/// The queue holds the canonical crate ID as the final tie-breaker.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum ScheduleKey {
    Curriculum(usize, u64, u64, u64, usize),
    Downloads(usize),
    Fastest(u64, u64, usize),
}

impl ScheduleOrder {
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            Self::Curriculum => "curriculum",
            Self::Downloads => "downloads",
            Self::Fastest => "fastest",
        }
    }

    pub(crate) fn parse(name: &str) -> Option<Self> {
        [Self::Curriculum, Self::Downloads, Self::Fastest]
            .into_iter()
            .find(|order| order.as_str() == name)
    }

    pub(crate) fn key(self, depth: usize, meta: &CrateScheduleMeta) -> ScheduleKey {
        let size = if meta.loc == 0 { meta.weight } else { meta.loc };
        match self {
            Self::Curriculum => ScheduleKey::Curriculum(
                depth,
                size.div_ceil(1000),
                meta.prior_elapsed_ms.unwrap_or(u64::MAX),
                size,
                meta.download_rank,
            ),
            Self::Downloads => ScheduleKey::Downloads(meta.download_rank),
            Self::Fastest => {
                ScheduleKey::Fastest(meta.prior_elapsed_ms.unwrap_or(u64::MAX), size, depth)
            }
        }
    }
}

/// Zero-cost policy seam (rule 78) enabling planted-bug controls in `blaze-sim` DSTs without
/// adding runtime overhead or dev-dependencies to production code.
pub(crate) trait SchedulerPolicy {
    /// When `true` (planted bug), failed root dependencies do NOT short-circuit or tag
    /// transitive downstream dependents with `blocked_by`.
    const SKIP_BLOCKED_BY_PROPAGATION: bool = false;
}

/// Production scheduler policy.
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct ShippedSchedulerPolicy;

impl SchedulerPolicy for ShippedSchedulerPolicy {}

/// One crate node in the in-corpus dependency DAG.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CrateNode {
    pub(crate) weight: u64,
    /// In-corpus dependencies that must pass before this crate runs.
    pub(crate) deps: Vec<String>,
}

/// Prune only predicates that are provably false on the host. Unknown cfg
/// keys stay unknown through negation, even in nested any/all groups.
pub(super) fn matches_host_target(target: &str) -> bool {
    fn evaluate(expr: &str, depth: u8) -> Option<bool> {
        let depth = depth.checked_sub(1)?;
        let expr = expr.trim();
        if let Some((op, body)) = expr.split_once('(') {
            let body = body.strip_suffix(')')?;
            let any = match op.trim() {
                "cfg" => return evaluate(body, depth),
                "not" => return evaluate(body, depth).map(|v| !v),
                "any" => true,
                "all" => false,
                _ => return None,
            };
            let mut level = 0_i32;
            let mut result = Some(!any);
            for arg in body.split(|ch| {
                match ch {
                    '(' => level = level.saturating_add(1),
                    ')' => level = level.saturating_sub(1),
                    ',' => return level == 0,
                    _ => {}
                }
                false
            }).filter(|arg| !arg.trim().is_empty()) {
                match evaluate(arg, depth) {
                    Some(value) if value == any => return Some(value),
                    None => result = None,
                    Some(_) => {}
                }
            }
            return result;
        }
        match expr {
            "windows" => Some(cfg!(windows)),
            "unix" => Some(cfg!(unix)),
            _ => {
                let (key, value) = expr.split_once('=')?;
                let host = match key.trim() {
                    "target_os" => std::env::consts::OS,
                    "target_arch" => std::env::consts::ARCH,
                    "target_family" => std::env::consts::FAMILY,
                    _ => return None,
                };
                Some(value.trim().trim_matches('"') == host)
            }
        }
    }

    if target.trim_start().starts_with("cfg") {
        return evaluate(target, 32) != Some(false);
    }
    // Explicit target triples can include vendor and ABI fields.
    let os = std::env::consts::OS;
    if let Some((prefix, _)) = target.split_once('-') {
        let arch = match prefix {
            "i386" | "i486" | "i586" | "i686" => "x86",
            "amd64" | "x86_64h" => "x86_64",
            "arm64" | "arm64e" | "arm64ec" | "arm64_32" | "aarch64_be" => "aarch64",
            "armeb" => "arm",
            "powerpc64le" | "ppc64le" | "ppc64" => "powerpc64",
            "ppc" => "powerpc",
            "mipsel" => "mips",
            "mips64el" => "mips64",
            value if value.starts_with("armv") || value.starts_with("thumb") => "arm",
            value if value.starts_with("riscv32") => "riscv32",
            value if value.starts_with("riscv64") => "riscv64",
            value => value,
        };
        if arch != std::env::consts::ARCH {
            return false;
        }
    }
    let mut fields = target.split('-').skip(1);
    let Some(first) = fields.next() else { return true };
    // Vendor-less triples include arm-linux-androideabi and x86_64-linux-gnu.
    let platform = match fields.next() {
        Some(abi) if abi.starts_with("gnu") || abi.starts_with("musl") || abi.starts_with("uclibc") => first,
        Some(platform) => platform,
        None => first,
    };
    match platform {
        "android" | "androideabi" => os == "android",
        "darwin" => os == "macos",
        value => value == os,
    }
}

#[cfg(test)]
#[test]
fn explicit_target_architecture_matches_host() {
    for (prefix, arch) in [
        ("i386", "x86"), ("i586", "x86"), ("i686", "x86"),
        ("amd64", "x86_64"), ("x86_64", "x86_64"),
        ("arm64", "aarch64"), ("aarch64", "aarch64"),
    ] {
        assert_eq!(
            matches_host_target(&format!("{prefix}-unknown-{}", std::env::consts::OS)),
            arch == std::env::consts::ARCH,
        );
    }
    assert_eq!(
        matches_host_target("i686-unknown-linux-gnu"),
        cfg!(all(target_arch = "x86", target_os = "linux")),
    );
    for os in ["netbsd", "freebsd", "openbsd", "solaris", "illumos", "dragonfly", "aix", "haiku"] {
        assert_eq!(
            matches_host_target(&format!("{}-unknown-{os}", std::env::consts::ARCH)),
            os == std::env::consts::OS,
        );
    }
}

/// Dependency DAG across the selected corpus crates.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct DepGraph {
    nodes: BTreeMap<String, CrateNode>,
    rdeps: BTreeMap<String, Vec<String>>,
    depths: BTreeMap<String, usize>,
}

impl DepGraph {
    pub(crate) fn new() -> DepGraph {
        Self::default()
    }

    pub(crate) fn add_crate(&mut self, id: String, weight: u64, deps: Vec<String>) {
        self.nodes.insert(id, CrateNode { weight, deps });
    }

    /// Prunes external (out-of-corpus) and self dependencies, deduplicates edges, and builds the
    /// deterministic reverse-dependency adjacency list (`rdeps`).
    pub(crate) fn finalize(&mut self) {
        let valid_ids: BTreeSet<String> = self.nodes.keys().cloned().collect();
        self.rdeps.clear();
        for id in &valid_ids {
            self.rdeps.insert(id.clone(), Vec::new());
        }
        let mut edges: Vec<(String, String)> = Vec::new();
        for (id, node) in &mut self.nodes {
            let mut dedup = BTreeSet::new();
            node.deps.retain(|dep| dep != id && valid_ids.contains(dep) && dedup.insert(dep.clone()));
            for dep in &node.deps {
                edges.push((dep.clone(), id.clone()));
            }
        }
        for (dep, dependent) in edges {
            if let Some(list) = self.rdeps.get_mut(&dep) {
                list.push(dependent);
            }
        }
        for list in self.rdeps.values_mut() {
            list.sort();
            list.dedup();
        }
        // Iterative postorder keeps long chains off the call stack. Ignore back edges
        // to active ancestors, memoizing each completed node exactly once.
        self.depths.clear();
        let mut visiting = BTreeSet::new();
        for start in self.nodes.keys() {
            let mut stack = vec![(start, false)];
            while let Some((id, exiting)) = stack.pop() {
                let Some(node) = self.nodes.get(id) else { continue };
                if exiting {
                    visiting.remove(id);
                    let depth = node.deps.iter()
                        .filter_map(|dep| self.depths.get(dep))
                        .max()
                        .map_or(0, |depth| depth.saturating_add(1));
                    self.depths.insert(id.clone(), depth);
                } else if !self.depths.contains_key(id) && visiting.insert(id) {
                    stack.push((id, true));
                    stack.extend(node.deps.iter().rev().map(|dep| (dep, false)));
                }
            }
        }
    }

    pub(crate) fn dep_depth(&self, id: &str) -> usize {
        self.depths.get(id).copied().unwrap_or(0)
    }

    pub(crate) fn node(&self, id: &str) -> Option<&CrateNode> {
        self.nodes.get(id)
    }

    pub(crate) fn rdeps_of(&self, id: &str) -> &[String] {
        self.rdeps.get(id).map_or(&[], Vec::as_slice)
    }

    /// Resolves in-corpus dependency edges for `specs` using the sparse crates.io index cache.
    /// Crates whose metadata is unavailable offline gracefully degrade to 0 in-corpus deps.
    pub(crate) fn from_sparse_index(specs: &[CrateSpec], index: &SparseIndexCache) -> DepGraph {
        let mut graph = DepGraph::new();
        // Map lowercase crate name -> candidate in-corpus `(SemVer, id)` entries for matching `req`.
        let mut by_name: BTreeMap<String, Vec<(Option<SemVer>, String)>> = BTreeMap::new();
        for spec in specs {
            let id = crate_id(&spec.name, &spec.version);
            by_name
                .entry(spec.name.to_ascii_lowercase())
                .or_default()
                .push((SemVer::parse(&spec.version), id));
        }

        for spec in specs {
            let id = crate_id(&spec.name, &spec.version);
            let mut deps = Vec::new();
            let version = if spec.project.is_none()
                && super::ledger::check_host_env_prefilter(
                    &spec.name, std::env::consts::OS, std::env::consts::ARCH,
                ).is_none()
            {
                match index.get(&spec.name) {
                    Ok(versions) => versions.into_iter().find(|v| v.vers == spec.version),
                    Err(e) => {
                        super::write_stderr(&format!("corpus: missing dependency metadata for {id}: {e}\n"));
                        None
                    }
                }
            } else {
                None
            };
            if let Some(ver) = version {
                let (optional, _) = super::expand_active_features(&ver, true, &[]);
                for dep in &ver.deps {
                    if dep.kind == "dev"
                        || (dep.optional && !optional.contains(&dep.alias))
                        || dep.target.as_deref().is_some_and(|target| !matches_host_target(target))
                    {
                        continue;
                    }
                    let dep_lower = dep.package.to_ascii_lowercase();
                    if let Some(candidates) = by_name.get(&dep_lower) {
                        // Only wire an in-corpus dependency edge when an in-corpus version actually
                        // satisfies the crate's semver requirement (never link incompatible versions).
                        let matched = candidates
                            .iter()
                            .filter(|(sv, _)| {
                                sv.as_ref().is_some_and(|s| semver_matches(&dep.req, s))
                            })
                            .max_by(|(a, _), (b, _)| match (a, b) {
                                (Some(sa), Some(sb)) => sa.cmp_ver(sb),
                                (None, _) | (Some(_), None) => std::cmp::Ordering::Equal,
                            });
                        if let Some((_, dep_id)) = matched {
                            deps.push(dep_id.clone());
                        }
                    }
                }
            }
            graph.add_crate(id, spec.estimated_weight.max(1), deps);
        }
        graph.finalize();
        graph
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum CascadeAttribution {
    DirectRoot,
    CascadeVictim { root_dep: String, root_cluster_id: Option<String> },
}

pub(crate) fn attribute_failure_root_dep(
    crate_id: &str,
    diagnostics: &str,
    first_error: &str,
    dep_graph: &DepGraph,
    direct_failures: &BTreeMap<String, DirectFailure>,
) -> CascadeAttribution {
    // Only consider evidence in a dependency's source tree or an explicit compiler
    // diagnostic. A passing reference to a dependency in a backtrace is insufficient.
    let mut seen = BTreeSet::from([crate_id]);
    let mut pending = VecDeque::from([crate_id]);
    let mut candidates = Vec::new();
    while let Some(id) = pending.pop_front() {
        if let Some(node) = dep_graph.node(id) {
            for dep in &node.deps {
                if seen.insert(dep.as_str()) {
                    pending.push_back(dep.as_str());
                    candidates.push(dep.as_str());
                }
            }
        }
    }
    let cleaned = super::strip_ansi(diagnostics).replace('\\', "/");
    let first = first_error.replace('\\', "/");
    let mut evidence = Vec::new();
    let secondary = |line: &str| {
        let line = line.trim_start_matches('=').trim_start();
        line.starts_with("note:") || line.starts_with("help:") || line.starts_with("warning")
    };
    if let Some(line) = first.lines().next().map(str::trim).filter(|line| !secondary(line)) {
        evidence.push(line);
    }
    let mut lines = cleaned.lines().map(str::trim).filter(|line| !line.is_empty());
    let primary = lines.find(|line| {
        line.starts_with("error:") || line.starts_with("error[")
            || line.starts_with("error compiling dependency ")
            || line.starts_with("in dependency ") || line.starts_with("dep:")
            || *line == first.trim()
    });
    if let Some(line) = primary {
        if !secondary(line) {
            evidence.push(line);
            if let Some(span) = lines.next().filter(|line| line.starts_with("-->")) {
                evidence.push(span);
            }
        }
    } else if let Some(span) = cleaned.trim_start().lines().next().filter(|l| l.starts_with("-->")) {
        evidence.push(span);
    }

    let mut matched = None;
    for line in evidence {
        let explicit = ["error compiling dependency `", "in dependency `"].into_iter()
            .find_map(|prefix| line.split_once(prefix)?.1.split_once('`').map(|(name, _)| name))
            .or_else(|| {
                line.split_whitespace().find_map(|word| {
                    word.trim_matches('`').strip_prefix("dep:")
                })
            });
        for &id in &candidates {
            let (name, version) = id.rsplit_once('@').unwrap_or((id, ""));
            let release = format!("{name}-{version}");
            let in_path = !version.is_empty() && line.split_whitespace().any(|word| {
                let path = word.trim_start_matches(['`', '"', '(']);
                path.split_once('/').is_some()
                    && path.split('/').any(|dir| dir == release)
            });
            if in_path || explicit == Some(name) || explicit == Some(id)
                || explicit == Some(release.as_str())
            {
                if matched.is_some_and(|previous| previous != id) {
                    return CascadeAttribution::DirectRoot;
                }
                matched = Some(id);
            }
        }
    }
    let Some(id) = matched else { return CascadeAttribution::DirectRoot };
    if direct_failures.get(id).is_some_and(|failure| !failure.can_block_build()) {
        return CascadeAttribution::DirectRoot;
    }
    let root = resolve_root(id, direct_failures);
    if root == crate_id || !seen.contains(root) {
        return CascadeAttribution::DirectRoot;
    }
    CascadeAttribution::CascadeVictim {
        root_dep: root.to_owned(),
        root_cluster_id: direct_failures.get(root).map(|f| f.cluster_id.clone()),
    }
}

/// Follow causal links to the terminal dependency. A cycle has no terminal
/// failure, so use the same lexicographically smallest cycle member for all tails.
pub(crate) fn resolve_root<'a>(
    id: &'a str,
    failures: &'a BTreeMap<String, DirectFailure>,
) -> &'a str {
    resolve_cause(id, failures).0
}

/// A terminal dependency outside the sweep has no record. Keep the last
/// observed failure's dependency-qualified fingerprint and diagnostics.
fn resolve_cause<'a>(
    mut id: &'a str,
    failures: &'a BTreeMap<String, DirectFailure>,
) -> (&'a str, Option<&'a DirectFailure>) {
    let mut seen = BTreeSet::new();
    let next = |key: &str| {
        let failure = failures.get(key)?;
        let parent = failure.root_failing_crate.as_deref()?;
        (failure.can_block_build() && failures.get(parent).is_none_or(DirectFailure::can_block_build))
            .then_some(parent)
    };
    let mut cause = failures.get(id);
    while let Some(parent) = next(id) {
        if !seen.insert(id) {
            let mut root = id;
            let mut cursor = parent;
            while cursor != id {
                root = root.min(cursor);
                let Some(next_id) = next(cursor) else { break };
                cursor = next_id;
            }
            return (root, failures.get(root));
        }
        id = parent;
        cause = failures.get(id).or(cause);
    }
    (id, cause)
}

/// The fourth key component is "self" for direct compiler bugs so identical
/// failures across leaf crates collapse. Cascades use "dep:<crate-id>".
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ClusterKey {
    pub(crate) layer: CompilerLayer,
    pub(crate) error_code_or_panic: String,
    pub(crate) compiler_site_or_op: String,
    pub(crate) root_failing_crate: String,
}

fn normalized_cause(raw: &str) -> String {
    let cleaned = normalize_error_text(raw);
    let mut words = Vec::new();
    let mut identifier = false;
    for token in cleaned.split_whitespace() {
        let word = token.trim_matches(|ch: char| !ch.is_ascii_alphanumeric() && ch != '-');
        let transient = word.starts_with("item-") || word.starts_with("0x")
            || (word.len() >= 8 && word.bytes().all(|b| b.is_ascii_hexdigit()))
            || word.bytes().all(|b| b.is_ascii_digit())
            || token.contains("::") || token.contains('/') || token.contains(".rs:")
            || token.contains("<path>") || token.contains("<hash>") || token.contains("<hex>");
        if identifier {
            words.push("<id>");
        } else if !transient {
            words.push(token);
        }
        identifier = matches!(word, "crate" | "dependency" | "function" | "item" | "module");
    }
    words.join(" ")
}

fn unsupported_op(text: &str) -> Option<String> {
    let lower = text.to_ascii_lowercase();
    for marker in ["direct fast isel does not support", "unsupportedop", "unsupported lir op", "unsupported "] {
        if let Some((_, tail)) = lower.split_once(marker) {
            if tail.trim_start().starts_with("<id>") {
                continue;
            }
            let op = tail.trim_start_matches(|c: char| !c.is_ascii_alphanumeric())
                .strip_prefix("op:").unwrap_or(tail)
                .trim_start_matches(|c: char| !c.is_ascii_alphanumeric())
                .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .next().unwrap_or("");
            if !op.is_empty() {
                return Some(format!("unsupportedop:{op}"));
            }
        }
    }
    None
}

fn compiler_site(text: &str) -> Option<String> {
    let (_, src) = text.split_once("crates/blaze-")?;
    let path = src.split_whitespace().next()?.split_once(".rs")?.0;
    path.contains("/src/").then(|| format!("crates/blaze-{path}.rs"))
}

pub(crate) fn root_cluster_id(
    layer: CompilerLayer,
    kind: &FailKind,
    signature: &str,
    diagnostics: &str,
    root_dep: Option<&str>,
) -> String {
    let phase = kind.slowest_phase();
    let panic_site = if let FailKind::IcePanic { panic_site, .. } = kind {
        panic_site.as_str()
    } else {
        ""
    };
    // Normalization replaces backticked operation names with <id>. Read
    // the original diagnostic before consulting signatures or generic sites.
    let site = phase.map(sanitize_tag)
        .or_else(|| [diagnostics, signature, panic_site].into_iter().find_map(unsupported_op))
        .or_else(|| [signature, panic_site, diagnostics].into_iter().find_map(compiler_site));
    let cause = match kind {
        FailKind::CompileError { code: Some(code), .. } => code.clone(),
        FailKind::IcePanic { message_template, .. } => {
            format!("{}:{}", kind.tag(), normalized_cause(message_template))
        }
        FailKind::CompileError { code: None, .. } | FailKind::TestFail { .. }
        | FailKind::ScopeRefusal { .. } | FailKind::FetchError { .. } if site.is_none() => {
            format!("{}:{}", kind.tag(), normalized_cause(signature))
        }
        FailKind::None | FailKind::SkippedPlatform | FailKind::UpstreamEnvFail { .. }
        | FailKind::BlockedBy { .. } | FailKind::PerfAnomaly { .. }
        | FailKind::RssAnomaly { .. } | FailKind::Timeout { .. } | FailKind::StallHang { .. }
        | FailKind::CompileError { code: None, .. } | FailKind::TestFail { .. }
        | FailKind::ScopeRefusal { .. }
        | FailKind::FetchError { .. } => kind.tag().to_owned(),
    };
    let key = ClusterKey {
        layer,
        error_code_or_panic: cause,
        compiler_site_or_op: site.unwrap_or_else(|| "unknown".to_owned()),
        root_failing_crate: root_dep.map_or_else(|| "self".to_owned(), |id| format!("dep:{id}")),
    };
    let input = format!("{}|{}|{}|{}", key.layer.as_str(), key.error_code_or_panic,
        key.compiler_site_or_op, key.root_failing_crate);
    let digest = fnv1a_64(input.as_bytes());
    let tag = sanitize_tag(&key.error_code_or_panic);
    let tier = key.layer.as_str().split(':').next().unwrap_or("unknown").to_ascii_lowercase();
    format!("{tier}-{tag}-{digest:016x}")
}

#[cfg(test)]
#[test]
fn raw_isel_operation_survives_signature_normalization() {
    let kind = FailKind::CompileError { code: None, message_template: String::new() };
    let cluster = |raw: &str| {
        root_cluster_id(
            CompilerLayer::L4JitLower, &kind, &super::normalize_error_text(raw), raw, None,
        )
    };
    let wide = "direct fast isel does not support `iconst_wide` at v42: unsupported type";
    let scalar = "direct fast isel does not support `iconst` at v42: unsupported type";
    assert_eq!(unsupported_op(wide).as_deref(), Some("unsupportedop:iconst_wide"));
    assert_ne!(cluster(wide), cluster(scalar));
    assert_eq!(cluster(wide), cluster("Direct(UnsupportedOp(iconst_wide))"));
}

/// Classify an already-normalized failure when raw diagnostics aren't available.
pub(crate) fn compute_cluster_id(
    fail_layer: PassLayer,
    fail_kind: &FailKind,
    normalized_signature: &str,
) -> String {
    let kind = super::Kind::from_target(fail_layer);
    let layer = super::ledger::classify_compiler_layer(
        None, kind, super::Status::CompileErr, fail_kind, "", normalized_signature,
    );
    root_cluster_id(layer, fail_kind, normalized_signature, "", None)
}

fn sanitize_tag(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len().min(24));
    for ch in raw.chars() {
        if out.len() >= 24 {
            break;
        }
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
        } else if (ch == '_' || ch == '-') && !out.is_empty() && !out.ends_with('_') {
            out.push('_');
        }
    }
    while out.ends_with('_') {
        out.pop();
    }
    if out.is_empty() { "unknown".to_owned() } else { out }
}

/// A crate that ran and failed. A root dependency identifies a cascade victim.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DirectFailure {
    pub(crate) crate_id: String,
    pub(crate) blocked_dependents: bool,
    pub(crate) fail_layer: PassLayer,
    pub(crate) fail_kind: FailKind,
    pub(crate) cluster_id: String,
    pub(crate) signature: String,
    pub(crate) elapsed_ms: u64,
    pub(crate) loc: u64,
    pub(crate) compiler_layer: CompilerLayer,
    pub(crate) suspected_compiler_crate: String,
    pub(crate) root_failing_crate: Option<String>,
}

impl DirectFailure {
    pub(super) fn can_block_build(&self) -> bool {
        self.blocked_dependents && !matches!(self.fail_kind, FailKind::FetchError { .. })
    }
}

/// Downstream crate short-circuited without execution because a root dependency failed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct BlockedEntry {
    pub(crate) crate_id: String,
    pub(crate) blocked_by: String,
    pub(crate) root_cluster_id: String,
    pub(crate) root_fail_layer: PassLayer,
}

/// Summary counters produced by `TopoScheduler`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct ScheduleStats {
    pub(crate) total_selected: usize,
    pub(crate) prior_passed_skipped: usize,
    pub(crate) executed: usize,
    pub(crate) passed: usize,
    pub(crate) direct_failed: usize,
    pub(crate) blocked_short_circuited: usize,
}

/// Sans-IO leaf-first topological DAG scheduler (Kahn forward-wake with ordered frontier).
pub(crate) struct TopoScheduler<P: SchedulerPolicy = ShippedSchedulerPolicy> {
    graph: DepGraph,
    selected: BTreeSet<String>,
    remaining_deps: BTreeMap<String, usize>,
    ready: BTreeSet<((usize, ScheduleKey), String)>,
    keys: BTreeMap<String, (usize, ScheduleKey)>,
    priority_pending: BTreeSet<String>,
    in_flight: BTreeSet<String>,
    passed: BTreeSet<String>,
    direct_failures: BTreeMap<String, DirectFailure>,
    blocked: BTreeMap<String, BlockedEntry>,
    blockers: BTreeMap<String, BTreeSet<String>>,
    nonblocking: BTreeSet<String>,
    self_clusters: BTreeMap<String, String>,
    prior_passed_skipped: usize,
    executed_count: usize,
    _policy: std::marker::PhantomData<P>,
}

impl<P: SchedulerPolicy> TopoScheduler<P> {
    /// Initializes a bottom-up scheduler over `selected_ids`.
    ///
    /// Crates in `prior_passed` (already at or above target layer from `--frontier` / `--cluster`)
    /// are treated as already satisfied so their dependents unlock immediately without re-running.
    pub(crate) fn new(
        graph: DepGraph,
        selected_ids: &[String],
        prior_passed: &BTreeSet<String>,
    ) -> TopoScheduler<P> {
        Self::new_with_order(graph, selected_ids, prior_passed, ScheduleOrder::Curriculum, BTreeMap::new())
    }

    pub(crate) fn new_with_order(
        graph: DepGraph,
        selected_ids: &[String],
        prior_passed: &BTreeSet<String>,
        order: ScheduleOrder,
        mut hints: BTreeMap<String, CrateScheduleMeta>,
    ) -> Self {
        let selected: BTreeSet<String> = selected_ids.iter().cloned().collect();
        let mut remaining_deps = BTreeMap::new();
        let mut ready = BTreeSet::new();
        let mut keys = BTreeMap::new();

        for (download_rank, id) in selected_ids.iter().enumerate() {
            let node = graph.node(id);
            let meta = hints.remove(id).unwrap_or_else(|| CrateScheduleMeta {
                download_rank,
                weight: node.map_or(1, |n| n.weight),
                ..CrateScheduleMeta::default()
            });
            let key = (usize::MAX, order.key(graph.dep_depth(id), &meta));
            keys.insert(id.clone(), key);
            let unsatisfied = node.map_or(0, |n| {
                n.deps.iter()
                    .filter(|dep| selected.contains(*dep) && !prior_passed.contains(*dep))
                    .count()
            });
            remaining_deps.insert(id.clone(), unsatisfied);
            if unsatisfied == 0 && !prior_passed.contains(id) {
                ready.insert((key, id.clone()));
            }
        }

        TopoScheduler {
            graph,
            keys,
            priority_pending: BTreeSet::new(),
            selected,
            remaining_deps,
            ready,
            in_flight: BTreeSet::new(),
            passed: prior_passed.clone(),
            direct_failures: BTreeMap::new(),
            blocked: BTreeMap::new(),
            blockers: BTreeMap::new(),
            nonblocking: BTreeSet::new(),
            self_clusters: BTreeMap::new(),
            prior_passed_skipped: prior_passed.len(),
            executed_count: 0,
            _policy: std::marker::PhantomData,
        }
    }

    pub(crate) fn graph(&self) -> &DepGraph {
        &self.graph
    }

    /// Promote representatives together with the prerequisites that unlock them.
    pub(crate) fn prioritize(&mut self, ids: &[String]) {
        for (rank, id) in ids.iter().enumerate() {
            let mut stack = vec![id];
            while let Some(next) = stack.pop() {
                let Some(key) = self.keys.get_mut(next) else { continue };
                if key.0 <= rank || self.passed.contains(next) {
                    continue;
                }
                key.0 = rank;
                self.priority_pending.insert(next.clone());
                if let Some(node) = self.graph.node(next) {
                    stack.extend(&node.deps);
                }
            }
        }
        for (_, id) in std::mem::take(&mut self.ready) {
            self.enqueue(id);
        }
    }

    fn enqueue(&mut self, id: String) {
        if let Some(&key) = self.keys.get(&id) {
            self.ready.insert((key, id));
        }
    }

    /// Iterative Kosaraju over unresolved crates. Walk dependents first so
    /// the second pass sees prerequisite components before their consumers.
    fn source_component_candidate(&self) -> Option<String> {
        let unresolved = |id: &str| {
            self.selected.contains(id) && !self.passed.contains(id)
                && !self.direct_failures.contains_key(id) && !self.blocked.contains_key(id)
        };
        let mut seen: BTreeSet<&String> = BTreeSet::new();
        let mut postorder = Vec::new();
        for start in &self.selected {
            if !unresolved(start) || seen.contains(start) {
                continue;
            }
            let mut stack = vec![(start, false)];
            while let Some((id, exiting)) = stack.pop() {
                if exiting {
                    postorder.push(id);
                } else if seen.insert(id) {
                    stack.push((id, true));
                    stack.extend(self.graph.rdeps_of(id).iter()
                        .filter(|dep| unresolved(dep)).map(|dep| (dep, false)));
                }
            }
        }

        let mut best = None;
        for start in postorder.into_iter().rev() {
            if !seen.remove(start) {
                continue;
            }
            let mut members = BTreeSet::from([start]);
            let mut stack = vec![start];
            let mut source = true;
            while let Some(id) = stack.pop() {
                if let Some(node) = self.graph.node(id) {
                    for dep in &node.deps {
                        if seen.remove(dep) {
                            members.insert(dep);
                            stack.push(dep);
                        } else if unresolved(dep) && !members.contains(dep) {
                            // An earlier component owns this prerequisite.
                            source = false;
                        }
                    }
                }
            }
            if source {
                for id in members {
                    let candidate = (self.keys.get(id), id);
                    best = Some(best.map_or(candidate, |old| std::cmp::min(old, candidate)));
                }
            }
        }
        best.map(|(_, id)| id.clone())
    }

    /// Claims the first dependency-ready crate in the configured order.
    /// Returns `None` if all remaining crates are in-flight or blocked; breaks any rare metadata
    /// cycle deterministically if no crates are in-flight and unresolved nodes remain.
    pub(crate) fn next_ready(&mut self) -> Option<String> {
        // Keep ordinary jobs queued until every representative has been claimed
        // or blocked, even if some of its prerequisites are still in flight.
        while self.priority_pending.is_empty()
            || self.ready.first().is_some_and(|((rank, _), _)| *rank != usize::MAX)
        {
            let Some((_, id)) = self.ready.pop_first() else { break };
            if self.blocked.contains_key(&id)
                || self.passed.contains(&id)
                || self.direct_failures.contains_key(&id)
                || self.in_flight.contains(&id)
            {
                continue;
            }
            self.priority_pending.remove(&id);
            self.in_flight.insert(id.clone());
            self.executed_count = self.executed_count.saturating_add(1);
            return Some(id);
        }

        if self.in_flight.is_empty() {
            if let Some(id) = self.source_component_candidate() {
                self.priority_pending.remove(&id);
                self.in_flight.insert(id.clone());
                self.executed_count = self.executed_count.saturating_add(1);
                return Some(id);
            }
        }
        None
    }

    /// Marks `id` as passed and forward-wakes any reverse dependents whose last dep just passed.
    pub(crate) fn mark_passed(&mut self, id: &str) {
        self.in_flight.remove(id);
        self.passed.insert(id.to_owned());
        self.wake_dependents(id);
    }

    /// The library is usable even when its tests or resource budget failed.
    pub(crate) fn mark_failed_nonblocking(&mut self, failure: DirectFailure) {
        let id = failure.crate_id.clone();
        self.in_flight.remove(&id);
        self.nonblocking.insert(id.clone());
        self.direct_failures.insert(id.clone(), failure);
        self.wake_dependents(&id);
    }

    fn wake_dependents(&mut self, id: &str) {
        let rdeps: Vec<String> = self.graph.rdeps_of(id).to_vec();
        for rdep in rdeps {
            if !self.selected.contains(&rdep) || self.blocked.contains_key(&rdep) {
                continue;
            }
            if let Some(rem) = self.remaining_deps.get_mut(&rdep) {
                *rem = rem.saturating_sub(1);
                if *rem == 0
                    && !self.passed.contains(&rdep)
                    && !self.direct_failures.contains_key(&rdep)
                    && !self.in_flight.contains(&rdep)
                {
                    self.enqueue(rdep);
                }
            }
        }
    }

    /// Records a direct failure for `id` and (unless `P::SKIP_BLOCKED_BY_PROPAGATION` is set)
    /// immediately short-circuits all transitive downstream dependents, returning the newly
    /// blocked entries so callers can persist them to the ledger immediately.
    pub(crate) fn mark_failed(&mut self, failure: DirectFailure) -> Vec<BlockedEntry> {
        let root_id = failure.crate_id.clone();
        let blocked_by = failure.root_failing_crate.clone().unwrap_or_else(|| root_id.clone());
        let root_cluster_id = failure.cluster_id.clone();
        let root_fail_layer = failure.fail_layer;
        self.in_flight.remove(&root_id);
        self.direct_failures.insert(root_id.clone(), failure);

        if P::SKIP_BLOCKED_BY_PROPAGATION {
            self.wake_dependents(&root_id);
            return Vec::new();
        }

        // Normal shipped behavior: BFS over reverse dependents and short-circuit immediately.
        let mut newly_blocked = Vec::new();
        let mut queue: VecDeque<_> = self.graph.rdeps_of(&root_id).iter().cloned().collect();
        while let Some(dep_id) = queue.pop_front() {
            if !self.selected.contains(&dep_id)
                || self.passed.contains(&dep_id)
                || self.direct_failures.contains_key(&dep_id)
                || self.in_flight.contains(&dep_id)
                || !self.blockers.entry(dep_id.clone()).or_default().insert(root_id.clone())
            {
                continue;
            }
            // Forward each cause once per node, even across a shared subtree.
            queue.extend(self.graph.rdeps_of(&dep_id).iter().cloned());
            // A later completion may replace a provisional blocker. Count the
            // crate only once and use the final map for ledger reconciliation.
            let previous = self.blocked.get(&dep_id);
            if previous.is_some_and(|old| {
                (&old.blocked_by, &old.root_cluster_id, old.root_fail_layer)
                    <= (&blocked_by, &root_cluster_id, root_fail_layer)
            }) {
                continue;
            }
            let first = previous.is_none();
            let entry = BlockedEntry {
                crate_id: dep_id.clone(),
                blocked_by: blocked_by.clone(),
                root_cluster_id: root_cluster_id.clone(),
                root_fail_layer,
            };
            self.priority_pending.remove(&dep_id);
            self.blocked.insert(dep_id.clone(), entry.clone());
            if first {
                newly_blocked.push(entry);
            }
        }
        // next_ready discards blocked entries lazily.
        newly_blocked
    }

    pub(crate) fn is_done(&self) -> bool {
        self.in_flight.is_empty()
            && self.selected.iter().all(|id| {
                self.passed.contains(id)
                    || self.direct_failures.contains_key(id)
                    || self.blocked.contains_key(id)
            })
    }

    pub(crate) fn has_in_flight(&self) -> bool {
        !self.in_flight.is_empty()
    }

    pub(crate) fn direct_failures(&self) -> &BTreeMap<String, DirectFailure> {
        &self.direct_failures
    }

    pub(crate) fn blocked_entries(&self) -> &BTreeMap<String, BlockedEntry> {
        &self.blocked
    }

    pub(crate) fn record_self_cluster(&mut self, id: &str, cluster_id: &str) {
        self.self_clusters.insert(id.to_owned(), cluster_id.to_owned());
    }

    /// Re-evaluate every candidate after the last worker finishes. Ordering
    /// provisional IDs before resolving their causal links can pick a different
    /// winner when a late dependency changes one of those IDs.
    pub(crate) fn reconcile_blockers(&mut self) {
        for (id, failure) in &self.direct_failures {
            if !failure.can_block_build() {
                self.nonblocking.insert(id.clone());
            }
        }
        for (id, failure) in &mut self.direct_failures {
            if let Some(parent) = &failure.root_failing_crate
                && (self.nonblocking.contains(id) || self.nonblocking.contains(parent)
                    || self.passed.contains(parent) || self.blocked.contains_key(parent))
            {
                failure.root_failing_crate = None;
                if let Some(original) = self.self_clusters.remove(id) {
                    failure.cluster_id = original;
                }
            }
        }
        for (id, entry) in &mut self.blocked {
            if let Some((root, cause)) = Self::winner(&self.blockers, &self.direct_failures, id) {
                root.clone_into(&mut entry.blocked_by);
                entry.root_cluster_id.clone_from(&cause.cluster_id);
                entry.root_fail_layer = cause.fail_layer;
            }
        }
    }

    fn winner<'a>(
        blockers: &'a BTreeMap<String, BTreeSet<String>>,
        failures: &'a BTreeMap<String, DirectFailure>,
        id: &str,
    ) -> Option<(&'a str, &'a DirectFailure)> {
        blockers.get(id)?.iter().filter_map(|candidate| {
            let (root, cause) = resolve_cause(candidate, failures);
            Some((root, cause?))
        }).min_by_key(|(root, cause)| (*root, &cause.cluster_id, cause.fail_layer, &cause.crate_id))
    }

    pub(crate) fn blocking_failure(&self, id: &str) -> Option<&DirectFailure> {
        Self::winner(&self.blockers, &self.direct_failures, id).map(|(_, cause)| cause)
    }

    pub(crate) fn stats(&self) -> ScheduleStats {
        let selected_passed = self.selected.iter().filter(|id| self.passed.contains(*id)).count();
        ScheduleStats {
            total_selected: self.selected.len(),
            prior_passed_skipped: self.prior_passed_skipped,
            executed: self.executed_count,
            passed: selected_passed,
            direct_failed: self.direct_failures.values()
                .filter(|failure| failure.root_failing_crate.is_none()).count(),
            blocked_short_circuited: self.blocked.len(),
        }
    }
}

#[cfg(test)]
#[test]
fn cycle_break_respects_external_dependencies_before_download_rank() {
    let ids = ["app", "c", "d", "a", "b"].map(str::to_owned);
    let mut graph = DepGraph::new();
    graph.add_crate("app".to_owned(), 1, vec!["a".to_owned(), "d".to_owned()]);
    graph.add_crate("c".to_owned(), 1, vec!["d".to_owned()]);
    graph.add_crate("d".to_owned(), 1, vec!["c".to_owned(), "b".to_owned()]);
    graph.add_crate("a".to_owned(), 1, vec!["b".to_owned()]);
    graph.add_crate("b".to_owned(), 1, vec!["a".to_owned()]);
    graph.finalize();
    let mut scheduler = TopoScheduler::<ShippedSchedulerPolicy>::new_with_order(
        graph, &ids, &BTreeSet::new(), ScheduleOrder::Downloads, BTreeMap::new(),
    );
    for expected in ["a", "b", "c", "d", "app"] {
        assert_eq!(scheduler.next_ready().as_deref(), Some(expected));
        scheduler.mark_passed(expected);
    }
    assert!(scheduler.is_done());
}

#[cfg(test)]
#[test]
fn unrelated_dependency_failures_cannot_own_a_compiler_cascade() {
    let ids = ["dep", "client", "data", "app"].map(str::to_owned);
    let mut graph = DepGraph::new();
    graph.add_crate("dep".to_owned(), 1, vec![]);
    graph.add_crate("client".to_owned(), 1, vec!["dep".to_owned()]);
    graph.add_crate("data".to_owned(), 1, vec![]);
    graph.add_crate("app".to_owned(), 1, vec!["client".to_owned(), "data".to_owned()]);
    graph.finalize();
    let failure = |id: &str, fail_kind| DirectFailure {
        crate_id: id.to_owned(),
        blocked_dependents: true,
        fail_kind,
        fail_layer: PassLayer::L2CheckTypeckBorrow,
        compiler_layer: CompilerLayer::L2TypeckBorrow,
        suspected_compiler_crate: "blaze-typeck".to_owned(),
        signature: id.to_owned(),
        cluster_id: id.to_owned(),
        root_failing_crate: None,
        elapsed_ms: 1,
        loc: 1,
    };
    for kind in [
        FailKind::TestFail { message_template: "assertion".to_owned() },
        FailKind::PerfAnomaly {
            slowest_phase: "check".to_owned(), ms_per_kloc: 10, fuel_exhausted: false,
        },
        FailKind::RssAnomaly {
            slowest_phase: "check".to_owned(), rss_mb_per_kloc: 10, peak_rss_kb: 100,
        },
    ] {
        let mut sched = TopoScheduler::<ShippedSchedulerPolicy>::new(
            graph.clone(), &ids, &BTreeSet::new(),
        );
        sched.mark_failed_nonblocking(DirectFailure {
            blocked_dependents: false,
            ..failure("dep", kind)
        });
        assert_eq!(
            attribute_failure_root_dep("client", "in dependency `dep`", "", &graph, sched.direct_failures()),
            CascadeAttribution::DirectRoot,
        );
        let mut client = failure("client", FailKind::CompileError {
            code: None, message_template: "type mismatch".to_owned(),
        });
        sched.record_self_cluster("client", "original");
        client.root_failing_crate = Some("dep".to_owned());
        sched.mark_failed(failure("data", FailKind::FetchError { reason: "offline".to_owned() }));
        sched.mark_failed(client);
        sched.reconcile_blockers();
        assert_eq!(sched.blocking_failure("app").map(|f| f.crate_id.as_str()), Some("client"));
        assert_eq!(sched.blocked_entries().get("app").map(|b| b.blocked_by.as_str()), Some("client"));
        let clusters = rank_clusters(sched.direct_failures(), sched.blocked_entries(), &BTreeMap::new());
        assert_eq!(clusters.len(), 2);
        assert_eq!(clusters.first().map(|c| (c.cluster_id.as_str(), c.blast_radius)), Some(("original", 2)));
    }
}

/// Root failure and all unique affected crates, including executed cascade victims.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct BlastRadiusCluster {
    pub(crate) rank: usize,
    pub(crate) cluster_id: String,
    pub(crate) fail_layer: PassLayer,
    pub(crate) fail_kind_tag: String,
    pub(crate) slowest_phase: Option<String>,
    pub(crate) signature: String,
    pub(crate) direct_failures: Vec<String>,
    pub(crate) transitive_blocked: Vec<String>,
    pub(crate) blast_radius: usize,
    pub(crate) fastest_example: String,
    pub(crate) repro_path: Option<String>,
    pub(crate) unique_crates_unblocked: usize,
    pub(crate) smallest_crate: String,
    pub(crate) smallest_crate_loc: u64,
    pub(crate) root_dep: Option<String>,
    pub(crate) root_failing_crate: Option<String>,
    pub(crate) compiler_layer: CompilerLayer,
    pub(crate) suspected_compiler_crate: String,
    pub(crate) cascade_crates: Vec<String>,
    pub(crate) verify_cmd: String,
}

impl BlastRadiusCluster {
    pub(crate) fn refresh_verify_cmd(
        &mut self, blaze: &str, offline: bool, has_lib: bool, hermetic_tests: bool,
    ) {
        let exe = shell_arg(blaze);
        self.verify_cmd = if let Some(path) = &self.repro_path {
            let mut cmd = format!("{exe} {} {}", self.fail_layer.subcommand(), shell_arg(path));
            if offline {
                cmd.push_str(" --offline");
            }
            if hermetic_tests && self.fail_layer == PassLayer::L4TestParity {
                if has_lib {
                    cmd.push_str(" --lib");
                }
                cmd.push(' ');
                cmd.push_str(&super::promotion::HERMETIC_TEST_FLAGS.join(" "));
            }
            cmd
        } else {
            format!("{exe} run -q -p scripts --bin corpus -- --only {} --blaze {exe} --full-sweep --no-shrink --target-layer {}",
                shell_arg(&self.smallest_crate), self.fail_layer.short_tag())
        };
    }
}

/// Rank by the cardinality of the union, even when a victim was also short-circuited.
pub(crate) fn rank_clusters(
    direct_failures: &BTreeMap<String, DirectFailure>,
    blocked: &BTreeMap<String, BlockedEntry>,
    repro_paths: &BTreeMap<String, String>,
) -> Vec<BlastRadiusCluster> {
    #[derive(Default)]
    struct Accum<'a> {
        failures: Vec<(&'a DirectFailure, &'a str)>,
        blocked: BTreeSet<String>,
    }

    let mut groups: BTreeMap<String, Accum<'_>> = BTreeMap::new();
    for failure in direct_failures.values() {
        let (root_id, cause) = resolve_cause(&failure.crate_id, direct_failures);
        let root = cause.unwrap_or(failure);
        // Preparation failures still block dependents but cannot identify a compiler bug.
        if matches!(root.fail_kind, FailKind::FetchError { .. })
            || matches!(failure.fail_kind, FailKind::FetchError { .. })
        {
            continue;
        }
        groups.entry(root.cluster_id.clone()).or_default().failures.push((failure, root_id));
    }
    for entry in blocked.values() {
        // An optional dependency can finish after its victim. Prefer its final
        // cluster over the provisional dependency fingerprint in that case.
        let cid = match resolve_cause(&entry.blocked_by, direct_failures).1 {
            Some(failure) if failure.can_block_build() => &failure.cluster_id,
            Some(_) => continue,
            None => &entry.root_cluster_id,
        };
        if let Some(acc) = groups.get_mut(cid) {
            acc.blocked.insert(entry.crate_id.clone());
        }
    }

    let mut clusters = Vec::with_capacity(groups.len());
    for (cluster_id, acc) in groups {
        // A cascade-only cluster still needs a runnable example when its failing
        // dependency is out of scope for this iteration.
        let direct_available = acc.failures.iter().any(|(f, id)| f.crate_id == *id);
        let candidates = acc.failures.iter().copied()
            .filter_map(|(f, id)| (!direct_available || f.crate_id == id).then_some(f));
        let Some(example) = candidates.clone().min_by_key(|f| (
            f.loc == 0, f.loc, f.elapsed_ms, f.crate_id.len(), f.crate_id.as_str(),
        )) else { continue };
        let Some(fastest) = candidates.min_by_key(|f| (
            f.elapsed_ms, f.loc == 0, f.loc, f.crate_id.len(), f.crate_id.as_str(),
        )) else { continue };
        let root_dep = acc.failures.iter()
            .filter_map(|(failure, id)| (failure.crate_id != *id).then_some(*id))
            .min().map(str::to_owned);
        let mut direct = BTreeSet::new();
        let mut cascade = BTreeSet::new();
        for (f, id) in acc.failures {
            if f.crate_id == id {
                direct.insert(f.crate_id.clone());
            } else {
                cascade.insert(f.crate_id.clone());
            }
        }
        let mut unique = direct.clone();
        unique.extend(cascade.iter().cloned());
        unique.extend(acc.blocked.iter().cloned());
        let mut cluster = BlastRadiusCluster {
            rank: 0,
            repro_path: repro_paths.get(&cluster_id).cloned(),
            cluster_id,
            fail_layer: example.fail_layer,
            fail_kind_tag: example.fail_kind.tag().to_owned(),
            slowest_phase: example.fail_kind.slowest_phase().map(str::to_owned),
            signature: normalized_cause(&example.signature),
            direct_failures: direct.into_iter().collect(),
            transitive_blocked: acc.blocked.into_iter().collect(),
            blast_radius: unique.len(),
            unique_crates_unblocked: unique.len(),
            fastest_example: fastest.crate_id.clone(),
            smallest_crate: example.crate_id.clone(),
            smallest_crate_loc: example.loc,
            root_failing_crate: Some(root_dep.clone().unwrap_or_else(|| example.crate_id.clone())),
            root_dep,
            compiler_layer: example.compiler_layer,
            suspected_compiler_crate: example.suspected_compiler_crate.clone(),
            cascade_crates: cascade.into_iter().collect(),
            verify_cmd: String::new(),
        };
        cluster.refresh_verify_cmd("blaze", false, true, true);
        clusters.push(cluster);
    }

    clusters.sort_by(|a, b| {
        b.unique_crates_unblocked
            .cmp(&a.unique_crates_unblocked)
            .then_with(|| b.direct_failures.len().cmp(&a.direct_failures.len()))
            .then_with(|| a.cluster_id.cmp(&b.cluster_id))
    });
    for (idx, cluster) in clusters.iter_mut().enumerate() {
        cluster.rank = idx.saturating_add(1);
    }
    clusters
}
