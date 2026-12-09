//! Causal Decision & KPI Engine (`#![blaze::sans_io]`, 0 `unsafe`, 0 external crates):
//! - Typed `KpiSample` & `KpiConfounders`
//! - Bayesian Online Change-Point Detection (Adams & MacKay BOCPD, NIG conjugate Student-t)
//! - Confounder Stratification (Pearl back-door adjustment)
//! - Interventional Interleaved A/B (`A, B, B, A, ...`) with exact Bayes Factor BF10,
//!   Hodges-Lehmann median shift, 95% credible interval, and causal metric attribution.
#![blaze::sans_io]

use std::collections::BTreeMap;

use blaze_script::json;

use super::decision::finite_or;

const BOCPD_MAX_RUN_LEN: usize = 128;
const BOCPD_HAZARD: f64 = 1.0 / 40.0;
const BOCPD_KAPPA0: f64 = 0.05;
const BOCPD_ALPHA0: f64 = 2.0;
const BOCPD_BETA0: f64 = 2.0;
pub(super) const BOCPD_ALERT_THRESHOLD: f64 = 0.55;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct KpiConfounders {
    pub(super) cores: u32,
    pub(super) cpu_load_milli: u32,
    pub(super) warm_vs_cold: String,
    pub(super) thermal: String,
}

impl KpiConfounders {
    pub(super) fn cpu_load_bucket(&self) -> &'static str {
        if self.cpu_load_milli < 250 {
            "idle"
        } else if self.cpu_load_milli < 750 {
            "moderate"
        } else {
            "heavy"
        }
    }

    pub(super) fn stratum_key(&self) -> String {
        format!("{}:c{}:{}", self.warm_vs_cold, self.cores, self.cpu_load_bucket())
    }

    pub(super) fn snapshot(&self) -> json::Value {
        json::object([
            ("cores", json::of(&self.cores)),
            ("cpu_load_milli", json::of(&self.cpu_load_milli)),
            ("cpu_load_bucket", json::text(self.cpu_load_bucket())),
            ("warm_vs_cold", json::text(&self.warm_vs_cold)),
            ("thermal", json::text(&self.thermal)),
        ])
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct KpiSample {
    pub(super) revision_id: String,
    pub(super) crate_name: String,
    pub(super) cold_ms: f64,
    pub(super) warm_ms: f64,
    pub(super) inc_ms: f64,
    pub(super) rss_mb: f64,
    pub(super) binary_bytes: u64,
    pub(super) fsyncs: u64,
    pub(super) inlines: u64,
    pub(super) parallelism: f64,
    pub(super) brier_score: f64,
    pub(super) confounders: KpiConfounders,
    pub(super) ts_epoch_s: u64,
}

impl KpiSample {
    pub(super) fn metric_value(&self, metric: KpiMetric) -> f64 {
        match metric {
            KpiMetric::ColdMs => self.cold_ms,
            KpiMetric::WarmMs => self.warm_ms,
            KpiMetric::IncMs => self.inc_ms,
            KpiMetric::RssMb => self.rss_mb,
            KpiMetric::BinaryBytes => self.binary_bytes as f64,
            KpiMetric::Fsyncs => self.fsyncs as f64,
            KpiMetric::Inlines => self.inlines as f64,
            KpiMetric::Parallelism => self.parallelism,
            KpiMetric::BrierScore => self.brier_score,
        }
    }

    pub(super) fn snapshot(&self) -> json::Value {
        json::object([
            ("revision_id", json::text(&self.revision_id)),
            ("crate", json::text(&self.crate_name)),
            ("cold_ms", json::of(&finite_or(self.cold_ms, 0.0))),
            ("warm_ms", json::of(&finite_or(self.warm_ms, 0.0))),
            ("inc_ms", json::of(&finite_or(self.inc_ms, 0.0))),
            ("rss_mb", json::of(&finite_or(self.rss_mb, 0.0))),
            ("binary_bytes", json::of(&self.binary_bytes)),
            ("fsyncs", json::of(&self.fsyncs)),
            ("inlines", json::of(&self.inlines)),
            ("parallelism", json::of(&finite_or(self.parallelism, 0.0))),
            ("brier_score", json::of(&finite_or(self.brier_score, 0.0))),
            ("confounders", self.confounders.snapshot()),
            ("ts_epoch_s", json::of(&self.ts_epoch_s)),
        ])
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum KpiMetric {
    ColdMs,
    WarmMs,
    IncMs,
    RssMb,
    BinaryBytes,
    Fsyncs,
    Inlines,
    Parallelism,
    BrierScore,
}

impl KpiMetric {
    pub(super) fn as_str(self) -> &'static str {
        match self {
            Self::ColdMs => "cold_ms",
            Self::WarmMs => "warm_ms",
            Self::IncMs => "inc_ms",
            Self::RssMb => "rss_mb",
            Self::BinaryBytes => "binary_bytes",
            Self::Fsyncs => "fsyncs",
            Self::Inlines => "inlines",
            Self::Parallelism => "parallelism",
            Self::BrierScore => "brier_score",
        }
    }

    pub(super) fn parse(raw: &str) -> Result<Self, String> {
        match raw {
            "cold_ms" => Ok(Self::ColdMs),
            "warm_ms" => Ok(Self::WarmMs),
            "inc_ms" => Ok(Self::IncMs),
            "rss_mb" => Ok(Self::RssMb),
            "binary_bytes" => Ok(Self::BinaryBytes),
            "fsyncs" => Ok(Self::Fsyncs),
            "inlines" => Ok(Self::Inlines),
            "parallelism" => Ok(Self::Parallelism),
            "brier_score" => Ok(Self::BrierScore),
            other => Err(format!("unknown KPI metric {other:?}")),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct BocpdPoint {
    pub(super) index: usize,
    pub(super) revision_id: String,
    pub(super) value: f64,
    pub(super) map_run_length: usize,
    pub(super) p_changepoint: f64,
    pub(super) alert: bool,
}

impl BocpdPoint {
    pub(super) fn snapshot(&self) -> json::Value {
        json::object([
            ("index", json::of(&self.index)),
            ("revision_id", json::text(&self.revision_id)),
            ("value", json::of(&finite_or(self.value, 0.0))),
            ("map_run_length", json::of(&self.map_run_length)),
            ("p_changepoint", json::of(&finite_or(self.p_changepoint, 0.0))),
            ("alert", json::of(&self.alert)),
        ])
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct BocpdReport {
    pub(super) metric: KpiMetric,
    pub(super) points: Vec<BocpdPoint>,
    pub(super) changepoints: Vec<usize>,
}

impl BocpdReport {
    pub(super) fn snapshot(&self) -> json::Value {
        json::object([
            ("metric", json::text(self.metric.as_str())),
            ("points", json::list(self.points.iter().map(BocpdPoint::snapshot))),
            ("changepoints", json::of(&self.changepoints)),
        ])
    }
}

#[derive(Clone, Copy)]
struct NigParams {
    mu: f64,
    kappa: f64,
    alpha: f64,
    beta: f64,
}

impl NigParams {
    const PRIOR: Self = Self {
        mu: 0.0,
        kappa: BOCPD_KAPPA0,
        alpha: BOCPD_ALPHA0,
        beta: BOCPD_BETA0,
    };

    fn predictive_log_pdf(self, x: f64) -> f64 {
        let nu = 2.0 * self.alpha;
        let var = (self.beta * (self.kappa + 1.0)) / (self.alpha * self.kappa).max(1e-12);
        let scale = var.max(1e-12).sqrt();
        student_t_log_pdf(x, nu, self.mu, scale)
    }

    fn update(self, x: f64) -> Self {
        let kappa_n = self.kappa + 1.0;
        let mu_n = (self.kappa * self.mu + x) / kappa_n;
        let alpha_n = self.alpha + 0.5;
        let diff = x - self.mu;
        let beta_n = self.beta + (self.kappa * diff * diff) / (2.0 * kappa_n);
        Self { mu: mu_n, kappa: kappa_n, alpha: alpha_n, beta: beta_n }
    }
}

/// Runs Adams & MacKay (2007) Bayesian Online Change-Point Detection on `(revision_id, value)`
/// observations with scale-invariant NIG conjugate Student-t predictive densities.
pub(super) fn bocpd_detect(
    series: &[(String, f64)],
    metric: KpiMetric,
) -> BocpdReport {
    if series.is_empty() {
        return BocpdReport { metric, points: Vec::new(), changepoints: Vec::new() };
    }
    let values: Vec<f64> = series.iter().map(|(_, v)| finite_or(*v, 0.0)).collect();
    let (mu_init, sigma_init) = baseline_scale(&values);

    let mut run_probs = vec![1.0_f64];
    let mut params = vec![NigParams::PRIOR];
    let mut run_posteriors: Vec<Vec<f64>> = Vec::with_capacity(values.len());
    let mut map_lengths = Vec::with_capacity(values.len());

    for &raw_x in &values {
        let z = (raw_x - mu_init) / sigma_init;
        let log_preds: Vec<f64> = params.iter().map(|p| p.predictive_log_pdf(z)).collect();
        let max_lp = log_preds.iter().copied().fold(f64::NEG_INFINITY, f64::max);

        let mut growth = Vec::with_capacity(run_probs.len() + 1);
        let mut cp_mass = 0.0_f64;
        growth.push(0.0);

        for (r, (&prob, &lp)) in run_probs.iter().zip(&log_preds).enumerate() {
            let pred = (lp - max_lp).exp();
            let joint = prob * pred;
            cp_mass += joint * BOCPD_HAZARD;
            if r + 1 < BOCPD_MAX_RUN_LEN {
                growth.push(joint * (1.0 - BOCPD_HAZARD));
            }
        }
        growth[0] = cp_mass;

        let norm: f64 = growth.iter().sum();
        if norm > 0.0 && norm.is_finite() {
            for p in &mut growth {
                *p /= norm;
            }
        } else {
            growth.fill(0.0);
            growth[0] = 1.0;
        }

        let map_rl = growth
            .iter()
            .enumerate()
            .max_by(|(_, a), (_, b)| a.total_cmp(b))
            .map_or(0, |(idx, _)| idx);
        map_lengths.push(map_rl);
        run_posteriors.push(growth.clone());

        let mut next_params = Vec::with_capacity(growth.len());
        next_params.push(NigParams::PRIOR);
        for p in params.iter().take(BOCPD_MAX_RUN_LEN - 1) {
            next_params.push(p.update(z));
        }
        run_probs = growth;
        params = next_params;
    }

    // Confirm changepoint at index `c` using immediate `r_c = 0` plus 1..=3 step lookahead
    // `P(r_{c+k} = k | x_{1:c+k})` so moderate shifts (+15%) resolve sharply right at `c`.
    let mut points = Vec::with_capacity(series.len());
    let mut changepoints = Vec::new();
    for (c, (rev, val)) in series.iter().enumerate() {
        let mut p_cp = 0.0_f64;
        if c > 0 {
            for k in 0..=3 {
                if let Some(post) = run_posteriors.get(c + k)
                    && let Some(&mass) = post.get(k)
                {
                    p_cp = p_cp.max(mass);
                }
            }
        }
        let p_cp = finite_or(p_cp.clamp(0.0, 1.0), 0.0);
        let alert = c > 0 && p_cp >= BOCPD_ALERT_THRESHOLD;
        if alert {
            changepoints.push(c);
        }
        points.push(BocpdPoint {
            index: c,
            revision_id: rev.clone(),
            value: finite_or(*val, 0.0),
            map_run_length: map_lengths[c],
            p_changepoint: p_cp,
            alert,
        });
    }
    // Suppress adjacent duplicate triggers from the lookahead window by keeping local peaks.
    let mut peaks = Vec::new();
    for &idx in &changepoints {
        let is_peak = !changepoints.iter().any(|&other| {
            other != idx
                && other.abs_diff(idx) <= 2
                && points[other].p_changepoint > points[idx].p_changepoint
        });
        if is_peak {
            peaks.push(idx);
        }
    }
    for point in &mut points {
        point.alert = peaks.contains(&point.index);
    }

    BocpdReport { metric, points, changepoints: peaks }
}

fn baseline_scale(values: &[f64]) -> (f64, f64) {
    let prefix_len = values.len().min(10).max(1);
    let prefix = &values[..prefix_len];
    let mean = prefix.iter().sum::<f64>() / prefix_len as f64;
    let var = if prefix_len > 1 {
        prefix.iter().map(|v| (v - mean) * (v - mean)).sum::<f64>() / (prefix_len - 1) as f64
    } else {
        0.0
    };
    let std = var.sqrt();
    let floor = (mean.abs() * 0.02).max(1e-3);
    (mean, std.max(floor))
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct StratumComparison {
    pub(super) stratum: String,
    pub(super) n_a: usize,
    pub(super) n_b: usize,
    pub(super) mean_a: f64,
    pub(super) mean_b: f64,
    pub(super) diff_b_minus_a: f64,
    pub(super) weight: f64,
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct StratifiedEffect {
    pub(super) rev_a: String,
    pub(super) rev_b: String,
    pub(super) metric: KpiMetric,
    pub(super) raw_diff: f64,
    pub(super) adjusted_diff: f64,
    pub(super) shared_strata: Vec<StratumComparison>,
    pub(super) confounded: bool,
    pub(super) explanation: String,
}

impl StratifiedEffect {
    pub(super) fn snapshot(&self) -> json::Value {
        let strata = self.shared_strata.iter().map(|s| {
            json::object([
                ("stratum", json::text(&s.stratum)),
                ("n_a", json::of(&s.n_a)),
                ("n_b", json::of(&s.n_b)),
                ("mean_a", json::of(&finite_or(s.mean_a, 0.0))),
                ("mean_b", json::of(&finite_or(s.mean_b, 0.0))),
                ("diff", json::of(&finite_or(s.diff_b_minus_a, 0.0))),
                ("weight", json::of(&finite_or(s.weight, 0.0))),
            ])
        });
        json::object([
            ("rev_a", json::text(&self.rev_a)),
            ("rev_b", json::text(&self.rev_b)),
            ("metric", json::text(self.metric.as_str())),
            ("raw_diff", json::of(&finite_or(self.raw_diff, 0.0))),
            ("adjusted_diff", json::of(&finite_or(self.adjusted_diff, 0.0))),
            ("confounded", json::of(&self.confounded)),
            ("explanation", json::text(&self.explanation)),
            ("strata", json::list(strata)),
        ])
    }
}

/// Pearl back-door confounder stratification over `(warm_vs_cold, cores, cpu_load_bucket)`:
/// separates host/CPU-load confounders from true compiler regressions.
pub(super) fn stratify_and_compare(
    samples: &[KpiSample],
    rev_a: &str,
    rev_b: &str,
    metric: KpiMetric,
) -> StratifiedEffect {
    let mut all_a = Vec::new();
    let mut all_b = Vec::new();
    let mut by_stratum: BTreeMap<String, (Vec<f64>, Vec<f64>)> = BTreeMap::new();

    for sample in samples {
        let val = sample.metric_value(metric);
        if !val.is_finite() {
            continue;
        }
        let key = sample.confounders.stratum_key();
        if sample.revision_id == rev_a {
            all_a.push(val);
            by_stratum.entry(key).or_default().0.push(val);
        } else if sample.revision_id == rev_b {
            all_b.push(val);
            by_stratum.entry(key).or_default().1.push(val);
        }
    }

    let raw_mean_a = mean_of(&all_a);
    let raw_mean_b = mean_of(&all_b);
    let raw_diff = raw_mean_b - raw_mean_a;

    let total_shared: usize = by_stratum
        .values()
        .filter(|(a, b)| !a.is_empty() && !b.is_empty())
        .map(|(a, b)| a.len() + b.len())
        .sum();

    let mut shared_strata = Vec::new();
    let mut adjusted_diff = 0.0_f64;
    for (stratum, (a_vals, b_vals)) in by_stratum {
        if a_vals.is_empty() || b_vals.is_empty() {
            continue;
        }
        let mean_a = mean_of(&a_vals);
        let mean_b = mean_of(&b_vals);
        let diff = mean_b - mean_a;
        let weight = (a_vals.len() + b_vals.len()) as f64 / total_shared.max(1) as f64;
        adjusted_diff += weight * diff;
        shared_strata.push(StratumComparison {
            stratum,
            n_a: a_vals.len(),
            n_b: b_vals.len(),
            mean_a,
            mean_b,
            diff_b_minus_a: diff,
            weight,
        });
    }

    let scale = raw_mean_a.abs().max(1.0);
    let confounding_gap = (raw_diff - adjusted_diff).abs();
    let confounded = if shared_strata.is_empty() {
        !all_a.is_empty() && !all_b.is_empty()
    } else {
        confounding_gap > 0.08 * scale
            && (raw_diff.abs() > 2.0 * adjusted_diff.abs() || raw_diff * adjusted_diff < 0.0)
    };

    let explanation = if shared_strata.is_empty() {
        String::from(
            "No overlapping confounder strata between A and B; observational comparison is confounded — run interventional interleaved A/B",
        )
    } else if confounded {
        format!(
            "Confounder bias detected: raw delta {:+.2} collapses to stratified delta {:+.2} after adjusting for (warm_vs_cold, cores, cpu_load_bucket)",
            raw_diff, adjusted_diff
        )
    } else {
        format!(
            "Strata-consistent shift: raw {:+.2}, back-door adjusted {:+.2} across {} shared strata",
            raw_diff,
            adjusted_diff,
            shared_strata.len()
        )
    };

    StratifiedEffect {
        rev_a: rev_a.to_owned(),
        rev_b: rev_b.to_owned(),
        metric,
        raw_diff: finite_or(raw_diff, 0.0),
        adjusted_diff: finite_or(adjusted_diff, 0.0),
        shared_strata,
        confounded,
        explanation,
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum PairOrder {
    AB,
    BA,
}

impl PairOrder {
    pub(super) fn as_str(self) -> &'static str {
        match self {
            Self::AB => "AB",
            Self::BA => "BA",
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub(super) struct IntermediateMetrics {
    pub(super) fsyncs: f64,
    pub(super) inlines: f64,
    pub(super) parallelism: f64,
    pub(super) rss_mb: f64,
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct AbPairSample {
    pub(super) pair_index: usize,
    pub(super) order: PairOrder,
    pub(super) a_wall_ms: f64,
    pub(super) b_wall_ms: f64,
    pub(super) a_metrics: IntermediateMetrics,
    pub(super) b_metrics: IntermediateMetrics,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum CausalVerdict {
    CausalRegression,
    CausalSpeedup,
    Inconclusive,
}

impl CausalVerdict {
    pub(super) fn as_str(self) -> &'static str {
        match self {
            Self::CausalRegression => "CausalRegression",
            Self::CausalSpeedup => "CausalSpeedup",
            Self::Inconclusive => "Inconclusive",
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct MetricAttribution {
    pub(super) metric: &'static str,
    pub(super) mean_delta: f64,
    pub(super) correlation_with_wall: f64,
    pub(super) share_score: f64,
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct AbCausalReport {
    pub(super) rev_a: String,
    pub(super) rev_b: String,
    pub(super) pairs: usize,
    pub(super) schedule: String,
    pub(super) mean_a_ms: f64,
    pub(super) mean_b_ms: f64,
    pub(super) mean_shift_ms: f64,
    pub(super) hodges_lehmann_ms: f64,
    pub(super) ci95_low_ms: f64,
    pub(super) ci95_high_ms: f64,
    pub(super) bayes_factor_10: f64,
    pub(super) verdict: CausalVerdict,
    pub(super) attributions: Vec<MetricAttribution>,
}

impl AbCausalReport {
    pub(super) fn snapshot(&self) -> json::Value {
        let attributions = self.attributions.iter().map(|a| {
            json::object([
                ("metric", json::text(a.metric)),
                ("mean_delta", json::of(&finite_or(a.mean_delta, 0.0))),
                ("correlation", json::of(&finite_or(a.correlation_with_wall, 0.0))),
                ("share_score", json::of(&finite_or(a.share_score, 0.0))),
            ])
        });
        json::object([
            ("rev_a", json::text(&self.rev_a)),
            ("rev_b", json::text(&self.rev_b)),
            ("pairs", json::of(&self.pairs)),
            ("schedule", json::text(&self.schedule)),
            ("mean_a_ms", json::of(&finite_or(self.mean_a_ms, 0.0))),
            ("mean_b_ms", json::of(&finite_or(self.mean_b_ms, 0.0))),
            ("mean_shift_ms", json::of(&finite_or(self.mean_shift_ms, 0.0))),
            ("hodges_lehmann_ms", json::of(&finite_or(self.hodges_lehmann_ms, 0.0))),
            ("ci95_low_ms", json::of(&finite_or(self.ci95_low_ms, 0.0))),
            ("ci95_high_ms", json::of(&finite_or(self.ci95_high_ms, 0.0))),
            ("bayes_factor_10", json::of(&finite_or(self.bayes_factor_10, 1.0))),
            ("verdict", json::text(self.verdict.as_str())),
            ("attributions", json::list(attributions)),
        ])
    }
}

/// Deterministic randomized interleaved schedule (`A, B, B, A, ...`) cancelling host drift.
pub(super) fn interleaved_schedule(pairs: usize, seed: u64) -> Vec<PairOrder> {
    let mut state = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut schedule = Vec::with_capacity(pairs);
    for i in 0..pairs {
        if i % 2 == 0 {
            state = state.wrapping_mul(0xbf58_476d_1ce4_e5b9).wrapping_add(1);
            let first = if (state >> 63) == 0 { PairOrder::AB } else { PairOrder::BA };
            schedule.push(first);
        } else {
            let prev = schedule[i - 1];
            schedule.push(match prev {
                PairOrder::AB => PairOrder::BA,
                PairOrder::BA => PairOrder::AB,
            });
        }
    }
    schedule
}

/// Evaluates interleaved A/B paired samples using exact Normal-Normal unit-information
/// Bayes Factor `BF10`, Hodges-Lehmann median shift, 95% credible interval, and
/// intermediate-metric causal attribution.
pub(super) fn analyze_interleaved_ab(
    rev_a: &str,
    rev_b: &str,
    samples: &[AbPairSample],
) -> AbCausalReport {
    let n = samples.len();
    if n == 0 {
        return AbCausalReport {
            rev_a: rev_a.to_owned(),
            rev_b: rev_b.to_owned(),
            pairs: 0,
            schedule: String::new(),
            mean_a_ms: 0.0,
            mean_b_ms: 0.0,
            mean_shift_ms: 0.0,
            hodges_lehmann_ms: 0.0,
            ci95_low_ms: 0.0,
            ci95_high_ms: 0.0,
            bayes_factor_10: 1.0,
            verdict: CausalVerdict::Inconclusive,
            attributions: Vec::new(),
        };
    }

    let schedule = samples
        .iter()
        .map(|s| format!("{}:{}", s.pair_index, s.order.as_str()))
        .collect::<Vec<_>>()
        .join(",");
    let a_vals: Vec<f64> = samples.iter().map(|s| finite_or(s.a_wall_ms, 0.0)).collect();
    let b_vals: Vec<f64> = samples.iter().map(|s| finite_or(s.b_wall_ms, 0.0)).collect();
    let diffs: Vec<f64> = a_vals.iter().zip(&b_vals).map(|(a, b)| b - a).collect();

    let mean_a_ms = mean_of(&a_vals);
    let mean_b_ms = mean_of(&b_vals);
    let mean_shift_ms = mean_of(&diffs);
    let hodges_lehmann_ms = hodges_lehmann(&diffs);

    let nf = n as f64;
    let variance = if n > 1 {
        diffs.iter().map(|d| (d - mean_shift_ms) * (d - mean_shift_ms)).sum::<f64>() / (nf - 1.0)
    } else {
        0.0
    };
    let sd = variance.max(0.0).sqrt();

    // Unit-information Normal-Normal Bayes Factor (g = n -> tau = sd):
    // When sd == 0 and mean_shift == 0, BF10 = 1 / sqrt(1 + n) < 1 (supports H0).
    // When sd == 0 and mean_shift != 0, floor sd to small measurement resolution (0.5 ms).
    let (bayes_factor_10, ci95_low_ms, ci95_high_ms) = if sd <= 1e-9 && mean_shift_ms.abs() <= 1e-9 {
        let bf10 = 1.0 / (1.0 + nf).sqrt();
        (bf10, 0.0, 0.0)
    } else {
        let eff_sd = sd.max(0.5);
        let se = eff_sd / nf.sqrt();
        let se2 = se * se;
        let tau2 = eff_sd * eff_sd;
        let weight = tau2 / (se2 + tau2);
        let t2 = (mean_shift_ms / se) * (mean_shift_ms / se);
        let log_bf10 = 0.5 * (se2 / (se2 + tau2)).ln() + 0.5 * t2 * weight;
        let bf10 = log_bf10.clamp(-40.0, 40.0).exp();
        let post_mean = weight * mean_shift_ms;
        let post_sd = weight.sqrt() * se;
        (bf10, post_mean - 1.96 * post_sd, post_mean + 1.96 * post_sd)
    };

    let verdict = if bayes_factor_10 >= 10.0 && hodges_lehmann_ms > 0.0 {
        CausalVerdict::CausalRegression
    } else if bayes_factor_10 >= 10.0 && hodges_lehmann_ms < 0.0 {
        CausalVerdict::CausalSpeedup
    } else {
        CausalVerdict::Inconclusive
    };

    let attributions = attribute_metrics(samples, &diffs);

    AbCausalReport {
        rev_a: rev_a.to_owned(),
        rev_b: rev_b.to_owned(),
        pairs: n,
        schedule,
        mean_a_ms,
        mean_b_ms,
        mean_shift_ms,
        hodges_lehmann_ms,
        ci95_low_ms,
        ci95_high_ms,
        bayes_factor_10,
        verdict,
        attributions,
    }
}

fn attribute_metrics(samples: &[AbPairSample], wall_diffs: &[f64]) -> Vec<MetricAttribution> {
    let extractors: [(&'static str, fn(&IntermediateMetrics) -> f64); 4] = [
        ("fsyncs", |m| m.fsyncs),
        ("inlines", |m| m.inlines),
        ("parallelism", |m| m.parallelism),
        ("rss_mb", |m| m.rss_mb),
    ];
    let mut raw_scores = Vec::with_capacity(extractors.len());
    for (name, get) in extractors {
        let deltas: Vec<f64> =
            samples.iter().map(|s| get(&s.b_metrics) - get(&s.a_metrics)).collect();
        let bases: Vec<f64> = samples.iter().map(|s| get(&s.a_metrics).abs().max(1.0)).collect();
        let mean_delta = mean_of(&deltas);
        let rel_shift = mean_delta.abs() / mean_of(&bases).max(1.0);
        let corr = pearson_corr(&deltas, wall_diffs);
        let score = if corr.abs() > 1e-6 {
            (corr.abs() * (1.0 + rel_shift)).max(rel_shift)
        } else {
            rel_shift
        };
        raw_scores.push((name, mean_delta, corr, score));
    }
    let total: f64 = raw_scores.iter().map(|(_, _, _, s)| *s).sum();
    let mut out: Vec<MetricAttribution> = raw_scores
        .into_iter()
        .map(|(metric, mean_delta, correlation_with_wall, score)| MetricAttribution {
            metric,
            mean_delta: finite_or(mean_delta, 0.0),
            correlation_with_wall: finite_or(correlation_with_wall, 0.0),
            share_score: if total > 1e-9 { finite_or(score / total, 0.0) } else { 0.0 },
        })
        .collect();
    out.sort_by(|a, b| b.share_score.total_cmp(&a.share_score));
    out
}

/// Hodges-Lehmann non-parametric median of all pairwise Walsh averages `(d_i + d_j) / 2` (`i <= j`).
pub(super) fn hodges_lehmann(diffs: &[f64]) -> f64 {
    if diffs.is_empty() {
        return 0.0;
    }
    let mut walsh = Vec::with_capacity(diffs.len() * (diffs.len() + 1) / 2);
    for (i, &di) in diffs.iter().enumerate() {
        for &dj in &diffs[i..] {
            walsh.push(0.5 * (di + dj));
        }
    }
    walsh.sort_by(f64::total_cmp);
    let mid = walsh.len() / 2;
    if walsh.len() % 2 == 1 {
        walsh[mid]
    } else {
        0.5 * (walsh[mid - 1] + walsh[mid])
    }
}

fn pearson_corr(xs: &[f64], ys: &[f64]) -> f64 {
    if xs.len() < 2 || xs.len() != ys.len() {
        return 0.0;
    }
    let mx = mean_of(xs);
    let my = mean_of(ys);
    let mut num = 0.0;
    let mut dx2 = 0.0;
    let mut dy2 = 0.0;
    for (&x, &y) in xs.iter().zip(ys) {
        let dx = x - mx;
        let dy = y - my;
        num += dx * dy;
        dx2 += dx * dx;
        dy2 += dy * dy;
    }
    let den = (dx2 * dy2).sqrt();
    if den > 1e-12 { (num / den).clamp(-1.0, 1.0) } else { 0.0 }
}

fn mean_of(values: &[f64]) -> f64 {
    if values.is_empty() { 0.0 } else { values.iter().sum::<f64>() / values.len() as f64 }
}

/// Lanczos approximation for `ln(Gamma(z))` (`z > 0`), precision ~1e-14, 0 `unsafe`.
fn ln_gamma(z: f64) -> f64 {
    const COEFFS: [f64; 9] = [
        0.999_999_999_999_809_9,
        676.520_368_121_885_1,
        -1_259.139_216_722_402_8,
        771.323_428_777_653_1,
        -176.615_029_162_140_6,
        12.507_343_278_686_905,
        -0.138_571_095_265_720_12,
        9.984_369_578_019_572e-6,
        1.505_632_735_149_311_6e-7,
    ];
    let z = z.max(1e-9);
    let zm1 = z - 1.0;
    let mut x = COEFFS[0];
    for (i, &c) in COEFFS.iter().enumerate().skip(1) {
        x += c / (zm1 + i as f64);
    }
    let t = zm1 + 7.5;
    0.5 * (2.0 * core::f64::consts::PI).ln() + (zm1 + 0.5) * t.ln() - t + x.ln()
}

fn student_t_log_pdf(x: f64, nu: f64, mu: f64, scale: f64) -> f64 {
    let z = (x - mu) / scale;
    ln_gamma(0.5 * (nu + 1.0))
        - ln_gamma(0.5 * nu)
        - 0.5 * (nu * core::f64::consts::PI).ln()
        - scale.ln()
        - 0.5 * (nu + 1.0) * (1.0 + (z * z) / nu).ln()
}
