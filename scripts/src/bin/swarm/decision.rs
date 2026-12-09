//! Pure deterministic Bayesian survival, Wald SPRT, empirical calibration, relative-EV,
//! and DAG critical-path slack (CPM) engine for `.orc` orchestration plans.
#![blaze::sans_io]

use std::collections::BTreeMap;

use blaze_script::json;

pub(super) const DEFAULT_SPRT_ALPHA: f64 = 0.05;
pub(super) const DEFAULT_SPRT_BETA: f64 = 0.05;
pub(super) const DEFAULT_BELLMAN_GAMMA: f64 = 0.9;
pub(super) const GUESS_SIGMA_FLOOR: f64 = 0.55;
pub(super) const GUESS_SIGMA_MULTIPLIER: f64 = 1.4;
pub(super) const MIN_SIGMA: f64 = 0.15;
pub(super) const MAX_SIGMA: f64 = 2.0;
pub(super) const DEFAULT_GUESS_SIGMA: f64 = 0.45;
pub(super) const DEFAULT_HISTORY_EXPECTED_S: f64 = 300.0;
pub(super) const DEFAULT_HISTORY_SIGMA: f64 = 0.35;
pub(super) const DEFAULT_HISTORY_P_HANG: f64 = 0.12;
pub(super) const DEFAULT_AMDAHL_P_PAR: f64 = 0.50;
pub(super) const SPEEDUP_ALERT_RATIO: f64 = 1.5;

/// Per-probe zero-delta rate under the hang/stall hypothesis H1 vs healthy progress H0.
const Q_ZERO_HANG: f64 = 0.95;
const Q_ZERO_OK: f64 = 0.10;
/// Small Markov hazard per probe that a healthy run enters a hang state mid-run.
const MID_RUN_HANG_HAZARD: f64 = 0.005;
/// Consecutive zero-success failure threshold for automatic `forbid(tool, mode)` refusal.
const AUTO_FORBID_FAILURES: u64 = 2;

/// Typed provenance required on every empirical prior, duration estimate, and probability.
/// Bare ungrounded magic numbers are refused at `.orc` parse time.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum Provenance<T> {
    FromHistory { key: String },
    Guess { value: T, because: String },
}

impl Provenance<u64> {
    pub(super) fn label(&self) -> String {
        match self {
            Self::FromHistory { key } => format!("from_history({key:?})"),
            Self::Guess { value, because } => {
                format!("guess({}s, because: {because:?})", *value as f64 / 1000.0)
            }
        }
    }
}

impl Provenance<f64> {
    pub(super) fn label(&self) -> String {
        match self {
            Self::FromHistory { key } => format!("from_history({key:?})"),
            Self::Guess { value, because } => format!("guess({value:.3}, because: {because:?})"),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct PriorSpec {
    pub(super) expected: Provenance<u64>,
    pub(super) sigma: Option<Provenance<f64>>,
    pub(super) p_hang: Provenance<f64>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum ProbeSource {
    StdoutDelta,
    BlazeStart,
    BlazeProfile,
    File(String),
    Cmd(String),
}

impl ProbeSource {
    pub(super) fn label(&self) -> String {
        match self {
            Self::StdoutDelta => String::from("stdout_delta"),
            Self::BlazeStart => String::from("blaze_start"),
            Self::BlazeProfile => String::from("blaze_profile"),
            Self::File(path) => format!("file:{path}"),
            Self::Cmd(cmd) => format!("cmd:{cmd}"),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct ProbeSpec {
    pub(super) every_ms: u64,
    pub(super) source: ProbeSource,
    pub(super) stall_after: usize,
    pub(super) alpha: f64,
    pub(super) beta: f64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum StopAction {
    AbortAndProbe,
    Abort,
    Escalate,
    SampleProfile,
}

impl StopAction {
    pub(super) fn as_str(self) -> &'static str {
        match self {
            Self::AbortAndProbe => "abort_and_probe",
            Self::Abort => "abort",
            Self::Escalate => "escalate",
            Self::SampleProfile => "sample_profile",
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct StopRuleSpec {
    pub(super) p_hang_threshold: Option<f64>,
    pub(super) alt_cost: Option<Provenance<u64>>,
    pub(super) sprt_stall: bool,
    pub(super) action: StopAction,
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct ParallelEvSpec {
    pub(super) p_catch: Provenance<f64>,
    pub(super) t_saved: Provenance<u64>,
    pub(super) c_contention: Provenance<u64>,
    pub(super) cores: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum FixOptionKind {
    Patch,
    StructuralDry,
    TypeInvariant,
    Lint,
    PlPrimitive,
}

impl FixOptionKind {
    pub(super) fn as_str(self) -> &'static str {
        match self {
            Self::Patch => "Patch",
            Self::StructuralDry => "StructuralDry",
            Self::TypeInvariant => "TypeInvariant",
            Self::Lint => "Lint",
            Self::PlPrimitive => "PlPrimitive",
        }
    }

    pub(super) fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "patch" => Ok(Self::Patch),
            "structuraldry" | "structural_dry" | "structural" => Ok(Self::StructuralDry),
            "typeinvariant" | "type_invariant" => Ok(Self::TypeInvariant),
            "lint" => Ok(Self::Lint),
            "plprimitive" | "pl_primitive" => Ok(Self::PlPrimitive),
            other => Err(format!(
                "unknown fix option kind {other:?}; expected Patch, StructuralDry, TypeInvariant, Lint, or PlPrimitive"
            )),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct SiblingProvenance {
    pub(super) count: usize,
    pub(super) from: String,
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct FixOptionSpec {
    pub(super) name: String,
    pub(super) kind: FixOptionKind,
    pub(super) t_now: Provenance<u64>,
    pub(super) eliminates_class: bool,
    pub(super) remaining_siblings_override: Option<usize>,
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct FixSpec {
    pub(super) name: String,
    pub(super) symptom: String,
    pub(super) five_whys: Vec<String>,
    pub(super) sibling_sites: SiblingProvenance,
    pub(super) t_recur: Provenance<u64>,
    pub(super) gamma: f64,
    pub(super) options: Vec<FixOptionSpec>,
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct FixOptionEval {
    pub(super) name: String,
    pub(super) kind: FixOptionKind,
    pub(super) t_now_s: f64,
    pub(super) remaining_siblings: usize,
    pub(super) amortized_j_s: f64,
    pub(super) eliminates_class: bool,
}

impl FixOptionEval {
    pub(super) fn snapshot(&self) -> json::Value {
        json::object([
            ("name", json::text(&self.name)),
            ("kind", json::text(self.kind.as_str())),
            ("t_now_s", json::of(&finite_or(self.t_now_s, 0.0))),
            ("remaining_siblings", json::of(&self.remaining_siblings)),
            ("amortized_j_s", json::of(&finite_or(self.amortized_j_s, 0.0))),
            ("eliminates_class", json::of(&self.eliminates_class)),
        ])
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct FixDecision {
    pub(super) name: String,
    pub(super) symptom: String,
    pub(super) five_whys: Vec<String>,
    pub(super) sibling_sites: usize,
    pub(super) sibling_source: String,
    pub(super) gamma: f64,
    pub(super) t_recur_s: f64,
    pub(super) selected_option: String,
    pub(super) selected_kind: FixOptionKind,
    pub(super) selected_j_s: f64,
    pub(super) runner_up_option: Option<String>,
    pub(super) runner_up_j_s: Option<f64>,
    pub(super) options: Vec<FixOptionEval>,
    pub(super) counterfactual: CounterfactualDecision,
}

impl FixDecision {
    pub(super) fn snapshot(&self) -> json::Value {
        json::object([
            ("name", json::text(&self.name)),
            ("symptom", json::text(&self.symptom)),
            ("five_whys", json::of(&self.five_whys)),
            ("sibling_sites", json::of(&self.sibling_sites)),
            ("sibling_source", json::text(&self.sibling_source)),
            ("gamma", json::of(&finite_or(self.gamma, DEFAULT_BELLMAN_GAMMA))),
            ("t_recur_s", json::of(&finite_or(self.t_recur_s, 0.0))),
            ("selected_option", json::text(&self.selected_option)),
            ("selected_kind", json::text(self.selected_kind.as_str())),
            ("selected_j_s", json::of(&finite_or(self.selected_j_s, 0.0))),
            ("runner_up_option", json::of(&self.runner_up_option)),
            ("runner_up_j_s", json::of(&self.runner_up_j_s.map(|v| finite_or(v, 0.0)))),
            ("options", json::list(self.options.iter().map(FixOptionEval::snapshot))),
            ("counterfactual", self.counterfactual.snapshot()),
        ])
    }
}

/// Evaluates candidate fix options under infinite-horizon Bellman amortization:
/// `J(opt) = E[T_now | opt] + gamma * remaining_siblings(opt) * E[T_recur]`.
/// Automatically rejects myopic band-aid patches in favor of structural/type/lint/PL fixes.
pub(super) fn evaluate_fix(spec: &FixSpec, history: &HistoryStore, ts_ms: u64) -> FixDecision {
    let t_recur_s = history.resolve_duration_s(&spec.t_recur);
    let gamma = spec.gamma.clamp(0.0, 1.0);
    let mut evals: Vec<FixOptionEval> = spec
        .options
        .iter()
        .map(|opt| {
            let t_now_s = history.resolve_duration_s(&opt.t_now);
            let remaining_siblings = if let Some(ov) = opt.remaining_siblings_override {
                ov
            } else if opt.eliminates_class {
                0
            } else {
                spec.sibling_sites.count
            };
            let amortized_j_s =
                finite_or(t_now_s + gamma * (remaining_siblings as f64) * t_recur_s, t_now_s);
            FixOptionEval {
                name: opt.name.clone(),
                kind: opt.kind,
                t_now_s,
                remaining_siblings,
                amortized_j_s,
                eliminates_class: opt.eliminates_class,
            }
        })
        .collect();

    evals.sort_by(|a, b| {
        a.amortized_j_s
            .total_cmp(&b.amortized_j_s)
            .then_with(|| b.eliminates_class.cmp(&a.eliminates_class))
    });

    let best = &evals[0];
    let runner_up = evals.get(1);
    let alt_j = runner_up.map_or(best.amortized_j_s, |r| r.amortized_j_s);
    let alt_name = runner_up.map(|r| r.name.as_str()).unwrap_or("none");
    let counterfactual = decide_counterfactual(
        ts_ms,
        &spec.name,
        &format!("fix:{}({})", best.name, best.kind.as_str()),
        best.amortized_j_s,
        alt_j,
        format!(
            "J({})={:.1}s vs J({})={:.1}s (gamma={:.2}, siblings={}, T_recur={:.1}s)",
            best.name,
            best.amortized_j_s,
            alt_name,
            alt_j,
            gamma,
            spec.sibling_sites.count,
            t_recur_s
        ),
    );

    FixDecision {
        name: spec.name.clone(),
        symptom: spec.symptom.clone(),
        five_whys: spec.five_whys.clone(),
        sibling_sites: spec.sibling_sites.count,
        sibling_source: spec.sibling_sites.from.clone(),
        gamma,
        t_recur_s,
        selected_option: best.name.clone(),
        selected_kind: best.kind,
        selected_j_s: best.amortized_j_s,
        runner_up_option: runner_up.map(|r| r.name.clone()),
        runner_up_j_s: runner_up.map(|r| r.amortized_j_s),
        options: evals,
        counterfactual,
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct MixturePrior {
    pub(super) expected_s: f64,
    pub(super) sigma: f64,
    pub(super) p_hang: f64,
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct ResolvedPrior {
    pub(super) mixture: MixturePrior,
    pub(super) p_par: f64,
    pub(super) from_guess: bool,
    pub(super) unmeasured_fallback: bool,
    pub(super) bias_factor: f64,
    pub(super) brier_score: f64,
    pub(super) expected_provenance: String,
    pub(super) p_hang_provenance: String,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct ProgressSample {
    pub(super) elapsed_s: f64,
    pub(super) delta: f64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum SprtState {
    Continue,
    AcceptHealthy,
    AcceptStall,
}

impl SprtState {
    pub(super) fn as_str(self) -> &'static str {
        match self {
            Self::Continue => "continue",
            Self::AcceptHealthy => "healthy",
            Self::AcceptStall => "stall",
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct DecisionSnapshot {
    pub(super) p_hang_post: f64,
    pub(super) e_rem_s: f64,
    pub(super) progress_slope: f64,
    pub(super) sprt_llr: f64,
    pub(super) sprt_state: SprtState,
    pub(super) consecutive_zeros: usize,
    pub(super) should_stop: bool,
    pub(super) stop_reason: Option<String>,
}

impl DecisionSnapshot {
    pub(super) fn initial(prior: MixturePrior, wall_budget_s: f64) -> Self {
        let p_hang_post = clamp_prob(prior.p_hang);
        let e_rem_ok = prior.expected_s * (0.5 * prior.sigma * prior.sigma).exp();
        let stall_horizon = wall_budget_s.max(prior.expected_s * 3.0);
        let e_rem_s = (1.0 - p_hang_post) * e_rem_ok + p_hang_post * stall_horizon;
        Self {
            p_hang_post,
            e_rem_s: finite_or(e_rem_s, prior.expected_s),
            progress_slope: 0.0,
            sprt_llr: 0.0,
            sprt_state: SprtState::Continue,
            consecutive_zeros: 0,
            should_stop: false,
            stop_reason: None,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum CounterfactualWinner {
    Do,
    Skip,
}

impl CounterfactualWinner {
    pub(super) fn as_str(self) -> &'static str {
        match self {
            Self::Do => "do",
            Self::Skip => "skip",
        }
    }
}

/// Symmetric counterfactual decision record comparing `E[T_done | do]` vs `E[T_done | skip]`
/// for every `run`, `parallel(cores)`, `probe`, `falsify`, `abort`, or `skip` action.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct CounterfactualDecision {
    pub(super) ts_ms: u64,
    pub(super) job: String,
    pub(super) action: String,
    pub(super) e_done_do_s: f64,
    pub(super) e_done_skip_s: f64,
    pub(super) delta_s: f64,
    pub(super) winner: CounterfactualWinner,
    pub(super) rationale: String,
}

impl CounterfactualDecision {
    pub(super) fn snapshot(&self) -> json::Value {
        json::object([
            ("ts_ms", json::of(&self.ts_ms)),
            ("job", json::text(&self.job)),
            ("action", json::text(&self.action)),
            ("e_done_do_s", json::of(&finite_or(self.e_done_do_s, 0.0))),
            ("e_done_skip_s", json::of(&finite_or(self.e_done_skip_s, 0.0))),
            ("delta_s", json::of(&finite_or(self.delta_s, 0.0))),
            ("winner", json::text(self.winner.as_str())),
            ("rationale", json::text(&self.rationale)),
        ])
    }
}

/// Evaluates `E[T_done | do_action] < E[T_done | skip_action]` symmetrically.
pub(super) fn decide_counterfactual(
    ts_ms: u64,
    job: &str,
    action: &str,
    e_done_do_s: f64,
    e_done_skip_s: f64,
    rationale: impl Into<String>,
) -> CounterfactualDecision {
    let do_s = finite_or(e_done_do_s, 0.0);
    let skip_s = finite_or(e_done_skip_s, 0.0);
    let delta_s = finite_or(do_s - skip_s, 0.0);
    let winner = if do_s < skip_s { CounterfactualWinner::Do } else { CounterfactualWinner::Skip };
    CounterfactualDecision {
        ts_ms,
        job: job.to_owned(),
        action: action.to_owned(),
        e_done_do_s: do_s,
        e_done_skip_s: skip_s,
        delta_s,
        winner,
        rationale: rationale.into(),
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct RelativeEvDecision {
    pub(super) p_catch: f64,
    pub(super) t_saved_s: f64,
    pub(super) c_contention_s: f64,
    pub(super) delta_e_done_s: f64,
    pub(super) run: bool,
    pub(super) cores: usize,
}

impl RelativeEvDecision {
    pub(super) fn snapshot(&self) -> json::Value {
        json::object([
            ("p_catch", json::of(&finite_or(self.p_catch, 0.0))),
            ("t_saved_s", json::of(&finite_or(self.t_saved_s, 0.0))),
            ("c_contention_s", json::of(&finite_or(self.c_contention_s, 0.0))),
            ("delta_e_done_s", json::of(&finite_or(self.delta_e_done_s, 0.0))),
            ("run", json::of(&self.run)),
            ("cores", json::of(&self.cores)),
        ])
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct BaselinePrior {
    pub(super) job_key: String,
    pub(super) expected_s: f64,
    pub(super) sigma: f64,
    pub(super) p_hang: f64,
    pub(super) p_par: f64,
    pub(super) samples: u64,
    pub(super) pass_rate: f64,
    pub(super) note: String,
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct HistoryRecord {
    pub(super) job_key: String,
    pub(super) tool: String,
    pub(super) mode: String,
    pub(super) predicted_s: f64,
    pub(super) actual_s: f64,
    pub(super) predicted_p_pass: f64,
    pub(super) passed: bool,
    pub(super) stalled: bool,
    pub(super) ts_epoch_s: u64,
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct BanditArmStats {
    pub(super) tool: String,
    pub(super) mode: String,
    pub(super) successes: u64,
    pub(super) failures: u64,
    pub(super) mean_s: f64,
    pub(super) auto_forbidden: bool,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct CalibrationSummary {
    pub(super) samples: usize,
    pub(super) brier_score: f64,
    pub(super) bias_factor: f64,
    pub(super) overconfident: bool,
}

impl CalibrationSummary {
    pub(super) fn snapshot(&self) -> json::Value {
        json::object([
            ("samples", json::of(&self.samples)),
            ("brier_score", json::of(&finite_or(self.brier_score, 0.0))),
            ("bias_factor", json::of(&finite_or(self.bias_factor, 1.0))),
            ("overconfident", json::of(&self.overconfident)),
        ])
    }
}

#[derive(Clone, Debug, Default)]
pub(super) struct HistoryStore {
    pub(super) baselines: BTreeMap<String, BaselinePrior>,
    pub(super) records: Vec<HistoryRecord>,
    pub(super) explicit_forbids: Vec<(String, String, String)>,
}

impl HistoryStore {
    pub(super) fn new() -> Self {
        Self::default()
    }

    pub(super) fn add_baseline(&mut self, prior: BaselinePrior) {
        self.baselines.insert(prior.job_key.clone(), prior);
    }

    pub(super) fn record(&mut self, record: HistoryRecord) {
        self.records.push(record);
    }

    pub(super) fn record_amdahl_sample(&mut self, job_key: &str, cores: usize, wall_s: f64, cpu_s: f64) {
        if cores <= 1 {
            return;
        }
        let fitted = fit_amdahl_p_par(cores, wall_s, cpu_s);
        if let Some(base) = self.baselines.get_mut(job_key) {
            base.p_par = (0.7 * base.p_par + 0.3 * fitted).clamp(0.0, 1.0);
        }
    }

    pub(super) fn add_forbid(&mut self, tool: String, mode: String, reason: String) {
        self.explicit_forbids.push((tool, mode, reason));
    }

    /// Rolling Brier score `(p_pred - outcome)^2` and empirical median-ratio bias factor
    /// `median(actual_s / predicted_s)` clamped to `[0.5, 4.0]`.
    pub(super) fn calibration(&self) -> CalibrationSummary {
        if self.records.is_empty() {
            return CalibrationSummary {
                samples: 0,
                brier_score: 0.0,
                bias_factor: 1.0,
                overconfident: false,
            };
        }
        let mut brier_sum = 0.0;
        let mut ratios = Vec::with_capacity(self.records.len());
        for record in &self.records {
            let p_pred = clamp_prob(record.predicted_p_pass);
            let outcome = if record.passed { 1.0 } else { 0.0 };
            let diff = p_pred - outcome;
            brier_sum += diff * diff;
            if record.predicted_s.is_finite()
                && record.predicted_s > 0.0
                && record.actual_s.is_finite()
                && record.actual_s > 0.0
            {
                ratios.push(record.actual_s / record.predicted_s);
            }
        }
        let brier_score = finite_or(brier_sum / self.records.len() as f64, 0.0);
        let bias_factor =
            if ratios.is_empty() { 1.0 } else { median(&mut ratios).clamp(0.5, 4.0) };
        let overconfident = bias_factor > 1.15 || brier_score > 0.20;
        CalibrationSummary { samples: self.records.len(), brier_score, bias_factor, overconfident }
    }

    pub(super) fn fit_key(&self, key: &str) -> Option<(f64, f64, f64)> {
        let local: Vec<&HistoryRecord> = self
            .records
            .iter()
            .filter(|rec| rec.job_key == key && rec.actual_s.is_finite() && rec.actual_s > 0.0)
            .collect();
        let baseline = self.baselines.get(key);
        if local.is_empty() {
            return baseline.map(|base| {
                (
                    base.expected_s.max(0.01),
                    base.sigma.clamp(MIN_SIGMA, MAX_SIGMA),
                    clamp_prob(base.p_hang),
                )
            });
        }
        let mut durations: Vec<f64> = local.iter().map(|rec| rec.actual_s).collect();
        let local_median = median(&mut durations).max(0.01);
        let expected_s = if let Some(base) = baseline
            && local.len() < 3
        {
            let w_local = local.len() as f64;
            let w_base = (base.samples.min(3)).max(1) as f64;
            ((local_median * w_local) + (base.expected_s.max(0.01) * w_base)) / (w_local + w_base)
        } else {
            local_median
        };
        let sigma = if durations.len() >= 2 {
            let log_mean = durations.iter().map(|d| d.ln()).sum::<f64>() / durations.len() as f64;
            let variance = durations
                .iter()
                .map(|d| {
                    let delta = d.ln() - log_mean;
                    delta * delta
                })
                .sum::<f64>()
                / (durations.len() - 1) as f64;
            variance.sqrt().clamp(MIN_SIGMA, MAX_SIGMA)
        } else if let Some(base) = baseline {
            base.sigma.clamp(MIN_SIGMA, MAX_SIGMA)
        } else {
            DEFAULT_HISTORY_SIGMA
        };
        let local_stalls = local.iter().filter(|rec| rec.stalled).count() as f64;
        let (base_stalls, base_n) = baseline.map_or((0.0, 0.0), |base| {
            let w = (base.samples.min(5)).max(1) as f64;
            (clamp_prob(base.p_hang) * w, w)
        });
        let p_hang = ((local_stalls + base_stalls + 0.5) / (local.len() as f64 + base_n + 2.0))
            .clamp(0.01, 0.95);
        Some((expected_s, sigma, p_hang))
    }

    pub(super) fn resolve_prior(&self, spec: &PriorSpec) -> ResolvedPrior {
        let cal = self.calibration();
        let mut from_guess = false;
        let mut unmeasured_fallback = false;

        let (base_expected_s, hist_sigma_opt, hist_phang_opt) = match &spec.expected {
            Provenance::FromHistory { key } => {
                if let Some((exp, sig, ph)) = self.fit_key(key) {
                    (exp, Some(sig), Some(ph))
                } else {
                    unmeasured_fallback = true;
                    (
                        DEFAULT_HISTORY_EXPECTED_S,
                        Some((GUESS_SIGMA_FLOOR * GUESS_SIGMA_MULTIPLIER).clamp(MIN_SIGMA, MAX_SIGMA)),
                        Some(DEFAULT_HISTORY_P_HANG),
                    )
                }
            }
            Provenance::Guess { value, .. } => {
                from_guess = true;
                let raw_s = (*value as f64 / 1000.0).max(0.01);
                let adjusted_s = raw_s * cal.bias_factor.max(1.0);
                (adjusted_s, None, None)
            }
        };

        let raw_sigma = match &spec.sigma {
            Some(Provenance::FromHistory { key }) => {
                if let Some((_, sig, _)) = self.fit_key(key) {
                    sig
                } else {
                    unmeasured_fallback = true;
                    GUESS_SIGMA_FLOOR
                }
            }
            Some(Provenance::Guess { value, .. }) => {
                from_guess = true;
                *value
            }
            None => hist_sigma_opt.unwrap_or(DEFAULT_GUESS_SIGMA),
        };

        let sigma = if from_guess {
            (raw_sigma * GUESS_SIGMA_MULTIPLIER).max(GUESS_SIGMA_FLOOR).clamp(MIN_SIGMA, MAX_SIGMA)
        } else {
            raw_sigma.clamp(MIN_SIGMA, MAX_SIGMA)
        };

        let p_hang = match &spec.p_hang {
            Provenance::FromHistory { key } => {
                if let Some((_, _, ph)) = self.fit_key(key) {
                    ph
                } else {
                    unmeasured_fallback = true;
                    hist_phang_opt.unwrap_or(DEFAULT_HISTORY_P_HANG)
                }
            }
            Provenance::Guess { value, .. } => {
                from_guess = true;
                let base = clamp_prob(*value);
                let overconf_lift = if cal.samples > 0 {
                    let brier_term = if cal.brier_score > 0.15 { 0.5 * cal.brier_score } else { 0.0 };
                    let bias_term = if cal.bias_factor > 1.15 {
                        ((cal.bias_factor - 1.0) * 0.12).min(0.35)
                    } else {
                        0.0
                    };
                    brier_term.max(bias_term)
                } else {
                    0.0
                };
                if overconf_lift > 0.0 {
                    (base + overconf_lift * (1.0 - base)).clamp(0.01, 0.95)
                } else {
                    base
                }
            }
        };

        let p_par = match &spec.expected {
            Provenance::FromHistory { key } => self
                .baselines
                .get(key)
                .map_or(DEFAULT_AMDAHL_P_PAR, |b| b.p_par.clamp(0.0, 1.0)),
            Provenance::Guess { .. } => DEFAULT_AMDAHL_P_PAR,
        };

        ResolvedPrior {
            mixture: MixturePrior {
                expected_s: finite_or(base_expected_s.max(0.01), DEFAULT_HISTORY_EXPECTED_S),
                sigma: finite_or(sigma, GUESS_SIGMA_FLOOR),
                p_hang: clamp_prob(p_hang),
            },
            p_par,
            from_guess,
            unmeasured_fallback,
            bias_factor: cal.bias_factor,
            brier_score: cal.brier_score,
            expected_provenance: spec.expected.label(),
            p_hang_provenance: spec.p_hang.label(),
        }
    }

    pub(super) fn resolve_duration_s(&self, prov: &Provenance<u64>) -> f64 {
        let cal = self.calibration();
        match prov {
            Provenance::FromHistory { key } => {
                self.fit_key(key).map_or(DEFAULT_HISTORY_EXPECTED_S, |(exp, _, _)| exp)
            }
            Provenance::Guess { value, .. } => {
                ((*value as f64) / 1000.0).max(0.01) * cal.bias_factor.max(1.0)
            }
        }
    }

    pub(super) fn resolve_prob(&self, prov: &Provenance<f64>) -> f64 {
        match prov {
            Provenance::FromHistory { key } => self
                .baselines
                .get(key)
                .map(|b| clamp_prob(b.pass_rate))
                .or_else(|| {
                    let matching: Vec<&HistoryRecord> =
                        self.records.iter().filter(|r| r.job_key == *key).collect();
                    if matching.is_empty() {
                        None
                    } else {
                        let passed = matching.iter().filter(|r| r.passed).count() as f64;
                        Some(clamp_prob((passed + 0.5) / (matching.len() as f64 + 1.0)))
                    }
                })
                .unwrap_or(0.25),
            Provenance::Guess { value, .. } => clamp_prob(*value),
        }
    }

    pub(super) fn bandit_arms(&self) -> Vec<BanditArmStats> {
        let mut grouped: BTreeMap<(String, String), (u64, u64, f64, u64)> = BTreeMap::new();
        for rec in &self.records {
            if rec.tool.is_empty() {
                continue;
            }
            let entry = grouped
                .entry((rec.tool.clone(), rec.mode.clone()))
                .or_insert((0, 0, 0.0, 0));
            if rec.passed {
                entry.0 += 1;
            } else {
                entry.1 += 1;
            }
            if rec.actual_s.is_finite() && rec.actual_s >= 0.0 {
                entry.2 += rec.actual_s;
                entry.3 += 1;
            }
        }
        grouped
            .into_iter()
            .map(|((tool, mode), (successes, failures, sum_s, count))| {
                let explicit = self
                    .explicit_forbids
                    .iter()
                    .any(|(t, m, _)| t.eq_ignore_ascii_case(&tool) && m.eq_ignore_ascii_case(&mode));
                let auto_forbidden =
                    explicit || (failures >= AUTO_FORBID_FAILURES && successes == 0);
                let mean_s = if count > 0 { sum_s / count as f64 } else { 0.0 };
                BanditArmStats { tool, mode, successes, failures, mean_s, auto_forbidden }
            })
            .collect()
    }

    pub(super) fn forbidden_arms(&self) -> Vec<(String, String, String)> {
        let mut out = self.explicit_forbids.clone();
        for arm in self.bandit_arms() {
            if arm.auto_forbidden
                && !out.iter().any(|(t, m, _)| {
                    t.eq_ignore_ascii_case(&arm.tool) && m.eq_ignore_ascii_case(&arm.mode)
                })
            {
                out.push((
                    arm.tool,
                    arm.mode,
                    format!(
                        "Empirical bandit memory: 0/{} successes (mean {:.1}s); P=0 dead end",
                        arm.failures, arm.mean_s
                    ),
                ));
            }
        }
        out
    }

    pub(super) fn calibrated_baselines(&self) -> Vec<BaselinePrior> {
        let mut keys: Vec<String> = self.baselines.keys().cloned().collect();
        for rec in &self.records {
            if !keys.contains(&rec.job_key) {
                keys.push(rec.job_key.clone());
            }
        }
        keys.sort();
        let mut out = Vec::with_capacity(keys.len());
        for key in keys {
            let local: Vec<&HistoryRecord> =
                self.records.iter().filter(|rec| rec.job_key == key).collect();
            let base = self.baselines.get(&key);
            if local.is_empty()
                && let Some(base) = base
            {
                out.push(base.clone());
                continue;
            }
            let (expected_s, sigma, p_hang) =
                self.fit_key(&key).unwrap_or((DEFAULT_HISTORY_EXPECTED_S, DEFAULT_HISTORY_SIGMA, DEFAULT_HISTORY_P_HANG));
            let base_samples = base.map_or(0, |b| b.samples);
            let total_samples = base_samples + local.len() as u64;
            let local_passed = local.iter().filter(|rec| rec.passed).count() as f64;
            let base_passed = base.map_or(0.0, |b| b.pass_rate * b.samples as f64);
            let pass_rate = if total_samples > 0 {
                ((local_passed + base_passed) / total_samples as f64).clamp(0.0, 1.0)
            } else {
                0.5
            };
            let note = base.map_or_else(
                || format!("calibrated from {} local runs", local.len()),
                |b| b.note.clone(),
            );
            out.push(BaselinePrior {
                job_key: key,
                expected_s: round_2(expected_s),
                sigma: round_2(sigma),
                p_hang: round_3(p_hang),
                p_par: round_2(base.map_or(DEFAULT_AMDAHL_P_PAR, |b| b.p_par)),
                samples: total_samples,
                pass_rate: round_3(pass_rate),
                note,
            });
        }
        out
    }
}

/// High-precision pure-Rust `erfc(x)` using Abramowitz & Stegun 7.1.26 (max error < 1.5e-7).
fn erfc_approx(x: f64) -> f64 {
    if !x.is_finite() {
        return if x.is_sign_positive() { 0.0 } else { 2.0 };
    }
    let z = x.abs();
    let t = 1.0 / (1.0 + 0.327_591_1 * z);
    let poly = t
        * (0.254_829_592
            + t * (-0.284_496_736
                + t * (1.421_413_741 + t * (-1.453_152_027 + t * 1.061_405_429))));
    let r = poly * (-z * z).exp();
    if x >= 0.0 { r } else { 2.0 - r }
}

/// Standard normal CDF `Phi(x) = 0.5 * erfc(-x / sqrt(2))`.
pub(super) fn normal_cdf(x: f64) -> f64 {
    (0.5 * erfc_approx(-x * core::f64::consts::FRAC_1_SQRT_2)).clamp(0.0, 1.0)
}

/// Log-normal survival function `S_ok(t) = P(T > t | ok) = 1 - Phi(ln(t / median) / sigma)`.
/// Floored at `1e-3` so extreme tail outliers still drive silent runs to `p_hang_post > 0.98`
/// while remaining falsifiable by 3+ live positive progress probes.
pub(super) fn lognormal_survival(t: f64, median: f64, sigma: f64) -> f64 {
    if t <= 0.0 {
        return 1.0;
    }
    let m = median.max(1e-6);
    let s = sigma.max(1e-3);
    let z = (t / m).ln() / s;
    (1.0 - normal_cdf(z)).clamp(1e-3, 1.0)
}

/// Exact conditional expected remaining time for the log-normal healthy branch:
/// `E[T - t | T > t, ok] = m * exp(sigma^2 / 2) * Phi(sigma - ln(t/m)/sigma) / S_ok(t) - t`.
pub(super) fn lognormal_cond_remaining(t: f64, median: f64, sigma: f64) -> f64 {
    let m = median.max(1e-6);
    let s = sigma.max(1e-3);
    let unconditional_mean = m * (0.5 * s * s).exp();
    if t <= 0.0 {
        return unconditional_mean;
    }
    let z = (t / m).ln() / s;
    let survival = (1.0 - normal_cdf(z)).max(1e-12);
    let tail_num = normal_cdf(s - z);
    let cond_total = unconditional_mean * (tail_num / survival);
    (cond_total - t).max(0.0)
}

pub(super) struct DecisionInput<'a> {
    pub(super) prior: MixturePrior,
    pub(super) elapsed_s: f64,
    pub(super) wall_budget_s: f64,
    pub(super) progress_pct: u8,
    pub(super) samples: &'a [ProgressSample],
    pub(super) stall_after: usize,
    pub(super) stop_p_hang: Option<f64>,
    pub(super) stop_alt_cost_s: Option<f64>,
    pub(super) stop_sprt_stall: bool,
    pub(super) sprt_alpha: f64,
    pub(super) sprt_beta: f64,
    pub(super) ignore_zero_delta_stall: bool,
}

/// Exact Bayesian survival + 2-state HMM progress-likelihood filter + Wald SPRT +
/// posterior expected remaining time + optimal stopping rule.
pub(super) fn evaluate_decision(input: &DecisionInput<'_>) -> DecisionSnapshot {
    let elapsed_s = input.elapsed_s.max(0.0);
    let prior_p = clamp_prob(input.prior.p_hang);
    let survival_ok = lognormal_survival(elapsed_s, input.prior.expected_s, input.prior.sigma);

    // 1. Time-survival Bayesian update: S_hang(t) = 1.0 vs S_ok(t).
    let mut p_hang = prior_p / (prior_p + (1.0 - prior_p) * survival_ok);

    // 2. Progress-observation HMM filter + Wald SPRT log-likelihood ratio.
    let alpha = input.sprt_alpha.clamp(1e-4, 0.49);
    let beta = input.sprt_beta.clamp(1e-4, 0.49);
    let upper_a = ((1.0 - beta) / alpha).ln();
    let lower_b = (beta / (1.0 - alpha)).ln();
    let llr_zero = (Q_ZERO_HANG / Q_ZERO_OK).ln();
    let llr_prog = ((1.0 - Q_ZERO_HANG) / (1.0 - Q_ZERO_OK)).ln();

    let mut sprt_llr = 0.0_f64;
    let mut cusum_stall_llr = 0.0_f64;
    let mut consecutive_zeros = 0_usize;

    for sample in input.samples {
        let progressing = sample.delta.is_finite() && sample.delta > 0.0;
        if input.ignore_zero_delta_stall && !progressing {
            continue;
        }
        let p_pred = p_hang + (1.0 - p_hang) * MID_RUN_HANG_HAZARD;
        if progressing {
            consecutive_zeros = 0;
            let num = p_pred * (1.0 - Q_ZERO_HANG);
            let den = num + (1.0 - p_pred) * (1.0 - Q_ZERO_OK);
            p_hang = if den > 0.0 { num / den } else { p_pred };
            sprt_llr = (sprt_llr + llr_prog).clamp(-20.0, 20.0);
            cusum_stall_llr = (cusum_stall_llr + llr_prog).max(0.0);
        } else {
            consecutive_zeros += 1;
            let num = p_pred * Q_ZERO_HANG;
            let den = num + (1.0 - p_pred) * Q_ZERO_OK;
            p_hang = if den > 0.0 { num / den } else { p_pred };
            sprt_llr = (sprt_llr + llr_zero).clamp(-20.0, 20.0);
            cusum_stall_llr = (cusum_stall_llr + llr_zero).min(20.0);
        }
    }

    let sprt_state = if !input.ignore_zero_delta_stall
        && (sprt_llr >= upper_a || cusum_stall_llr >= upper_a)
    {
        SprtState::AcceptStall
    } else if sprt_llr <= lower_b {
        SprtState::AcceptHealthy
    } else {
        SprtState::Continue
    };

    let p_hang_post = clamp_prob(p_hang);

    // 3. Observed progress slope (delta units / second over recent window).
    let progress_slope = compute_progress_slope(input.samples);

    // 4. Posterior expected remaining time E[T_rem | T > elapsed, obs].
    let mut e_rem_ok =
        lognormal_cond_remaining(elapsed_s, input.prior.expected_s, input.prior.sigma);
    if progress_slope > 0.0 && input.progress_pct > 0 && input.progress_pct < 100 {
        let pct_rem = f64::from(100 - input.progress_pct);
        let slope_est = (pct_rem / progress_slope).clamp(1.0, input.wall_budget_s.max(60.0));
        e_rem_ok = 0.5 * e_rem_ok + 0.5 * slope_est;
    }
    let wall_rem = (input.wall_budget_s - elapsed_s).max(0.0);
    let stall_horizon = wall_rem.max(input.prior.expected_s * 3.0);
    let e_rem_s = finite_or(
        (1.0 - p_hang_post) * e_rem_ok + p_hang_post * stall_horizon,
        input.prior.expected_s,
    );

    // 5. Optimal stopping rule.
    let mut stop_reason = None;
    if let Some(threshold) = input.stop_p_hang
        && p_hang_post >= threshold
    {
        stop_reason = Some(format!(
            "p_hang_post {:.3} >= {:.3} (zeros={}, sprt_llr={:.2})",
            p_hang_post, threshold, consecutive_zeros, sprt_llr
        ));
    } else if let Some(alt_cost_s) = input.stop_alt_cost_s
        && e_rem_s > alt_cost_s
    {
        stop_reason = Some(format!(
            "e_rem {:.1}s > alt_cost {:.1}s (p_hang_post={:.3})",
            e_rem_s, alt_cost_s, p_hang_post
        ));
    } else if !input.ignore_zero_delta_stall
        && sprt_state == SprtState::AcceptStall
        && (input.stop_sprt_stall || consecutive_zeros >= input.stall_after)
    {
        stop_reason = Some(format!(
            "Wald SPRT stall accepted (llr={:.2}, zeros={} >= {})",
            cusum_stall_llr.max(sprt_llr),
            consecutive_zeros,
            input.stall_after
        ));
    }

    DecisionSnapshot {
        p_hang_post,
        e_rem_s,
        progress_slope: finite_or(progress_slope, 0.0),
        sprt_llr: finite_or(sprt_llr, 0.0),
        sprt_state,
        consecutive_zeros,
        should_stop: stop_reason.is_some(),
        stop_reason,
    }
}

/// Relative Expected-Value Gate for capped-core parallel side tasks:
/// `delta_e_done = (1 - p_catch) * c_contention - p_catch * t_saved`.
/// Runs iff `delta_e_done < 0` (equivalently `p_catch * t_saved > (1 - p_catch) * c_contention`).
pub(super) fn eval_relative_ev(
    p_catch: f64,
    t_saved_s: f64,
    c_contention_s: f64,
    cores: usize,
    invert_ev_sign: bool,
) -> RelativeEvDecision {
    let p = if p_catch.is_finite() { p_catch.clamp(0.0, 1.0) } else { 0.0 };
    let saved = finite_or(t_saved_s.max(0.0), 0.0);
    let contention = finite_or(c_contention_s.max(0.0), 0.0);
    let delta_e_done_s = (1.0 - p) * contention - p * saved;
    let run = if invert_ev_sign { delta_e_done_s > 0.0 } else { delta_e_done_s < 0.0 };
    RelativeEvDecision {
        p_catch: p,
        t_saved_s: saved,
        c_contention_s: contention,
        delta_e_done_s: finite_or(delta_e_done_s, 0.0),
        run,
        cores,
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct CpmNodeMetrics {
    pub(super) expected_ms: u64,
    pub(super) es_ms: u64,
    pub(super) ef_ms: u64,
    pub(super) ls_ms: u64,
    pub(super) lf_ms: u64,
    pub(super) slack_ms: u64,
    pub(super) is_critical: bool,
}

#[derive(Clone, Debug)]
pub(super) struct CpmInput {
    pub(super) id: String,
    pub(super) expected_ms: u64,
    pub(super) on_demand: bool,
    pub(super) deps: Vec<usize>,
}

/// Computes DAG Critical-Path Method (CPM) earliest/latest schedule and slack in topological order.
/// Nodes with `slack_ms == 0` lie on the critical path and get priority core allocation.
pub(super) fn compute_cpm(nodes: &[CpmInput], topo_order: &[usize]) -> (u64, BTreeMap<String, CpmNodeMetrics>) {
    let n = nodes.len();
    let mut es = vec![0_u64; n];
    let mut ef = vec![0_u64; n];
    let mut succ: Vec<Vec<usize>> = vec![Vec::new(); n];

    for (idx, node) in nodes.iter().enumerate() {
        for &dep in &node.deps {
            if dep < n {
                succ[dep].push(idx);
            }
        }
    }

    let mut makespan = 0_u64;
    for &idx in topo_order {
        let node = &nodes[idx];
        let earliest = node.deps.iter().filter_map(|&d| ef.get(d).copied()).max().unwrap_or(0);
        es[idx] = earliest;
        ef[idx] = earliest.saturating_add(node.expected_ms);
        if !node.on_demand {
            makespan = makespan.max(ef[idx]);
        }
    }

    let mut lf = vec![makespan; n];
    let mut ls = vec![0_u64; n];
    for &idx in topo_order.iter().rev() {
        let node = &nodes[idx];
        let active_succ_ls = succ[idx]
            .iter()
            .filter(|&&s| !nodes[s].on_demand)
            .map(|&s| ls[s])
            .min();
        lf[idx] = active_succ_ls.unwrap_or(makespan);
        ls[idx] = lf[idx].saturating_sub(node.expected_ms);
    }

    let mut map = BTreeMap::new();
    for (idx, node) in nodes.iter().enumerate() {
        let slack_ms = if node.on_demand {
            makespan
        } else {
            ls[idx].saturating_sub(es[idx])
        };
        map.insert(
            node.id.clone(),
            CpmNodeMetrics {
                expected_ms: node.expected_ms,
                es_ms: es[idx],
                ef_ms: ef[idx],
                ls_ms: ls[idx],
                lf_ms: lf[idx],
                slack_ms,
                is_critical: !node.on_demand && slack_ms == 0,
            },
        );
    }
    (makespan, map)
}

fn compute_progress_slope(samples: &[ProgressSample]) -> f64 {
    if samples.is_empty() {
        return 0.0;
    }
    let window_start = samples.len().saturating_sub(5);
    let window = &samples[window_start..];
    let total_delta: f64 = window
        .iter()
        .filter(|s| s.delta.is_finite() && s.delta > 0.0)
        .map(|s| s.delta)
        .sum();
    if total_delta <= 0.0 {
        return 0.0;
    }
    let t_first = if window_start > 0 {
        samples[window_start - 1].elapsed_s
    } else {
        0.0
    };
    let t_last = window.last().map_or(0.0, |s| s.elapsed_s);
    let dt = (t_last - t_first).max(1.0);
    total_delta / dt
}

fn median(values: &mut [f64]) -> f64 {
    values.sort_by(f64::total_cmp);
    let mid = values.len() / 2;
    if values.len() % 2 == 1 {
        values[mid]
    } else {
        0.5 * (values[mid - 1] + values[mid])
    }
}

pub(super) fn clamp_prob(value: f64) -> f64 {
    if value.is_finite() { value.clamp(1e-6, 1.0 - 1e-6) } else { 0.5 }
}

pub(super) fn finite_or(value: f64, fallback: f64) -> f64 {
    if value.is_finite() { value } else { fallback }
}

/// Amdahl's Law runtime on `cores` cores: `T(c) = T(1) * ((1 - p_par) + p_par / c)`.
pub(super) fn amdahl_time_s(t1_s: f64, p_par: f64, cores: usize) -> f64 {
    let t1 = finite_or(t1_s.max(0.001), 0.001);
    let p = finite_or(p_par, DEFAULT_AMDAHL_P_PAR).clamp(0.0, 1.0);
    let c = cores.max(1) as f64;
    t1 * ((1.0 - p) + p / c)
}

/// Estimates empirical Amdahl parallel fraction `p_par in [0, 1]` from measured `(cores, wall_s, cpu_s)`.
pub(super) fn fit_amdahl_p_par(cores: usize, wall_s: f64, cpu_s: f64) -> f64 {
    if cores <= 1 || !wall_s.is_finite() || !cpu_s.is_finite() || wall_s <= 0.0 || cpu_s <= 0.0 {
        return DEFAULT_AMDAHL_P_PAR;
    }
    let c = cores as f64;
    let speedup = (cpu_s / wall_s).clamp(1.0, c);
    let p = (c * (1.0 - 1.0 / speedup)) / (c - 1.0);
    finite_or(p, DEFAULT_AMDAHL_P_PAR).clamp(0.0, 1.0)
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct MoldableJob {
    pub(super) id: String,
    pub(super) t1_s: f64,
    pub(super) p_par: f64,
    pub(super) weight: f64,
    pub(super) min_cores: usize,
    pub(super) max_cores: usize,
}

/// Globally optimal convex greedy core allocation minimizing `sum_i w_i * T_i(c_i)` under Amdahl's Law:
/// repeatedly assigns +1 core to the job with the largest weighted marginal wall-time gain
/// `w_i * (T_i(c) - T_i(c + 1))`.
pub(super) fn allocate_cores_amdahl(
    jobs: &[MoldableJob],
    total_cores: usize,
) -> BTreeMap<String, usize> {
    let mut alloc: Vec<usize> = jobs.iter().map(|j| j.min_cores.max(1)).collect();
    let mut used: usize = alloc.iter().sum();
    while used < total_cores {
        let mut best_idx = None;
        let mut best_gain = 0.0_f64;
        for (idx, job) in jobs.iter().enumerate() {
            let cur = alloc[idx];
            if cur >= job.max_cores.max(job.min_cores.max(1)) {
                continue;
            }
            let gain = job.weight.max(0.0)
                * (amdahl_time_s(job.t1_s, job.p_par, cur)
                    - amdahl_time_s(job.t1_s, job.p_par, cur + 1));
            if gain > best_gain {
                best_gain = gain;
                best_idx = Some(idx);
            }
        }
        let Some(idx) = best_idx else {
            break;
        };
        alloc[idx] += 1;
        used += 1;
    }
    jobs.iter()
        .zip(alloc)
        .map(|(job, cores)| (job.id.clone(), cores))
        .collect()
}

/// Smith's Rule (WSPT) score `weight / T(c)` boosted on `slack == 0` critical-path jobs.
pub(super) fn smith_wspt_score(
    impact: f64,
    is_critical: bool,
    t1_s: f64,
    p_par: f64,
    cores: usize,
) -> f64 {
    let boost = if is_critical { 4.0 } else { 1.0 };
    let weight = finite_or(impact.max(0.01), 1.0) * boost;
    let runtime = amdahl_time_s(t1_s, p_par, cores).max(0.01);
    finite_or(weight / runtime, 0.0)
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct MachineSpec {
    pub(super) machine_id: String,
    pub(super) host: String,
    pub(super) cores: usize,
    pub(super) ram_gb: u32,
    pub(super) arch: String,
    pub(super) speed_factor: f64,
    pub(super) role: String,
}

impl MachineSpec {
    pub(super) fn snapshot(&self) -> json::Value {
        json::object([
            ("machine_id", json::text(&self.machine_id)),
            ("host", json::text(&self.host)),
            ("cores", json::of(&self.cores)),
            ("ram_gb", json::of(&self.ram_gb)),
            ("arch", json::text(&self.arch)),
            ("speed_factor", json::of(&finite_or(self.speed_factor, 1.0))),
            ("role", json::text(&self.role)),
        ])
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct SpeedupOpportunity {
    pub(super) job: String,
    pub(super) current_cores: usize,
    pub(super) target_machine: String,
    pub(super) target_cores: usize,
    pub(super) t_current_s: f64,
    pub(super) t_target_s: f64,
    pub(super) speedup_ratio: f64,
    pub(super) recommendation: String,
}

impl SpeedupOpportunity {
    pub(super) fn snapshot(&self) -> json::Value {
        json::object([
            ("job", json::text(&self.job)),
            ("current_cores", json::of(&self.current_cores)),
            ("target_machine", json::text(&self.target_machine)),
            ("target_cores", json::of(&self.target_cores)),
            ("t_current_s", json::of(&finite_or(self.t_current_s, 0.0))),
            ("t_target_s", json::of(&finite_or(self.t_target_s, 0.0))),
            ("speedup_ratio", json::of(&finite_or(self.speedup_ratio, 1.0))),
            ("recommendation", json::text(&self.recommendation)),
        ])
    }
}

/// Emits a `SpeedupOpportunity` alert whenever dedicating full local cores or offloading to
/// a remote machine in `machines.tab` speeds up a job by `> 50%` (`T_current / T_target > 1.5`).
pub(super) fn detect_speedup_opportunity(
    job: &str,
    t1_s: f64,
    p_par: f64,
    current_cores: usize,
    machines: &[MachineSpec],
) -> Option<SpeedupOpportunity> {
    let t_current_s = amdahl_time_s(t1_s, p_par, current_cores.max(1));
    let mut best: Option<(&MachineSpec, f64)> = None;
    for machine in machines {
        let t_target =
            amdahl_time_s(t1_s, p_par, machine.cores.max(1)) / machine.speed_factor.max(0.1);
        if best.is_none_or(|(_, prev)| t_target < prev) {
            best = Some((machine, t_target));
        }
    }
    let (machine, t_target_s) = best?;
    let speedup_ratio = if t_target_s > 1e-6 { t_current_s / t_target_s } else { 1.0 };
    if speedup_ratio > SPEEDUP_ALERT_RATIO {
        let pct = ((speedup_ratio - 1.0) * 100.0).round();
        Some(SpeedupOpportunity {
            job: job.to_owned(),
            current_cores: current_cores.max(1),
            target_machine: machine.machine_id.clone(),
            target_cores: machine.cores,
            t_current_s: finite_or(t_current_s, 0.0),
            t_target_s: finite_or(t_target_s, 0.0),
            speedup_ratio: finite_or(speedup_ratio, 1.0),
            recommendation: format!(
                "🚨 {} is {:.0}% faster ({:.1}s -> {:.1}s) with {} cores on {} ({})",
                job, pct, t_current_s, t_target_s, machine.cores, machine.machine_id, machine.role
            ),
        })
    } else {
        None
    }
}

fn round_2(value: f64) -> f64 {
    (finite_or(value, 0.0) * 100.0).round() / 100.0
}

fn round_3(value: f64) -> f64 {
    (finite_or(value, 0.0) * 1000.0).round() / 1000.0
}
