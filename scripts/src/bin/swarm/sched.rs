#![blaze::sans_io]

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use blaze_script::json;

use super::{
    board::{Board, PeerMessageKind, matches_forbid},
    decision::{
        CounterfactualDecision, CpmInput, CpmNodeMetrics, DecisionInput, DecisionSnapshot,
        FixDecision, HistoryRecord, HistoryStore, MachineSpec, MoldableJob, ProbeSpec,
        ProgressSample, RelativeEvDecision, ResolvedPrior, SpeedupOpportunity, StopAction,
        allocate_cores_amdahl, compute_cpm, decide_counterfactual, detect_speedup_opportunity,
        eval_relative_ev, evaluate_decision, evaluate_fix, finite_or, smith_wspt_score,
    },
    lang::{Action, Condition, Engine, FactAction, FactPatternArg, NodeSpec, Resource, SwarmPlan},
    store::RunEvent,
};

const TAIL_LINES: usize = 120;
const EVENT_LIMIT: usize = 200;
const COUNTERFACTUAL_LIMIT: usize = 100;

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) enum Plant {
    #[default]
    None,
    IgnoreForbidConstraint,
    DropTimeLadderCheckpoint,
    SkipRaceLoserCancel,
    LeakLeaseOnAbort,
    IgnoreZeroDeltaStall,
    InvertEvSign,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum NodeStatus {
    Pending,
    Standby,
    Running,
    Succeeded,
    Failed,
    Cancelled,
    Aborted,
    Forbidden,
}

impl NodeStatus {
    fn terminal(self) -> bool {
        matches!(
            self,
            Self::Succeeded | Self::Failed | Self::Cancelled | Self::Aborted | Self::Forbidden
        )
    }

    fn as_str(self) -> &'static str {
        match self {
            Self::Pending => "pending",
            Self::Standby => "standby",
            Self::Running => "running",
            Self::Succeeded => "succeeded",
            Self::Failed => "failed",
            Self::Cancelled => "cancelled",
            Self::Aborted => "aborted",
            Self::Forbidden => "forbidden",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum CheckpointStatus {
    Pending,
    FiredTriggered,
    FiredSkipped,
}

impl CheckpointStatus {
    fn as_str(self) -> &'static str {
        match self {
            Self::Pending => "pending",
            Self::FiredTriggered => "fired_triggered",
            Self::FiredSkipped => "fired_skipped",
        }
    }
}

pub(super) enum Event {
    Start,
    Tick,
    NodeProgress {
        node_id: String,
        progress_pct: u8,
        rate: f64,
        stage: String,
        output_line: Option<String>,
    },
    ProbeReading {
        node_id: String,
        metric: f64,
    },
    NodeDoneCheck {
        node_id: String,
        passed: bool,
    },
    NodeExited {
        node_id: String,
        exit_code: i32,
        summary: String,
    },
    FactPosted {
        author: String,
        kind: String,
        args: Vec<String>,
        summary: String,
    },
    HumanSteer {
        node_id: String,
        message: String,
    },
    HumanEscalate {
        node_id: String,
    },
    HumanPivot {
        from_node: String,
        to_node: String,
    },
    HumanKill {
        node_id: String,
        reason: String,
    },
    HumanForbid {
        key: String,
        mode: String,
        reason: String,
    },
}

#[derive(Debug)]
#[must_use]
pub(super) enum Directive {
    LaunchNode {
        node_id: String,
        engine: Engine,
        model: String,
        payload: String,
        worktree: Option<String>,
        leases: Vec<String>,
    },
    CancelNode {
        node_id: String,
        reason: String,
    },
    SteerNode {
        node_id: String,
        message: String,
    },
    EscalateNode {
        node_id: String,
        new_model: String,
    },
    SampleProfile {
        node_id: String,
    },
    RunProbe {
        node_id: String,
        probe: ProbeSpec,
    },
    CheckDoneWhen {
        node_id: String,
        predicate: String,
    },
    RecordHistory(HistoryRecord),
    RecordRunEvent(RunEvent),
    LogEvent {
        ts_ms: u64,
        level: &'static str,
        message: String,
    },
}

pub(super) struct NodeState {
    pub(super) status: NodeStatus,
    pub(super) checkpoints: Vec<CheckpointStatus>,
    pub(super) model: String,
    pub(super) started_ms: Option<u64>,
    pub(super) ended_ms: Option<u64>,
    pub(super) progress_pct: u8,
    pub(super) rate: f64,
    pub(super) stage: String,
    pub(super) output: VecDeque<String>,
    pub(super) resolved_prior: ResolvedPrior,
    pub(super) decision: DecisionSnapshot,
    pub(super) relative_ev: Option<RelativeEvDecision>,
    pub(super) ev_deferred: bool,
    pub(super) cpm: CpmNodeMetrics,
    pub(super) progress_samples: Vec<ProgressSample>,
    worktree: Option<String>,
    next_checkpoint: usize,
    next_probe_ms: u64,
    last_probe_metric: Option<f64>,
    cores_allocated: usize,
    ladder_processed: bool,
}

struct LogEntry {
    ts_ms: u64,
    level: &'static str,
    message: String,
}

pub(super) struct SwarmEngine {
    pub(super) plan: SwarmPlan,
    pub(super) board: Board,
    pub(super) history: HistoryStore,
    pub(super) nodes: BTreeMap<String, NodeState>,
    pub(super) started_ms: Option<u64>,
    pub(super) now_ms: u64,
    pub(super) race_winners: Vec<Option<String>>,
    pub(super) critical_path_ms: u64,
    pub(super) counterfactuals: VecDeque<CounterfactualDecision>,
    pub(super) fix_decisions: Vec<FixDecision>,
    pub(super) machines: Vec<MachineSpec>,
    pub(super) speedup_alerts: Vec<SpeedupOpportunity>,
    plant: Plant,
    node_indices: BTreeMap<String, usize>,
    dependents: BTreeMap<String, Vec<usize>>,
    ready: BTreeSet<usize>,
    completed: VecDeque<String>,
    events: VecDeque<LogEntry>,
    cpu_used: usize,
}

impl SwarmEngine {
    #[cfg(test)]
    pub(super) fn new(plan: SwarmPlan) -> Self {
        Self::with_history_and_plant(plan, HistoryStore::new(), Plant::None)
    }

    pub(super) fn with_history(plan: SwarmPlan, history: HistoryStore) -> Self {
        Self::with_history_and_plant(plan, history, Plant::None)
    }

    #[cfg(test)]
    pub(super) fn with_plant(plan: SwarmPlan, plant: Plant) -> Self {
        Self::with_history_and_plant(plan, HistoryStore::new(), plant)
    }

    pub(super) fn with_history_and_plant(
        plan: SwarmPlan,
        history: HistoryStore,
        plant: Plant,
    ) -> Self {
        let mut dependents: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        let mut node_indices = BTreeMap::new();
        for (index, node) in plan.nodes.iter().enumerate() {
            node_indices.insert(node.id.clone(), index);
        }

        let resolved_priors: Vec<ResolvedPrior> = plan
            .nodes
            .iter()
            .map(|spec| history.resolve_prior(spec.prior_spec()))
            .collect();

        let cpm_inputs: Vec<CpmInput> = plan
            .nodes
            .iter()
            .zip(&resolved_priors)
            .map(|(spec, resolved)| {
                let mut refs = Vec::new();
                if let Some(after) = &spec.after {
                    after.references(&mut refs);
                }
                let deps = refs.into_iter().filter_map(|id| node_indices.get(id).copied()).collect();
                let expected_ms = (resolved.mixture.expected_s * 1000.0).round().max(1.0) as u64;
                CpmInput { id: spec.id.clone(), expected_ms, on_demand: spec.on_demand, deps }
            })
            .collect();
        let topo: Vec<usize> = if plan.topo_order.len() == plan.nodes.len() {
            plan.topo_order.clone()
        } else {
            (0..plan.nodes.len()).collect()
        };
        let (critical_path_ms, cpm_map) = compute_cpm(&cpm_inputs, &topo);

        let wall_budget_s = plan.budget_wall_ms as f64 / 1000.0;
        let mut nodes = BTreeMap::new();
        let mut ready = BTreeSet::new();
        for (index, (node, resolved_prior)) in plan.nodes.iter().zip(resolved_priors).enumerate() {
            let status = if node.on_demand { NodeStatus::Standby } else { NodeStatus::Pending };
            if let Some(after) = &node.after {
                let mut references = Vec::new();
                after.references(&mut references);
                for id in references {
                    dependents.entry(id.to_owned()).or_default().push(index);
                }
            } else if status == NodeStatus::Pending {
                ready.insert(index);
            }
            let relative_ev = node.parallel_when.as_ref().map(|ev| {
                let p_catch = history.resolve_prob(&ev.p_catch);
                let t_saved_s = history.resolve_duration_s(&ev.t_saved);
                let c_contention_s = history.resolve_duration_s(&ev.c_contention);
                eval_relative_ev(
                    p_catch,
                    t_saved_s,
                    c_contention_s,
                    ev.cores,
                    plant == Plant::InvertEvSign,
                )
            });
            let cpm = cpm_map.get(&node.id).copied().unwrap_or(CpmNodeMetrics {
                expected_ms: (resolved_prior.mixture.expected_s * 1000.0) as u64,
                es_ms: 0,
                ef_ms: 0,
                ls_ms: 0,
                lf_ms: 0,
                slack_ms: 0,
                is_critical: !node.on_demand,
            });
            let decision = DecisionSnapshot::initial(resolved_prior.mixture, wall_budget_s);
            let probe_every = node.probe_spec().every_ms;
            nodes.insert(
                node.id.clone(),
                NodeState {
                    status,
                    checkpoints: vec![CheckpointStatus::Pending; node.checkpoints.len()],
                    model: node
                        .model
                        .as_ref()
                        .map_or_else(String::new, |model| model.initial.clone()),
                    started_ms: None,
                    ended_ms: None,
                    progress_pct: 0,
                    rate: 0.0,
                    stage: String::new(),
                    output: VecDeque::new(),
                    resolved_prior,
                    decision,
                    relative_ev,
                    ev_deferred: false,
                    cpm,
                    progress_samples: Vec::new(),
                    worktree: node.auto_worktree.then(|| format!(".swarm/worktrees/{}", node.id)),
                    next_checkpoint: 0,
                    next_probe_ms: probe_every,
                    last_probe_metric: None,
                    cores_allocated: 0,
                    ladder_processed: false,
                },
            );
        }

        let mut board = Board::default();
        if plant != Plant::IgnoreForbidConstraint {
            for (tool, mode, reason) in history.forbidden_arms() {
                board.add_forbid(0, "history_bandit", &tool, &mode, &reason);
            }
        }

        let mut counterfactuals = VecDeque::new();
        let fix_decisions: Vec<FixDecision> = plan
            .fixes
            .iter()
            .map(|fix| {
                let decision = evaluate_fix(fix, &history, 0);
                counterfactuals.push_back(decision.counterfactual.clone());
                decision
            })
            .collect();

        let race_winners = vec![None; plan.races.len()];
        Self {
            plan,
            board,
            history,
            nodes,
            started_ms: None,
            now_ms: 0,
            race_winners,
            critical_path_ms,
            counterfactuals,
            fix_decisions,
            machines: Vec::new(),
            speedup_alerts: Vec::new(),
            plant,
            node_indices,
            dependents,
            ready,
            completed: VecDeque::new(),
            events: VecDeque::new(),
            cpu_used: 0,
        }
    }

    pub(super) fn step(&mut self, now_ms: u64, event: Event) -> Vec<Directive> {
        self.now_ms = self.now_ms.max(now_ms);
        let mut directives = Vec::new();
        self.enforce_budget(&mut directives);
        let poll_done = matches!(event, Event::Tick);

        match event {
            Event::Start => {
                if self.started_ms.is_none() {
                    self.started_ms = Some(self.now_ms);
                    self.log("info", format!("Started {}", self.plan.name), &mut directives);
                }
            }
            Event::Tick => {}
            Event::NodeProgress { node_id, progress_pct, rate, stage, output_line } => {
                if let Some(state) = self.nodes.get_mut(&node_id)
                    && state.status == NodeStatus::Running
                {
                    state.progress_pct = progress_pct.min(100);
                    state.rate = if rate.is_finite() { rate } else { 0.0 };
                    state.stage = stage;
                    if let Some(line) = output_line {
                        if state.output.len() == TAIL_LINES {
                            state.output.pop_front();
                        }
                        state.output.push_back(line);
                    }
                }
            }
            Event::ProbeReading { node_id, metric } => {
                self.record_probe_reading(&node_id, metric, &mut directives);
            }
            Event::NodeDoneCheck { node_id, passed } => {
                if passed && self.running(&node_id) {
                    self.succeed(&node_id, "Completion predicate passed", true, &mut directives);
                }
            }
            Event::NodeExited { node_id, exit_code, summary } => {
                if self.running(&node_id) {
                    let spec = &self.plan.nodes[self.node_indices[&node_id]];
                    if exit_code == 0 && spec.done_when.is_none() {
                        self.succeed(&node_id, &summary, false, &mut directives);
                    } else {
                        self.finish(&node_id, NodeStatus::Failed, &summary, false, &mut directives);
                    }
                }
            }
            Event::FactPosted { author, kind, args, summary } => {
                self.fact(&author, &kind, args, &summary, &mut directives);
            }
            Event::HumanSteer { node_id, message } => {
                self.steer("human", &node_id, &message, &mut directives);
            }
            Event::HumanEscalate { node_id } => self.escalate(&node_id, &mut directives),
            Event::HumanPivot { from_node, to_node } => {
                self.pivot(&from_node, &to_node, &mut directives)
            }
            Event::HumanKill { node_id, reason } => {
                self.finish(&node_id, NodeStatus::Aborted, &reason, true, &mut directives);
            }
            Event::HumanForbid { key, mode, reason } => {
                self.fact("human", "forbid", vec![key, mode], &reason, &mut directives);
            }
        }

        self.advance_running(poll_done, &mut directives);
        self.wake_dependents(&mut directives);
        if self.started_ms.is_some() && self.elapsed_ms() < self.plan.budget_wall_ms {
            self.dispatch(&mut directives);
            self.wake_dependents(&mut directives);
        }
        directives
    }

    pub(super) fn set_machines(&mut self, machines: Vec<MachineSpec>) {
        self.machines = machines;
    }

    pub(super) fn cpu_used(&self) -> usize {
        self.cpu_used
    }

    pub(super) fn is_finished(&self) -> bool {
        self.started_ms.is_some()
            && self
                .nodes
                .values()
                .all(|node| node.status.terminal() || node.status == NodeStatus::Standby)
    }

    pub(super) fn snapshot(&self) -> json::Value {
        let nodes = self.plan.nodes.iter().map(|spec| self.nodes[&spec.id].snapshot(spec));
        let races = self.plan.races.iter().zip(&self.race_winners).map(|(race, winner)| {
            json::object([
                ("name", json::of(&race.name)),
                ("members", json::of(&race.members)),
                ("winner", json::of(winner)),
            ])
        });
        let events = self.events.iter().map(|event| {
            json::object([
                ("ts_ms", json::of(&event.ts_ms)),
                ("level", json::text(event.level)),
                ("message", json::text(&event.message)),
            ])
        });
        let mut running = 0;
        let mut net_used = 0;
        let mut store_used = 0;
        for node in self.plan.nodes.iter().filter(|node| self.running(&node.id)) {
            running += 1;
            net_used += usize::from(node.uses == Some(Resource::Net));
            store_used += usize::from(node.uses == Some(Resource::Store));
        }
        let bandit_arms = self.history.bandit_arms().into_iter().map(|arm| {
            json::object([
                ("tool", json::text(&arm.tool)),
                ("mode", json::text(&arm.mode)),
                ("successes", json::of(&arm.successes)),
                ("failures", json::of(&arm.failures)),
                ("mean_s", json::of(&finite_or(arm.mean_s, 0.0))),
                ("auto_forbidden", json::of(&arm.auto_forbidden)),
            ])
        });
        let counterfactuals = self.counterfactuals.iter().map(CounterfactualDecision::snapshot);
        let fixes = self.fix_decisions.iter().map(FixDecision::snapshot);
        let speedup_alerts = self.speedup_alerts.iter().map(SpeedupOpportunity::snapshot);
        let machines = self.machines.iter().map(MachineSpec::snapshot);
        json::object([
            ("name", json::text(&self.plan.name)),
            ("now_ms", json::of(&self.now_ms)),
            ("started_ms", json::of(&self.started_ms)),
            ("elapsed_ms", json::of(&self.elapsed_ms())),
            ("budget_wall_ms", json::of(&self.plan.budget_wall_ms)),
            ("critical_path_ms", json::of(&self.critical_path_ms)),
            ("budget_cpu", json::of(&self.plan.budget_cpu)),
            ("cpu_used", json::of(&self.cpu_used)),
            ("net_used", json::of(&net_used)),
            ("store_used", json::of(&store_used)),
            ("running", json::of(&running)),
            ("finished", json::of(&self.is_finished())),
            ("calibration", self.history.calibration().snapshot()),
            ("bandit_arms", json::list(bandit_arms)),
            ("counterfactuals", json::list(counterfactuals)),
            ("fixes", json::list(fixes)),
            ("speedup_alerts", json::list(speedup_alerts)),
            ("machines", json::list(machines)),
            ("nodes", json::list(nodes)),
            ("races", json::list(races)),
            ("board", self.board.snapshot()),
            ("events", json::list(events)),
        ])
    }

    fn elapsed_ms(&self) -> u64 {
        self.started_ms.map_or(0, |started| self.now_ms.saturating_sub(started))
    }

    fn running(&self, id: &str) -> bool {
        self.nodes.get(id).is_some_and(|node| node.status == NodeStatus::Running)
    }

    fn log(&mut self, level: &'static str, message: String, directives: &mut Vec<Directive>) {
        let ts_ms = self.now_ms;
        if self.events.len() == EVENT_LIMIT {
            self.events.pop_front();
        }
        self.events.push_back(LogEntry { ts_ms, level, message: message.clone() });
        directives.push(Directive::LogEvent { ts_ms, level, message });
    }

    fn record_counterfactual(&mut self, decision: CounterfactualDecision) {
        if self.counterfactuals.len() == COUNTERFACTUAL_LIMIT {
            self.counterfactuals.pop_front();
        }
        self.counterfactuals.push_back(decision);
    }

    fn emit_run_event(
        &self,
        job: &str,
        event: &str,
        action: &str,
        detail: &str,
        directives: &mut Vec<Directive>,
    ) {
        let (elapsed_s, progress, p_hang_post, e_rem_s) = self.nodes.get(job).map_or(
            (self.elapsed_ms() as f64 / 1000.0, 0, 0.0, 0.0),
            |node| {
                let elapsed = node.started_ms.map_or(0.0, |s| {
                    node.ended_ms.unwrap_or(self.now_ms).saturating_sub(s) as f64 / 1000.0
                });
                (elapsed, node.progress_pct, node.decision.p_hang_post, node.decision.e_rem_s)
            },
        );
        directives.push(Directive::RecordRunEvent(RunEvent {
            seq: 0,
            ts_ms: self.now_ms,
            job: job.to_owned(),
            event: event.to_owned(),
            elapsed_s,
            progress,
            p_hang_post,
            e_rem_s,
            action: action.to_owned(),
            detail: detail.to_owned(),
        }));
    }

    fn has_active_critical_node(&self, excluding: &str) -> bool {
        self.nodes.iter().any(|(id, node)| {
            id != excluding
                && node.cpm.is_critical
                && matches!(node.status, NodeStatus::Running | NodeStatus::Pending)
        })
    }

    fn record_probe_reading(
        &mut self,
        node_id: &str,
        metric: f64,
        directives: &mut Vec<Directive>,
    ) {
        if !self.running(node_id) {
            return;
        }
        let Some(&index) = self.node_indices.get(node_id) else {
            return;
        };
        let (elapsed_s, delta) = {
            let Some(node) = self.nodes.get_mut(node_id) else {
                return;
            };
            let elapsed_s =
                self.now_ms.saturating_sub(node.started_ms.unwrap_or(self.now_ms)) as f64 / 1000.0;
            let prev = node.last_probe_metric.unwrap_or(0.0);
            let delta = if metric.is_finite() { (metric - prev).max(0.0) } else { 0.0 };
            node.last_probe_metric = Some(if metric.is_finite() { metric } else { prev });
            node.progress_samples.push(ProgressSample { elapsed_s, delta });
            (elapsed_s, delta)
        };
        self.refresh_node_decision(index, directives);
        let detail = format!("probe delta={delta:.2} at {elapsed_s:.1}s");
        self.emit_run_event(node_id, "probe", "observe", &detail, directives);
    }

    fn refresh_node_decision(&mut self, index: usize, directives: &mut Vec<Directive>) {
        let id = self.plan.nodes[index].id.clone();
        if !self.running(&id) {
            return;
        }
        let spec = &self.plan.nodes[index];
        let probe = spec.probe_spec();
        let stop = spec.stop_rule();
        let alt_cost_s = stop.alt_cost.as_ref().map(|p| self.history.resolve_duration_s(p));
        let wall_budget_s = self.plan.budget_wall_ms as f64 / 1000.0;
        let decision = {
            let node = &self.nodes[&id];
            let elapsed_s =
                self.now_ms.saturating_sub(node.started_ms.unwrap_or(self.now_ms)) as f64 / 1000.0;
            evaluate_decision(&DecisionInput {
                prior: node.resolved_prior.mixture,
                elapsed_s,
                wall_budget_s,
                progress_pct: node.progress_pct,
                samples: &node.progress_samples,
                stall_after: probe.stall_after,
                stop_p_hang: stop.p_hang_threshold,
                stop_alt_cost_s: alt_cost_s,
                stop_sprt_stall: stop.sprt_stall,
                sprt_alpha: probe.alpha,
                sprt_beta: probe.beta,
                ignore_zero_delta_stall: self.plant == Plant::IgnoreZeroDeltaStall,
            })
        };
        if let Some(node) = self.nodes.get_mut(&id) {
            node.decision = decision.clone();
        }
        if decision.should_stop {
            let reason = decision
                .stop_reason
                .unwrap_or_else(|| String::from("Optimal-stopping threshold reached"));
            let do_cost = alt_cost_s.unwrap_or(self.nodes[&id].resolved_prior.mixture.expected_s);
            let cf = decide_counterfactual(
                self.now_ms,
                &id,
                stop.action.as_str(),
                do_cost,
                decision.e_rem_s,
                &reason,
            );
            self.record_counterfactual(cf);
            self.emit_run_event(&id, "optimal_stop", stop.action.as_str(), &reason, directives);
            match stop.action {
                StopAction::AbortAndProbe => {
                    directives.push(Directive::SampleProfile { node_id: id.clone() });
                    self.finish(
                        &id,
                        NodeStatus::Aborted,
                        &format!("Optimal-stopping abort: {reason}"),
                        true,
                        directives,
                    );
                }
                StopAction::Abort => {
                    self.finish(
                        &id,
                        NodeStatus::Aborted,
                        &format!("Optimal-stopping abort: {reason}"),
                        true,
                        directives,
                    );
                }
                StopAction::Escalate => self.escalate(&id, directives),
                StopAction::SampleProfile => {
                    directives.push(Directive::SampleProfile { node_id: id });
                }
            }
        }
    }

    fn enforce_budget(&mut self, directives: &mut Vec<Directive>) {
        if self.started_ms.is_none() || self.elapsed_ms() < self.plan.budget_wall_ms {
            return;
        }
        let expired: Vec<_> = self
            .nodes
            .iter()
            .filter(|(_, node)| !node.status.terminal())
            .map(|(id, _)| id.clone())
            .collect();
        for id in expired {
            self.finish(&id, NodeStatus::Aborted, "Wall budget expired", true, directives);
        }
    }

    fn finish(
        &mut self,
        id: &str,
        status: NodeStatus,
        reason: &str,
        stop_process: bool,
        directives: &mut Vec<Directive>,
    ) {
        let Some(node) = self.nodes.get_mut(id).filter(|node| !node.status.terminal()) else {
            return;
        };
        let was_running = node.status == NodeStatus::Running;
        let cores_allocated = node.cores_allocated;
        let started_ms = node.started_ms;
        let predicted_s = node.resolved_prior.mixture.expected_s;
        let predicted_p_pass = (1.0 - node.resolved_prior.mixture.p_hang).clamp(0.01, 0.99);
        let stalled = node.decision.should_stop || status == NodeStatus::Aborted;
        node.status = status;
        node.ended_ms = Some(self.now_ms);
        node.cores_allocated = 0;
        if status == NodeStatus::Succeeded {
            node.progress_pct = 100;
            self.board.post_message(self.now_ms, id, "board", PeerMessageKind::Done, reason);
        }
        if was_running {
            self.cpu_used = self.cpu_used.saturating_sub(cores_allocated);
            if self.plant != Plant::LeakLeaseOnAbort || status != NodeStatus::Aborted {
                self.board.release_leases(id);
            }
            if stop_process {
                if status != NodeStatus::Succeeded {
                    self.board.post_message(
                        self.now_ms,
                        "swarm",
                        id,
                        PeerMessageKind::Interrupt,
                        reason,
                    );
                }
                directives.push(Directive::CancelNode {
                    node_id: id.to_owned(),
                    reason: reason.to_owned(),
                });
            }
            if matches!(status, NodeStatus::Succeeded | NodeStatus::Failed | NodeStatus::Aborted) {
                let spec = &self.plan.nodes[self.node_indices[id]];
                let actual_s = self
                    .now_ms
                    .saturating_sub(started_ms.unwrap_or(self.now_ms)) as f64
                    / 1000.0;
                let record = HistoryRecord {
                    job_key: spec.id.clone(),
                    tool: spec.engine.as_str().to_owned(),
                    mode: spec.uses.map_or_else(|| String::from("default"), |u| u.as_str().to_owned()),
                    predicted_s,
                    actual_s: actual_s.max(0.01),
                    predicted_p_pass,
                    passed: status == NodeStatus::Succeeded,
                    stalled,
                    ts_epoch_s: self.now_ms / 1000,
                };
                if cores_allocated > 1 {
                    self.history.record_amdahl_sample(
                        &spec.id,
                        cores_allocated,
                        actual_s.max(0.01),
                        actual_s.max(0.01) * cores_allocated as f64,
                    );
                }
                self.history.record(record.clone());
                directives.push(Directive::RecordHistory(record));
            }
        }
        self.completed.push_back(id.to_owned());
        let level = if status == NodeStatus::Succeeded { "info" } else { "warning" };
        self.log(level, format!("{id} {} · {reason}", status.as_str()), directives);
        self.emit_run_event(id, status.as_str(), status.as_str(), reason, directives);
    }

    fn succeed(
        &mut self,
        id: &str,
        reason: &str,
        stop_process: bool,
        directives: &mut Vec<Directive>,
    ) {
        self.finish(id, NodeStatus::Succeeded, reason, stop_process, directives);
        let mut losers = BTreeSet::new();
        for (race, winner) in self.plan.races.iter().zip(&mut self.race_winners) {
            if winner.is_none() && race.members.iter().any(|member| member == id) {
                *winner = Some(id.to_owned());
                if self.plant != Plant::SkipRaceLoserCancel {
                    losers.extend(race.members.iter().filter(|member| *member != id).cloned());
                }
            }
        }
        for loser in losers {
            self.finish(
                &loser,
                NodeStatus::Cancelled,
                &format!("Race won by {id}"),
                true,
                directives,
            );
        }
    }

    fn wake_dependents(&mut self, directives: &mut Vec<Directive>) {
        while let Some(done) = self.completed.pop_front() {
            let Some(indices) = self.dependents.get(&done) else {
                continue;
            };
            let mut blocked = Vec::new();
            for &index in indices {
                let node = &self.plan.nodes[index];
                let Some(after) = &node.after else {
                    continue;
                };
                let status = self.nodes[&node.id].status;
                if !matches!(status, NodeStatus::Pending | NodeStatus::Standby) {
                    continue;
                }
                if !after.satisfied(&|id| {
                    let status = self.nodes[id].status;
                    status == NodeStatus::Succeeded || !status.terminal()
                }) {
                    blocked.push(node.id.clone());
                } else if status == NodeStatus::Pending
                    && after.satisfied(&|id| self.nodes[id].status == NodeStatus::Succeeded)
                {
                    self.ready.insert(index);
                }
            }
            for id in blocked {
                self.finish(
                    &id,
                    NodeStatus::Cancelled,
                    "Dependencies cannot succeed",
                    false,
                    directives,
                );
            }
        }
    }

    fn dispatch(&mut self, directives: &mut Vec<Directive>) {
        let mut ordered: Vec<usize> = std::mem::take(&mut self.ready).into_iter().collect();
        ordered.sort_by(|&a, &b| {
            let na = &self.nodes[&self.plan.nodes[a].id];
            let nb = &self.nodes[&self.plan.nodes[b].id];
            let wspt_a = smith_wspt_score(
                1.0,
                na.cpm.is_critical,
                na.resolved_prior.mixture.expected_s,
                na.resolved_prior.p_par,
                1,
            );
            let wspt_b = smith_wspt_score(
                1.0,
                nb.cpm.is_critical,
                nb.resolved_prior.mixture.expected_s,
                nb.resolved_prior.p_par,
                1,
            );
            na.cpm
                .slack_ms
                .cmp(&nb.cpm.slack_ms)
                .then_with(|| wspt_b.total_cmp(&wspt_a))
                .then_with(|| a.cmp(&b))
        });

        let free_cpu = self.plan.budget_cpu.saturating_sub(self.cpu_used);
        let moldable: Vec<MoldableJob> = ordered
            .iter()
            .filter_map(|&idx| {
                let spec = &self.plan.nodes[idx];
                let node = self.nodes.get(&spec.id)?;
                if node.status != NodeStatus::Pending || spec.uses != Some(Resource::Cpu) {
                    return None;
                }
                let max_cores = node.relative_ev.map_or(1, |ev| ev.cores.max(1));
                Some(MoldableJob {
                    id: spec.id.clone(),
                    t1_s: node.resolved_prior.mixture.expected_s,
                    p_par: node.resolved_prior.p_par,
                    weight: if node.cpm.is_critical { 4.0 } else { 1.0 },
                    min_cores: 1,
                    max_cores: max_cores.min(self.plan.budget_cpu.max(1)),
                })
            })
            .collect();
        let amdahl_alloc = if free_cpu >= moldable.len() && !moldable.is_empty() {
            allocate_cores_amdahl(&moldable, free_cpu)
        } else {
            BTreeMap::new()
        };

        for index in ordered {
            let id = self.plan.nodes[index].id.clone();
            if self.nodes.get(&id).is_none_or(|node| node.status != NodeStatus::Pending) {
                continue;
            }
            let spec = &self.plan.nodes[index];
            let cpu = spec.uses == Some(Resource::Cpu);
            let ev_decision = self.nodes[&id].relative_ev;
            let cores_needed = if let Some(ev) = ev_decision {
                if cpu { ev.cores.min(self.plan.budget_cpu).max(1) } else { 0 }
            } else if cpu {
                amdahl_alloc.get(&id).copied().unwrap_or(1)
            } else {
                0
            };

            if let Some(ev) = ev_decision {
                let base_s = self.critical_path_ms as f64 / 1000.0;
                let cf = decide_counterfactual(
                    self.now_ms,
                    &id,
                    &format!("parallel(cores={})", ev.cores),
                    base_s + ev.delta_e_done_s,
                    base_s,
                    format!(
                        "p_catch={:.2}, t_saved={:.1}s, c_contention={:.1}s, delta={:+.1}s",
                        ev.p_catch, ev.t_saved_s, ev.c_contention_s, ev.delta_e_done_s
                    ),
                );
                if !ev.run && self.has_active_critical_node(&id) {
                    if !self.nodes[&id].ev_deferred {
                        self.record_counterfactual(cf);
                        if let Some(node) = self.nodes.get_mut(&id) {
                            node.ev_deferred = true;
                        }
                        self.emit_run_event(
                            &id,
                            "ev_gate",
                            "defer_side_task",
                            &format!("delta_e_done={:+.1}s >= 0; waiting for critical path", ev.delta_e_done_s),
                            directives,
                        );
                    }
                    self.ready.insert(index);
                    continue;
                }
                self.record_counterfactual(cf);
                if let Some(node) = self.nodes.get_mut(&id) {
                    node.ev_deferred = false;
                }
            }

            let patterns: Vec<&str> = spec.write_patterns().collect();
            if (cores_needed > 0 && self.cpu_used + cores_needed > self.plan.budget_cpu)
                || !self.board.can_acquire_leases(&spec.id, &patterns, spec.auto_worktree)
            {
                self.ready.insert(index);
                continue;
            }
            if self.plant != Plant::IgnoreForbidConstraint
                && let Some(rule) = self.board.matching_forbid(spec)
            {
                let reason = format!("Forbidden by {}: {}", rule.author, rule.reason);
                self.finish(&id, NodeStatus::Forbidden, &reason, false, directives);
                continue;
            }
            let worktree = self.nodes[&id].worktree.clone();
            let leases =
                match self.board.acquire_leases(self.now_ms, &spec.id, &patterns, worktree.clone())
                {
                    Ok(leases) => leases.into_iter().map(|lease| lease.pattern).collect(),
                    Err(reason) => {
                        self.finish(&id, NodeStatus::Failed, &reason, false, directives);
                        continue;
                    }
                };
            let (model, expected_s) = {
                let node = self.nodes.get_mut(&id).expect("pending node exists");
                node.status = NodeStatus::Running;
                node.started_ms = Some(self.now_ms);
                node.stage = "planning".to_owned();
                node.cores_allocated = cores_needed;
                (node.model.clone(), node.resolved_prior.mixture.expected_s)
            };
            self.cpu_used += cores_needed;
            let wall_s = self.plan.budget_wall_ms as f64 / 1000.0;
            self.record_counterfactual(decide_counterfactual(
                self.now_ms,
                &id,
                "run",
                expected_s,
                wall_s,
                format!("dispatch slack={}ms", self.nodes[&id].cpm.slack_ms),
            ));
            let spec = &self.plan.nodes[index];
            let payload = if matches!(spec.engine, Engine::Shell | Engine::Neon) {
                spec.cmd.as_ref().or(spec.prompt.as_ref())
            } else {
                spec.prompt.as_ref().or(spec.cmd.as_ref())
            };
            directives.push(Directive::LaunchNode {
                node_id: id.clone(),
                engine: spec.engine,
                model,
                payload: payload.cloned().unwrap_or_default(),
                worktree,
                leases,
            });
            self.emit_run_event(&id, "launched", "run", "dispatched", directives);
            let p_par = self.nodes[&id].resolved_prior.p_par;
            if let Some(opp) = detect_speedup_opportunity(
                &id,
                expected_s,
                p_par,
                cores_needed.max(1),
                &self.machines,
            ) {
                self.speedup_alerts.retain(|existing| existing.job != id);
                let rec = opp.recommendation.clone();
                self.speedup_alerts.push(opp);
                self.log("info", rec.clone(), directives);
                self.emit_run_event(&id, "speedup_opportunity", "speedup_alert", &rec, directives);
            }
        }
    }

    fn advance_running(&mut self, poll_done: bool, directives: &mut Vec<Directive>) {
        let running: Vec<_> = self
            .plan
            .nodes
            .iter()
            .enumerate()
            .filter(|(_, node)| self.running(&node.id))
            .map(|(index, _)| index)
            .collect();
        for index in running {
            self.advance_node(index, poll_done, directives);
        }
    }

    fn advance_node(&mut self, index: usize, poll_done: bool, directives: &mut Vec<Directive>) {
        let id = self.plan.nodes[index].id.clone();
        while self.running(&id) {
            let spec = &self.plan.nodes[index];
            let node = &self.nodes[&id];
            let elapsed = self.now_ms.saturating_sub(node.started_ms.unwrap_or(self.now_ms));
            let checkpoint =
                spec.checkpoints.get(node.next_checkpoint).filter(|cp| cp.at_ms <= elapsed);
            let upgrade_at = spec
                .model
                .as_ref()
                .and_then(|model| model.upgrade.as_ref())
                .map(|(_, at_ms)| *at_ms)
                .filter(|at_ms| !node.ladder_processed && *at_ms <= elapsed);
            if upgrade_at.is_some_and(|at_ms| checkpoint.is_none_or(|cp| at_ms < cp.at_ms)) {
                self.escalate(&id, directives);
                continue;
            }

            let Some(checkpoint) = checkpoint else {
                if poll_done {
                    let probe_due = {
                        let node = &self.nodes[&id];
                        let elapsed =
                            self.now_ms.saturating_sub(node.started_ms.unwrap_or(self.now_ms));
                        elapsed >= node.next_probe_ms
                    };
                    if probe_due {
                        let probe = self.plan.nodes[index].probe_spec().clone();
                        if let Some(node) = self.nodes.get_mut(&id) {
                            let elapsed =
                                self.now_ms.saturating_sub(node.started_ms.unwrap_or(self.now_ms));
                            while node.next_probe_ms <= elapsed {
                                node.next_probe_ms =
                                    node.next_probe_ms.saturating_add(probe.every_ms.max(1));
                            }
                        }
                        directives.push(Directive::RunProbe { node_id: id.clone(), probe });
                    }
                    self.refresh_node_decision(index, directives);
                    if !self.running(&id) {
                        return;
                    }
                    if let Some(predicate) = &self.plan.nodes[index].done_when {
                        directives.push(Directive::CheckDoneWhen {
                            node_id: id,
                            predicate: predicate.clone(),
                        });
                    }
                }
                return;
            };
            let triggered = match &checkpoint.condition {
                None => true,
                Some(Condition::RateLess(rate)) => node.rate < *rate,
                Some(Condition::StageNot(stage)) => node.stage != *stage,
            };
            let Some(node) = self.nodes.get_mut(&id) else {
                return;
            };
            let slot = node.next_checkpoint;
            node.next_checkpoint += 1;
            if self.plant == Plant::DropTimeLadderCheckpoint && slot == 0 {
                continue;
            }
            node.checkpoints[slot] = if triggered {
                CheckpointStatus::FiredTriggered
            } else {
                CheckpointStatus::FiredSkipped
            };
            if triggered {
                let action = checkpoint.action.clone();
                self.checkpoint(&id, action, directives);
            }
        }
    }

    fn checkpoint(&mut self, id: &str, action: Action, directives: &mut Vec<Directive>) {
        match action {
            Action::Spawn(target) => self.spawn(&target),
            Action::SampleProfile => {
                directives.push(Directive::SampleProfile { node_id: id.to_owned() })
            }
            Action::Escalate => self.escalate(id, directives),
            Action::Steer(message) => self.steer("checkpoint", id, &message, directives),
            Action::Pivot(target) => self.pivot(id, &target, directives),
            Action::Abort => {
                self.finish(id, NodeStatus::Aborted, "Time-ladder abort", true, directives)
            }
        }
    }

    fn spawn(&mut self, id: &str) {
        let Some(&index) = self.node_indices.get(id) else {
            return;
        };
        let spec = &self.plan.nodes[index];
        let ready = spec.after.as_ref().is_none_or(|dep| {
            dep.satisfied(&|dependency| self.nodes[dependency].status == NodeStatus::Succeeded)
        });
        if let Some(state) =
            self.nodes.get_mut(id).filter(|state| state.status == NodeStatus::Standby)
        {
            state.status = NodeStatus::Pending;
            if ready {
                self.ready.insert(index);
            }
        }
    }

    fn pivot(&mut self, from: &str, to: &str, directives: &mut Vec<Directive>) {
        if from == to
            || !self.running(from)
            || self.nodes.get(to).is_none_or(|node| node.status.terminal())
        {
            return;
        }
        self.finish(from, NodeStatus::Cancelled, &format!("Pivoted to {to}"), true, directives);
        self.spawn(to);
    }

    fn steer(&mut self, author: &str, id: &str, message: &str, directives: &mut Vec<Directive>) {
        if self.running(id) {
            self.board.post_message(self.now_ms, author, id, PeerMessageKind::Steer, message);
            directives
                .push(Directive::SteerNode { node_id: id.to_owned(), message: message.to_owned() });
        }
    }

    fn escalate(&mut self, id: &str, directives: &mut Vec<Directive>) {
        let Some(node) = self.nodes.get_mut(id).filter(|node| node.status == NodeStatus::Running)
        else {
            return;
        };
        let spec = &self.plan.nodes[self.node_indices[id]];
        let Some((new_model, _)) = spec.model.as_ref().and_then(|model| model.upgrade.as_ref())
        else {
            return;
        };
        node.ladder_processed = true;
        if node.model != *new_model {
            node.model.clone_from(new_model);
            directives.push(Directive::EscalateNode {
                node_id: id.to_owned(),
                new_model: new_model.clone(),
            });
            self.log("info", format!("{id} escalated to {new_model}"), directives);
        }
    }

    fn fact(
        &mut self,
        author: &str,
        kind: &str,
        args: Vec<String>,
        summary: &str,
        directives: &mut Vec<Directive>,
    ) {
        let rules: Vec<_> = self
            .plan
            .rules
            .iter()
            .filter(|rule| rule.kind == kind)
            .filter_map(|rule| {
                let bindings = bind_fact(&rule.args, &args)?;
                Some(match &rule.action {
                    FactAction::CancelMatching(key, mode) => FactEffect::Cancel(
                        fact_arg(key, &bindings)?.to_owned(),
                        fact_arg(mode, &bindings)?.to_owned(),
                    ),
                    FactAction::Steer(id, message) => {
                        FactEffect::Steer(id.clone(), message.clone())
                    }
                    FactAction::Spawn(id) => FactEffect::Spawn(id.clone()),
                })
            })
            .collect();
        let id = self.board.post_fact(self.now_ms, author, kind, args, summary);
        self.board.post_message(self.now_ms, author, "board", PeerMessageKind::Fact, summary);

        if kind == "forbid" && self.plant != Plant::IgnoreForbidConstraint {
            let matching: Vec<_> = self
                .plan
                .nodes
                .iter()
                .filter(|spec| !self.nodes[&spec.id].status.terminal())
                .filter_map(|spec| {
                    let rule = self.board.matching_forbid(spec)?;
                    Some((
                        spec.id.clone(),
                        format!("Forbidden by {}: {}", rule.author, rule.reason),
                    ))
                })
                .collect();
            for (node_id, reason) in matching {
                self.finish(&node_id, NodeStatus::Forbidden, &reason, true, directives);
            }
        }
        for effect in rules {
            match effect {
                FactEffect::Cancel(key, mode) => {
                    if self.plant != Plant::IgnoreForbidConstraint {
                        let matching: Vec<_> = self
                            .plan
                            .nodes
                            .iter()
                            .filter(|spec| {
                                !self.nodes[&spec.id].status.terminal()
                                    && matches_forbid(spec, &key, &mode)
                            })
                            .map(|spec| spec.id.clone())
                            .collect();
                        for node_id in matching {
                            self.finish(
                                &node_id,
                                NodeStatus::Forbidden,
                                &format!("Cancelled by fact #{id}: {summary}"),
                                true,
                                directives,
                            );
                        }
                    }
                }
                FactEffect::Steer(target, message) => {
                    self.steer(author, &target, &message, directives)
                }
                FactEffect::Spawn(target) => self.spawn(&target),
            }
        }
    }
}

impl NodeState {
    fn snapshot(&self, spec: &NodeSpec) -> json::Value {
        let model_ladder = spec.model.as_ref().map_or(json::Value::Null, |model| {
            let (to, at_ms) = model
                .upgrade
                .as_ref()
                .map_or((None, None), |(to, at)| (Some(to.as_str()), Some(*at)));
            json::object([
                ("from", json::text(&model.initial)),
                ("to", json::of(&to)),
                ("at_ms", json::of(&at_ms)),
            ])
        });
        let checkpoints =
            spec.checkpoints.iter().zip(&self.checkpoints).map(|(checkpoint, status)| {
                json::object([
                    ("at_ms", json::of(&checkpoint.at_ms)),
                    ("status", json::text(status.as_str())),
                    ("action", json::text(&checkpoint.action.label())),
                    ("condition", json::of(&checkpoint.condition.as_ref().map(Condition::label))),
                ])
            });
        let prior_json = json::object([
            ("expected_s", json::of(&finite_or(self.resolved_prior.mixture.expected_s, 0.0))),
            ("sigma", json::of(&finite_or(self.resolved_prior.mixture.sigma, 0.4))),
            ("p_hang", json::of(&finite_or(self.resolved_prior.mixture.p_hang, 0.1))),
            ("p_par", json::of(&finite_or(self.resolved_prior.p_par, 0.5))),
            ("from_guess", json::of(&self.resolved_prior.from_guess)),
            ("unmeasured_fallback", json::of(&self.resolved_prior.unmeasured_fallback)),
            ("bias_factor", json::of(&finite_or(self.resolved_prior.bias_factor, 1.0))),
            ("brier_score", json::of(&finite_or(self.resolved_prior.brier_score, 0.0))),
            ("expected_provenance", json::text(&self.resolved_prior.expected_provenance)),
            ("p_hang_provenance", json::text(&self.resolved_prior.p_hang_provenance)),
        ]);
        let probe = spec.probe_spec();
        let probe_json = json::object([
            ("every_ms", json::of(&probe.every_ms)),
            ("source", json::text(&probe.source.label())),
            ("stall_after", json::of(&probe.stall_after)),
        ]);
        json::object([
            ("id", json::text(&spec.id)),
            ("engine", json::text(spec.engine.as_str())),
            ("status", json::text(self.status.as_str())),
            ("started_ms", json::of(&self.started_ms)),
            ("ended_ms", json::of(&self.ended_ms)),
            ("progress_pct", json::of(&self.progress_pct)),
            ("rate", json::of(&finite_or(self.rate, 0.0))),
            ("stage", json::text(&self.stage)),
            ("model", json::text(&self.model)),
            ("model_ladder", model_ladder),
            ("p_hang_post", json::of(&finite_or(self.decision.p_hang_post, 0.0))),
            ("e_rem_s", json::of(&finite_or(self.decision.e_rem_s, 0.0))),
            ("progress_slope", json::of(&finite_or(self.decision.progress_slope, 0.0))),
            ("sprt_llr", json::of(&finite_or(self.decision.sprt_llr, 0.0))),
            ("sprt_state", json::text(self.decision.sprt_state.as_str())),
            ("consecutive_zeros", json::of(&self.decision.consecutive_zeros)),
            ("should_stop", json::of(&self.decision.should_stop)),
            ("stop_reason", json::of(&self.decision.stop_reason)),
            ("slack_ms", json::of(&self.cpm.slack_ms)),
            ("is_critical", json::of(&self.cpm.is_critical)),
            (
                "cpm",
                json::object([
                    ("expected_ms", json::of(&self.cpm.expected_ms)),
                    ("es_ms", json::of(&self.cpm.es_ms)),
                    ("ef_ms", json::of(&self.cpm.ef_ms)),
                    ("ls_ms", json::of(&self.cpm.ls_ms)),
                    ("lf_ms", json::of(&self.cpm.lf_ms)),
                    ("slack_ms", json::of(&self.cpm.slack_ms)),
                    ("is_critical", json::of(&self.cpm.is_critical)),
                ]),
            ),
            ("ev_deferred", json::of(&self.ev_deferred)),
            (
                "relative_ev",
                self.relative_ev.as_ref().map_or(json::Value::Null, RelativeEvDecision::snapshot),
            ),
            ("prior", prior_json),
            ("probe", probe_json),
            ("auto_worktree", json::of(&spec.auto_worktree)),
            ("worktree", json::of(&self.worktree)),
            ("uses", json::of(&spec.uses.map(Resource::as_str))),
            ("lease", json::of(&spec.lease)),
            ("reads", json::of(&spec.reads)),
            ("writes", json::of(&spec.writes)),
            ("after", json::of(&spec.after.as_ref().map(ToString::to_string))),
            ("on_demand", json::of(&spec.on_demand)),
            ("prompt", json::of(&spec.prompt)),
            ("cmd", json::of(&spec.cmd)),
            ("done_when", json::of(&spec.done_when)),
            ("checkpoints", json::list(checkpoints)),
            ("output", json::list(self.output.iter().map(|line| json::text(line)))),
        ])
    }
}

enum FactEffect {
    Cancel(String, String),
    Steer(String, String),
    Spawn(String),
}

fn bind_fact<'a>(
    pattern: &'a [FactPatternArg],
    args: &'a [String],
) -> Option<BTreeMap<&'a str, &'a str>> {
    if pattern.len() != args.len() {
        return None;
    }
    let mut bindings = BTreeMap::new();
    for (pattern, arg) in pattern.iter().zip(args) {
        match pattern {
            FactPatternArg::Literal(value) => {
                if value != arg {
                    return None;
                }
            }
            FactPatternArg::Capture(name) => {
                if bindings
                    .insert(name.as_str(), arg.as_str())
                    .is_some_and(|previous| previous != arg)
                {
                    return None;
                }
            }
        }
    }
    Some(bindings)
}

fn fact_arg<'a>(arg: &'a FactPatternArg, bindings: &BTreeMap<&str, &'a str>) -> Option<&'a str> {
    match arg {
        FactPatternArg::Literal(value) => Some(value),
        FactPatternArg::Capture(name) => bindings.get(name.as_str()).copied(),
    }
}
