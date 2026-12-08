#![blaze::sans_io]

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use blaze_script::json;

use super::{
    board::{Board, PeerMessageKind, matches_forbid},
    lang::{Action, Condition, Engine, FactAction, FactPatternArg, NodeSpec, Resource, SwarmPlan},
};

const TAIL_LINES: usize = 120;
const EVENT_LIMIT: usize = 200;

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) enum Plant {
    #[default]
    None,
    IgnoreForbidConstraint,
    DropTimeLadderCheckpoint,
    SkipRaceLoserCancel,
    LeakLeaseOnAbort,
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
    CheckDoneWhen {
        node_id: String,
        predicate: String,
    },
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
    worktree: Option<String>,
    next_checkpoint: usize,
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
    pub(super) nodes: BTreeMap<String, NodeState>,
    pub(super) started_ms: Option<u64>,
    pub(super) now_ms: u64,
    pub(super) race_winners: Vec<Option<String>>,
    plant: Plant,
    node_indices: BTreeMap<String, usize>,
    dependents: BTreeMap<String, Vec<usize>>,
    ready: BTreeSet<usize>,
    completed: VecDeque<String>,
    events: VecDeque<LogEntry>,
    cpu_used: usize,
}

impl SwarmEngine {
    pub(super) fn new(plan: SwarmPlan) -> Self {
        Self::with_plant(plan, Plant::None)
    }

    pub(super) fn with_plant(plan: SwarmPlan, plant: Plant) -> Self {
        let mut dependents: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        let mut node_indices = BTreeMap::new();
        let mut nodes = BTreeMap::new();
        let mut ready = BTreeSet::new();
        for (index, node) in plan.nodes.iter().enumerate() {
            node_indices.insert(node.id.clone(), index);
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
                    worktree: node.auto_worktree.then(|| format!(".swarm/worktrees/{}", node.id)),
                    next_checkpoint: 0,
                    ladder_processed: false,
                },
            );
        }
        let race_winners = vec![None; plan.races.len()];
        Self {
            plan,
            board: Board::default(),
            nodes,
            started_ms: None,
            now_ms: 0,
            race_winners,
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
        json::object([
            ("name", json::text(&self.plan.name)),
            ("now_ms", json::of(&self.now_ms)),
            ("started_ms", json::of(&self.started_ms)),
            ("elapsed_ms", json::of(&self.elapsed_ms())),
            ("budget_wall_ms", json::of(&self.plan.budget_wall_ms)),
            ("budget_cpu", json::of(&self.plan.budget_cpu)),
            ("cpu_used", json::of(&self.cpu_used)),
            ("net_used", json::of(&net_used)),
            ("store_used", json::of(&store_used)),
            ("running", json::of(&running)),
            ("finished", json::of(&self.is_finished())),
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
        node.status = status;
        node.ended_ms = Some(self.now_ms);
        if status == NodeStatus::Succeeded {
            node.progress_pct = 100;
            self.board.post_message(self.now_ms, id, "board", PeerMessageKind::Done, reason);
        }
        if was_running {
            let index = self.node_indices[id];
            if self.plan.nodes[index].uses == Some(Resource::Cpu) {
                self.cpu_used -= 1;
            }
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
        }
        self.completed.push_back(id.to_owned());
        let level = if status == NodeStatus::Succeeded { "info" } else { "warning" };
        self.log(level, format!("{id} {} · {reason}", status.as_str()), directives);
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
        for index in std::mem::take(&mut self.ready) {
            let spec = &self.plan.nodes[index];
            let Some(node) =
                self.nodes.get_mut(&spec.id).filter(|node| node.status == NodeStatus::Pending)
            else {
                continue;
            };
            let cpu = spec.uses == Some(Resource::Cpu);
            let patterns: Vec<&str> = spec.write_patterns().collect();
            if (cpu && self.cpu_used >= self.plan.budget_cpu)
                || !self.board.can_acquire_leases(&spec.id, &patterns, spec.auto_worktree)
            {
                self.ready.insert(index);
                continue;
            }
            if self.plant != Plant::IgnoreForbidConstraint
                && let Some(rule) = self.board.matching_forbid(spec)
            {
                let reason = format!("Forbidden by {}: {}", rule.author, rule.reason);
                let id = spec.id.clone();
                self.finish(&id, NodeStatus::Forbidden, &reason, false, directives);
                continue;
            }
            let worktree = node.worktree.clone();
            let leases =
                match self.board.acquire_leases(self.now_ms, &spec.id, &patterns, worktree.clone())
                {
                    Ok(leases) => leases.into_iter().map(|lease| lease.pattern).collect(),
                    Err(reason) => {
                        let id = spec.id.clone();
                        self.finish(&id, NodeStatus::Failed, &reason, false, directives);
                        continue;
                    }
                };
            node.status = NodeStatus::Running;
            node.started_ms = Some(self.now_ms);
            node.stage = "planning".to_owned();
            self.cpu_used += usize::from(cpu);
            let payload = if matches!(spec.engine, Engine::Shell | Engine::Neon) {
                spec.cmd.as_ref().or(spec.prompt.as_ref())
            } else {
                spec.prompt.as_ref().or(spec.cmd.as_ref())
            };
            directives.push(Directive::LaunchNode {
                node_id: spec.id.clone(),
                engine: spec.engine,
                model: node.model.clone(),
                payload: payload.cloned().unwrap_or_default(),
                worktree,
                leases,
            });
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
                if poll_done && let Some(predicate) = &spec.done_when {
                    directives.push(Directive::CheckDoneWhen {
                        node_id: id,
                        predicate: predicate.clone(),
                    });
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
        json::object([
            ("id", json::text(&spec.id)),
            ("engine", json::text(spec.engine.as_str())),
            ("status", json::text(self.status.as_str())),
            ("started_ms", json::of(&self.started_ms)),
            ("ended_ms", json::of(&self.ended_ms)),
            ("progress_pct", json::of(&self.progress_pct)),
            ("rate", json::of(&self.rate)),
            ("stage", json::text(&self.stage)),
            ("model", json::text(&self.model)),
            ("model_ladder", model_ladder),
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
