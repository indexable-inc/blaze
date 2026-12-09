use std::{
    collections::{BTreeMap, VecDeque},
    fs::{self, File, OpenOptions},
    io::{self, BufRead, BufReader, Read, Write},
    os::unix::process::CommandExt as _,
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    sync::{Arc, Mutex, MutexGuard, mpsc},
    thread,
    time::{Duration, Instant},
};

use blaze_paths::checkout;
use blaze_script::json::{self, Put as _, Value};

use super::{
    causal::{
        AbCausalReport, AbPairSample, IntermediateMetrics, KpiMetric, KpiSample, PairOrder,
        analyze_interleaved_ab, bocpd_detect, interleaved_schedule,
    },
    decision::{
        DEFAULT_AMDAHL_P_PAR, HistoryStore, ProbeSource, ProbeSpec, amdahl_time_s,
        detect_speedup_opportunity, finite_or,
    },
    lang::{Engine, PlanNotice, SwarmPlan, ValidationError, parse_and_validate},
    sched::{Directive, Event, NodeStatus, SwarmEngine},
    store::{
        FleetLease, RunStore, RunSummary, append_history_forbid, append_history_record,
        default_repo_kpis_path, default_repo_machines_path, default_repo_priors_path, list_runs,
        load_history, load_kpis, load_machines, read_fleet_leases, update_fleet_lease,
    },
};

pub(super) const TICK: Duration = Duration::from_millis(250);
const DEMO_STEP_MS: u64 = 15_000;
const EXTERNAL_REFRESH_INTERVAL: Duration = Duration::from_secs(1);

#[derive(Clone)]
pub(super) struct RuntimeHandle(Arc<Mutex<LiveSession>>);

struct LiveSession {
    engine: SwarmEngine,
    source: String,
    demo: bool,
    running: bool,
    clock: Instant,
    last_refresh: Instant,
    now_ms: u64,
    generation: u64,
    children: BTreeMap<String, Worker>,
    directories: BTreeMap<String, PathBuf>,
    subscribers: Vec<mpsc::SyncSender<String>>,
    logs: VecDeque<Value>,
    run_store: Option<RunStore>,
    history_base_dir: Option<PathBuf>,
    ui_url: Option<String>,
    kpis: Vec<KpiSample>,
    latest_ab: Option<AbCausalReport>,
    demo_probe_counters: BTreeMap<String, f64>,
}

impl RuntimeHandle {
    pub(super) fn new(source: &str, plan: SwarmPlan, demo: bool, running: bool) -> Self {
        let priors_path = default_repo_priors_path();
        let kpis_path = default_repo_kpis_path();
        let history = load_history(Path::new("/nonexistent"), priors_path.exists().then_some(priors_path.as_path()));
        let kpis = load_kpis(Path::new("/nonexistent"), kpis_path.exists().then_some(kpis_path.as_path()));
        Self::build(source, plan, demo, running, history, None, None, kpis)
    }

    pub(super) fn new_dashboard(
        source: &str,
        plan: SwarmPlan,
        demo: bool,
        base_dir: PathBuf,
    ) -> Self {
        let priors_path = default_repo_priors_path();
        let kpis_path = default_repo_kpis_path();
        let history = load_history(&base_dir, priors_path.exists().then_some(priors_path.as_path()));
        let kpis = load_kpis(&base_dir, kpis_path.exists().then_some(kpis_path.as_path()));
        Self::build(source, plan, demo, demo, history, None, Some(base_dir), kpis)
    }

    pub(super) fn new_persistent(
        source: &str,
        plan: SwarmPlan,
        demo: bool,
        running: bool,
        history: HistoryStore,
        run_store: RunStore,
        history_base_dir: PathBuf,
        kpis: Vec<KpiSample>,
    ) -> Self {
        Self::build(
            source,
            plan,
            demo,
            running,
            history,
            Some(run_store),
            Some(history_base_dir),
            kpis,
        )
    }

    fn build(
        source: &str,
        plan: SwarmPlan,
        demo: bool,
        running: bool,
        history: HistoryStore,
        run_store: Option<RunStore>,
        history_base_dir: Option<PathBuf>,
        kpis: Vec<KpiSample>,
    ) -> Self {
        let latest_ab = demo.then(demo_ab_report);
        let machines_path = default_repo_machines_path();
        let machines = load_machines(machines_path.exists().then_some(machines_path.as_path()));
        let mut engine = SwarmEngine::with_history(plan, history);
        engine.set_machines(machines);
        let mut session = LiveSession {
            engine,
            source: source.to_owned(),
            demo,
            running: false,
            clock: Instant::now(),
            last_refresh: Instant::now(),
            now_ms: 0,
            generation: 0,
            children: BTreeMap::new(),
            directories: BTreeMap::new(),
            subscribers: Vec::new(),
            logs: VecDeque::new(),
            run_store,
            history_base_dir,
            ui_url: None,
            kpis,
            latest_ab,
            demo_probe_counters: BTreeMap::new(),
        };
        if running {
            session.start();
        }
        session.persist_state();
        Self(Arc::new(Mutex::new(session)))
    }

    pub(super) fn set_ui_url(&self, url: String) {
        let mut session = self.lock();
        session.ui_url = Some(url);
        session.persist_state();
    }

    fn lock(&self) -> MutexGuard<'_, LiveSession> {
        self.0.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    pub(super) fn state(&self) -> Value {
        let mut session = self.lock();
        session.refresh_external_state_if_stale();
        session.snapshot()
    }

    pub(super) fn start(&self) {
        let mut session = self.lock();
        if !session.running {
            session.start();
            session.publish();
        }
    }

    pub(super) fn subscribe(&self) -> mpsc::Receiver<String> {
        let mut session = self.lock();
        session.refresh_external_state_if_stale();
        let (sender, receiver) = mpsc::sync_channel(2);
        if sender.try_send(json::to_string(&session.snapshot())).is_ok() {
            session.subscribers.push(sender);
        }
        receiver
    }

    pub(super) fn tick(&self) -> bool {
        let mut session = self.lock();
        session.refresh_external_state_if_stale();
        if session.running && !session.engine.is_finished() {
            let before = session.now_ms;
            session.update_clock(true);
            if session.demo {
                session.simulate(before);
            } else {
                session.poll_workers();
            }
            session.dispatch(Event::Tick);
        }
        session.publish();
        session.running && session.engine.is_finished()
    }

    pub(super) fn action(&self, path: &str, body: &Value) -> Result<Value, String> {
        let object = body.as_map().ok_or_else(|| "expected a JSON object".to_owned())?;
        let read = |key| body.get(key).and_then(Value::as_str)
            .ok_or_else(|| format!("{key} must be a string"));
        let fields: &[&str] = match path {
            "/api/validate" => &["source"],
            "/api/plan" | "/api/run" => &["source", "demo"],
            "/api/restart" => &[],
            "/api/steer" => &["node_id", "message"],
            "/api/escalate" => &["node_id"],
            "/api/pivot" => &["from_node", "to_node"],
            "/api/kill" => &["node_id", "reason"],
            "/api/forbid" => &["key", "mode", "reason"],
            _ => return Err(format!("unknown endpoint {path}")),
        };
        for (key, _) in object.iter() {
            if !fields.contains(&key) {
                return Err(format!("unknown field {key}"));
            }
        }
        if path == "/api/validate" {
            return Ok(validation_report(&parse_and_validate(read("source")?)));
        }

        let mut session = self.lock();
        if matches!(path, "/api/plan" | "/api/run" | "/api/restart") {
            let source = if body.get("source").is_some() {
                read("source")?.to_owned()
            } else {
                session.source.clone()
            };
            let demo = match body.get("demo") {
                None => session.demo,
                Some(Value::Bool(demo)) => *demo,
                Some(_) => return Err("demo must be a boolean".to_owned()),
            };
            let parsed = parse_and_validate(&source);
            let report = validation_report(&parsed);
            if let Ok(plan) = parsed {
                session.replace(source, plan, demo);
                if path != "/api/plan" {
                    session.start();
                }
                session.publish();
            }
            return Ok(report);
        }

        let node = |field| {
            let id = read(field)?;
            if session.engine.nodes.contains_key(id) {
                Ok(id.to_owned())
            } else {
                Err(format!("unknown node {id}"))
            }
        };
        let event = match path {
            "/api/steer" => Event::HumanSteer {
                node_id: node("node_id")?,
                message: read("message")?.to_owned(),
            },
            "/api/escalate" => Event::HumanEscalate { node_id: node("node_id")? },
            "/api/pivot" => Event::HumanPivot {
                from_node: node("from_node")?,
                to_node: node("to_node")?,
            },
            "/api/kill" => Event::HumanKill {
                node_id: node("node_id")?,
                reason: read("reason")?.to_owned(),
            },
            "/api/forbid" => {
                let key = read("key")?.trim();
                if key.is_empty() {
                    return Err("key must not be empty".to_owned());
                }
                Event::HumanForbid {
                    key: key.to_owned(),
                    mode: read("mode")?.to_owned(),
                    reason: read("reason")?.to_owned(),
                }
            }
            _ => return Err(format!("unknown endpoint {path}")),
        };
        session.update_clock(false);
        session.dispatch(event);
        session.publish();
        Ok(session.snapshot())
    }
}

pub(super) fn validation_report(result: &Result<SwarmPlan, Vec<ValidationError>>) -> Value {
    let errors = result.as_ref().err().into_iter().flatten().map(|error| {
        json::object([
            ("kind", json::text(&format!("{:?}", error.kind))),
            ("line", json::of(&error.line)),
            ("message", json::text(&error.message)),
        ])
    });
    let notices = result.as_ref().ok().into_iter().flat_map(|plan| &plan.notices).map(|notice| {
        let kind = match notice {
            PlanNotice::AutoWorktree(..) => "AutoWorktree",
            PlanNotice::SerializedLease(..) => "SerializedLease",
        };
        json::object([
            ("kind", json::text(kind)),
            ("message", json::text(&notice.to_string())),
        ])
    });
    json::object([
        ("ok", Value::Bool(result.is_ok())),
        ("errors", json::list(errors)),
        ("notices", json::list(notices)),
    ])
}

impl LiveSession {
    fn start(&mut self) {
        self.running = true;
        self.clock = Instant::now();
        self.dispatch(Event::Start);
    }

    fn replace(&mut self, source: String, plan: SwarmPlan, demo: bool) {
        self.children.clear();
        self.directories.clear();
        self.logs.clear();
        self.demo_probe_counters.clear();
        let history = self.engine.history.clone();
        let machines = self.engine.machines.clone();
        self.engine = SwarmEngine::with_history(plan, history);
        self.engine.set_machines(machines);
        self.source = source;
        self.demo = demo;
        self.running = false;
        self.now_ms = 0;
        self.generation += 1;
        if demo && self.latest_ab.is_none() {
            self.latest_ab = Some(demo_ab_report());
        }
    }

    fn update_clock(&mut self, advance_demo: bool) {
        if !self.running || self.engine.is_finished() {
            return;
        }
        if self.demo {
            if advance_demo {
                self.now_ms = self.now_ms.saturating_add(DEMO_STEP_MS);
            }
        } else {
            self.now_ms = u64::try_from(self.clock.elapsed().as_millis()).unwrap_or(u64::MAX);
        }
    }

    fn refresh_external_state_if_stale(&mut self) {
        let Some(base_dir) = self.history_base_dir.clone() else {
            return;
        };
        if self.last_refresh.elapsed() < EXTERNAL_REFRESH_INTERVAL {
            return;
        }
        self.last_refresh = Instant::now();
        let priors_path = default_repo_priors_path();
        let kpis_path = default_repo_kpis_path();
        let machines_path = default_repo_machines_path();
        let history = load_history(&base_dir, priors_path.exists().then_some(priors_path.as_path()));
        for (tool, mode, reason) in history.forbidden_arms() {
            let exists = self
                .engine
                .board
                .forbids
                .iter()
                .any(|rule| rule.key == tool && rule.mode == mode);
            if !exists {
                self.engine.board.add_forbid(self.now_ms, "history_bandit", &tool, &mode, &reason);
            }
        }
        self.engine.history = history;
        self.kpis = load_kpis(&base_dir, kpis_path.exists().then_some(kpis_path.as_path()));
        let machines = load_machines(machines_path.exists().then_some(machines_path.as_path()));
        self.engine.set_machines(machines);
    }

    fn snapshot(&self) -> Value {
        let mut state = self.engine.snapshot();
        if let Some(fields) = state.as_map_mut() {
            drop(fields.put("demo", Value::Bool(self.demo)));
            drop(fields.put("source", json::text(&self.source)));
            drop(fields.put("active", Value::Bool(self.running && !self.engine.is_finished())));
            drop(fields.put("server_pid", json::of(&std::process::id())));
            drop(fields.put("logs", json::list(self.logs.iter().cloned())));
            if let Some(store) = &self.run_store {
                drop(fields.put("run_id", json::text(store.run_id())));
            }
            if let Some(url) = &self.ui_url {
                drop(fields.put("ui_url", json::text(url)));
            }
            let worker_pids: Vec<u64> = self
                .children
                .values()
                .filter_map(|w| w.process.as_ref().map(|p| u64::from(p.0.id())))
                .collect();
            drop(fields.put("worker_pids", json::of(&worker_pids)));
            let series: Vec<(String, f64)> = self
                .kpis
                .iter()
                .map(|s| (s.revision_id.clone(), s.warm_ms))
                .collect();
            let bocpd = bocpd_detect(&series, KpiMetric::WarmMs);
            drop(fields.put("kpis", json::list(self.kpis.iter().map(KpiSample::snapshot))));
            drop(fields.put("bocpd", bocpd.snapshot()));
            drop(fields.put(
                "latest_ab",
                self.latest_ab.as_ref().map_or(Value::Null, AbCausalReport::snapshot),
            ));

            let baselines = self.engine.history.calibrated_baselines();
            let priors_json = baselines.iter().map(|b| {
                json::object([
                    ("job_key", json::text(&b.job_key)),
                    ("expected_s", json::of(&finite_or(b.expected_s, 0.0))),
                    ("sigma", json::of(&finite_or(b.sigma, 0.3))),
                    ("p_hang", json::of(&finite_or(b.p_hang, 0.05))),
                    ("p_par", json::of(&finite_or(b.p_par, DEFAULT_AMDAHL_P_PAR))),
                    ("samples", json::of(&b.samples)),
                    ("pass_rate", json::of(&finite_or(b.pass_rate, 0.5))),
                    ("note", json::text(&b.note)),
                ])
            });
            drop(fields.put("priors", json::list(priors_json)));

            let recent_runs: Vec<RunSummary> =
                self.history_base_dir.as_deref().map_or_else(Vec::new, list_runs);
            let fleet_leases: Vec<FleetLease> =
                self.history_base_dir.as_deref().map_or_else(Vec::new, read_fleet_leases);
            drop(fields.put("recent_runs", json::list(recent_runs.iter().map(RunSummary::snapshot))));
            drop(fields.put("fleet_leases", json::list(fleet_leases.iter().map(FleetLease::snapshot))));

            let primary = self.engine.machines.first();
            let local_machine = primary.map_or("local-mac", |m| m.machine_id.as_str());
            let local_cores = primary.map_or(16, |m| m.cores.max(1));
            let local_speed = primary.map_or(1.0, |m| m.speed_factor.max(0.1));
            let mut combined_alerts = self.engine.speedup_alerts.clone();
            let mut amdahl_rows = Vec::with_capacity(baselines.len());
            for prior in &baselines {
                let t_2c_s = amdahl_time_s(prior.expected_s, prior.p_par, 2);
                let t_local_s =
                    amdahl_time_s(prior.expected_s, prior.p_par, local_cores) / local_speed;
                let mut best_machine = local_machine;
                let mut best_cores = local_cores;
                let mut t_best_s = t_local_s;
                for m in &self.engine.machines {
                    let t_m = amdahl_time_s(prior.expected_s, prior.p_par, m.cores.max(1))
                        / m.speed_factor.max(0.1);
                    if t_m < t_best_s {
                        t_best_s = t_m;
                        best_machine = m.machine_id.as_str();
                        best_cores = m.cores;
                    }
                }
                let speedup_ratio = if t_best_s > 1e-6 { t_2c_s / t_best_s } else { 1.0 };
                let opp = detect_speedup_opportunity(
                    &prior.job_key,
                    prior.expected_s,
                    prior.p_par,
                    2,
                    &self.engine.machines,
                );
                let recommendation = opp.as_ref().map(|o| o.recommendation.clone());
                if let Some(opp) = opp
                    && !combined_alerts.iter().any(|existing| existing.job == opp.job)
                {
                    combined_alerts.push(opp);
                }
                amdahl_rows.push(json::object([
                    ("job_key", json::text(&prior.job_key)),
                    ("p_par", json::of(&finite_or(prior.p_par, DEFAULT_AMDAHL_P_PAR))),
                    ("expected_s", json::of(&finite_or(prior.expected_s, 0.0))),
                    ("t_2c_s", json::of(&finite_or(t_2c_s, 0.0))),
                    ("t_local_s", json::of(&finite_or(t_local_s, 0.0))),
                    ("local_machine", json::text(local_machine)),
                    ("local_cores", json::of(&local_cores)),
                    ("t_best_s", json::of(&finite_or(t_best_s, 0.0))),
                    ("best_machine", json::text(best_machine)),
                    ("best_cores", json::of(&best_cores)),
                    ("speedup_ratio", json::of(&finite_or(speedup_ratio, 1.0))),
                    ("alert", Value::Bool(speedup_ratio > 1.5)),
                    ("recommendation", json::of(&recommendation)),
                ]));
            }
            drop(fields.put("amdahl_scaling", json::list(amdahl_rows)));
            drop(fields.put(
                "speedup_alerts",
                json::list(combined_alerts.iter().map(|a| a.snapshot())),
            ));
        }
        state
    }

    fn persist_state(&self) {
        if let Some(store) = &self.run_store {
            drop(store.write_state(&self.snapshot()));
            if let Some(dir) = &self.history_base_dir {
                let cores = if self.engine.is_finished() { 0 } else { self.engine.cpu_used() };
                drop(update_fleet_lease(dir, store.run_id(), "local-mac", cores));
            }
        }
    }

    fn publish(&mut self) {
        self.persist_state();
        if self.subscribers.is_empty() {
            return;
        }
        let snapshot = json::to_string(&self.snapshot());
        self.subscribers.retain(|subscriber| {
            !matches!(subscriber.try_send(snapshot.clone()), Err(mpsc::TrySendError::Disconnected(_)))
        });
    }

    fn log(&mut self, ts_ms: u64, level: &str, message: &str) {
        if self.logs.len() == 100 {
            self.logs.pop_front();
        }
        self.logs.push_back(json::object([
            ("ts_ms", json::of(&ts_ms)),
            ("level", json::text(level)),
            ("message", json::text(message)),
        ]));
    }

    fn dispatch(&mut self, event: Event) {
        let mut pending = VecDeque::from([event]);
        while let Some(event) = pending.pop_front() {
            if !self.demo
                && let Some(dir) = &self.history_base_dir
            {
                match &event {
                    Event::HumanForbid { key, mode, reason } => {
                        drop(append_history_forbid(dir, key, mode, reason));
                    }
                    Event::FactPosted { kind, args, summary, .. } if kind == "forbid" => {
                        if let Some(key) = args.first() {
                            let mode = args.get(1).map_or("*", String::as_str);
                            drop(append_history_forbid(dir, key, mode, summary));
                        }
                    }
                    Event::Start
                    | Event::Tick
                    | Event::NodeProgress { .. }
                    | Event::ProbeReading { .. }
                    | Event::NodeDoneCheck { .. }
                    | Event::NodeExited { .. }
                    | Event::FactPosted { .. }
                    | Event::HumanSteer { .. }
                    | Event::HumanEscalate { .. }
                    | Event::HumanPivot { .. }
                    | Event::HumanKill { .. } => {}
                }
            }
            for directive in self.engine.step(self.now_ms, event) {
                match self.apply(directive) {
                    Ok(Some(followup)) => pending.push_back(followup),
                    Ok(None) => {}
                    Err((node_id, failure)) => {
                        self.log(self.now_ms, "error", &format!("{node_id}: {failure}"));
                        pending.push_back(Event::NodeExited {
                            node_id,
                            exit_code: 1,
                            summary: failure.to_string(),
                        });
                    }
                }
            }
        }
    }

    fn apply(&mut self, directive: Directive) -> Result<Option<Event>, (String, io::Error)> {
        match directive {
            Directive::LogEvent { ts_ms, level, message } => {
                self.log(ts_ms, level, &message);
                Ok(None)
            }
            Directive::RecordRunEvent(event) => {
                if let Some(store) = &mut self.run_store {
                    drop(store.append_event(event));
                }
                Ok(None)
            }
            Directive::RecordHistory(record) => {
                if !self.demo
                    && let Some(dir) = &self.history_base_dir
                {
                    drop(append_history_record(dir, &record));
                }
                Ok(None)
            }
            Directive::RunProbe { node_id, probe } => {
                let metric = self.read_probe(&node_id, &probe);
                Ok(Some(Event::ProbeReading { node_id, metric }))
            }
            Directive::SampleProfile { node_id } => {
                if self.demo {
                    self.log(self.now_ms, "info", &format!("{node_id}: demo profile sampled"));
                    return Ok(None);
                }
                let path = self.directory(&node_id).join(checkout::PROFILE);
                match profile_sample(&path) {
                    Ok(sample) => {
                        self.log(self.now_ms, "info", &format!("{node_id}: {sample}"));
                    }
                    Err(error) => {
                        self.log(
                            self.now_ms,
                            "warn",
                            &format!("{node_id}: {}: {error}", path.display()),
                        );
                    }
                }
                Ok(None)
            }
            Directive::LaunchNode { node_id, engine, model, payload, worktree, leases: _ } => {
                if self.demo {
                    return Ok(None);
                }
                self.launch(&node_id, engine, &model, payload, worktree.as_deref())
                    .map_err(|error| (node_id, error))?;
                Ok(None)
            }
            Directive::CancelNode { node_id, reason } => {
                if self.demo {
                    return Ok(None);
                }
                drop(self.children.remove(&node_id));
                self.log(self.now_ms, "info", &format!("{node_id}: {reason}"));
                Ok(None)
            }
            Directive::SteerNode { node_id, message } => {
                if self.demo {
                    return Ok(None);
                }
                if let Err(error) = self.steer(&node_id, &message) {
                    self.log(self.now_ms, "error", &format!("{node_id}: write inbox: {error}"));
                }
                Ok(None)
            }
            Directive::EscalateNode { node_id, new_model } => {
                if self.demo {
                    return Ok(None);
                }
                if let Some(worker) = self.children.remove(&node_id) {
                    match worker.escalate(&new_model) {
                        Ok(worker) => {
                            self.children.insert(node_id, worker);
                        }
                        Err(error) => return Err((node_id, error)),
                    }
                }
                Ok(None)
            }
            Directive::CheckDoneWhen { node_id, predicate } => {
                if self.demo {
                    return Ok(None);
                }
                if let Some(worker) = self.children.get_mut(&node_id) {
                    worker.request_check(&predicate).map_err(|error| (node_id, error))?;
                }
                Ok(None)
            }
        }
    }

    fn read_probe(&mut self, node_id: &str, probe: &ProbeSpec) -> f64 {
        if self.demo {
            let entry = self.demo_probe_counters.entry(node_id.to_owned()).or_insert(0.0);
            *entry += 5.0;
            return *entry;
        }
        let dir = self.directory(node_id).to_path_buf();
        match &probe.source {
            ProbeSource::StdoutDelta => {
                self.children.get(node_id).map_or(0.0, |worker| worker.stdout_lines as f64)
            }
            ProbeSource::BlazeStart => file_progress_metric(&dir.join(checkout::START)),
            ProbeSource::BlazeProfile => file_progress_metric(&dir.join(checkout::PROFILE)),
            ProbeSource::File(rel) => file_progress_metric(&dir.join(rel)),
            ProbeSource::Cmd(cmd) => {
                match blaze_script::run_within(&["sh", "-c", cmd], &dir, Duration::from_secs(5)) {
                    Ok(Some(ran)) if ran.status == 0 => {
                        let text = ran.out();
                        text.split_whitespace()
                            .find_map(|tok| tok.parse::<f64>().ok().filter(|v| v.is_finite()))
                            .unwrap_or(ran.stdout.len() as f64)
                    }
                    _ => 0.0,
                }
            }
        }
    }

    fn launch(&mut self, node_id: &str, engine: Engine, model: &str, payload: String, worktree: Option<&str>) -> io::Result<()> {
        let directory = if worktree.is_some() && !self.directories.contains_key(node_id) {
            let parent = std::env::current_dir()?.join(".swarm/worktrees");
            fs::create_dir_all(&parent)?;
            let run = tempfile_directory(&parent, self.generation)?;
            let directory = run.join(node_id);
            let output = Command::new("git").args(["worktree", "add", "--detach"])
                .arg(&directory).arg("HEAD").output()?;
            if !output.status.success() {
                return Err(io::Error::other(format!("git worktree add: {}", String::from_utf8_lossy(&output.stderr))));
            }
            self.log(self.now_ms, "info", &format!("{node_id}: isolated checkout {}", directory.display()));
            self.directories.insert(node_id.to_owned(), directory.clone());
            directory
        } else {
            self.directory(node_id).to_path_buf()
        };
        let done_when = self.engine.plan.nodes.iter()
            .any(|node| node.id == node_id && node.done_when.is_some());
        let worker = Worker::launch(engine, model, payload, directory, node_id.to_owned(), done_when)?;
        self.children.insert(node_id.to_owned(), worker);
        Ok(())
    }

    fn directory(&self, node_id: &str) -> &Path {
        self.directories.get(node_id).map_or(Path::new("."), PathBuf::as_path)
    }

    fn steer(&self, node_id: &str, message: &str) -> io::Result<()> {
        let inbox = self.directory(node_id).join(".swarm/inbox");
        fs::create_dir_all(&inbox)?;
        let mut file = OpenOptions::new().create(true).append(true).open(inbox.join(format!("{node_id}.jsonl")))?;
        let value = json::object([
            ("ts_ms", json::of(&self.now_ms)),
            ("message", json::text(message)),
        ]);
        writeln!(file, "{}", json::to_string(&value))
    }

    fn poll_workers(&mut self) {
        let mut events = Vec::new();
        for (id, worker) in &mut self.children {
            let vars = self.engine.nodes.get(id);
            for output_line in worker.lines.try_iter().take(64) {
                worker.stdout_lines = worker.stdout_lines.saturating_add(1);
                events.push(Event::NodeProgress {
                    node_id: id.clone(),
                    progress_pct: vars.map_or(0, |node| node.progress_pct),
                    rate: vars.map_or(0.0, |node| node.rate),
                    stage: "running".to_owned(),
                    output_line: Some(output_line),
                });
            }
            match worker.poll() {
                Ok(Some(event)) => events.push(event),
                Ok(None) => {}
                Err(error) => events.push(Event::NodeExited {
                    node_id: id.clone(),
                    exit_code: 1,
                    summary: error.to_string(),
                }),
            }
        }
        for event in events {
            if let Event::NodeExited { node_id, .. } = &event {
                drop(self.children.remove(node_id));
            }
            self.dispatch(event);
        }
    }

    fn simulate(&mut self, before: u64) {
        let minute = 60_000;
        let crossed = |at| before < at * minute && self.now_ms >= at * minute;
        let at_five = crossed(5);
        let milestones = [
            (14, "fix_lir_a", true),
            (17, "fix_frontend", true),
            (22, "build_check", false),
            (24, "neon_bench", true),
        ];
        let completions: Vec<_> = milestones.into_iter().filter(|(at, _, _)| crossed(*at)).collect();
        let mut progress = Vec::new();
        for (id, node) in &self.engine.nodes {
            if node.status != NodeStatus::Running {
                continue;
            }
            let elapsed = self.now_ms.saturating_sub(node.started_ms.unwrap_or(self.now_ms));
            let stage = match elapsed / minute {
                0..=2 => "planning",
                3..=10 => "editing",
                _ => "verifying",
            };
            let rate = if id == "fix_frontend" && (8..=10).contains(&(elapsed / minute)) { 1.0 } else { 4.0 };
            let output_line = (elapsed % minute == 0).then(|| format!("{stage}: elapsed {}m", elapsed / minute));
            progress.push(Event::NodeProgress {
                node_id: id.clone(),
                progress_pct: u8::try_from((elapsed / 10_000).min(98)).unwrap_or(98),
                rate,
                stage: stage.to_owned(),
                output_line,
            });
        }
        for event in progress {
            self.dispatch(event);
        }
        if at_five && self.engine.nodes.contains_key("neon_bench") {
            self.dispatch(Event::FactPosted {
                author: "neon_bench".to_owned(),
                kind: "forbid".to_owned(),
                args: vec!["legacy_aot".to_owned(), "aot".to_owned()],
                summary: "Legacy AOT cannot meet the shipping budget".to_owned(),
            });
        }
        for (_, node_id, predicate) in completions {
            if predicate {
                self.dispatch(Event::NodeDoneCheck { node_id: node_id.to_owned(), passed: true });
            } else {
                self.dispatch(Event::NodeExited {
                    node_id: node_id.to_owned(),
                    exit_code: 0,
                    summary: "Demo build check passed".to_owned(),
                });
            }
        }
    }
}

fn tempfile_directory(parent: &Path, generation: u64) -> io::Result<PathBuf> {
    for serial in 0..10_000 {
        let path = parent.join(format!("{}-{generation}-{serial}", std::process::id()));
        match fs::create_dir(&path) {
            Ok(()) => return Ok(path),
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
            Err(error) => return Err(error),
        }
    }
    Err(io::Error::other("no available worktree directory"))
}

fn profile_sample(path: &Path) -> io::Result<String> {
    let mut buffer = String::new();
    File::open(path)?.take(2_048).read_to_string(&mut buffer)?;
    Ok(buffer)
}

struct Process(Child);

impl Process {
    fn spawn(command: &mut Command) -> io::Result<Self> {
        command.stdin(Stdio::null()).process_group(0).spawn().map(Self)
    }
}

impl Drop for Process {
    fn drop(&mut self) {
        let group = format!("-{}", self.0.id());
        let signal = |kind| Command::new("/bin/kill")
            .args([kind, "--", &group]).stdin(Stdio::null())
            .stdout(Stdio::null()).stderr(Stdio::null()).status();
        if signal("-TERM").is_ok_and(|status| status.success()) {
            // The leader may exit before its descendants. Check the group itself.
            for _ in 0..5 {
                drop(self.0.try_wait());
                if !signal("-0").is_ok_and(|status| status.success()) {
                    break;
                }
                thread::sleep(Duration::from_millis(20));
            }
            drop(signal("-KILL"));
        }
        if self.0.try_wait().is_ok_and(|status| status.is_none()) {
            drop(self.0.kill());
        }
        drop(self.0.wait());
    }
}

struct Worker {
    process: Option<Process>,
    predicate: Option<Process>,
    predicate_text: Option<String>,
    final_check: bool,
    engine: Engine,
    payload: String,
    directory: PathBuf,
    node_id: String,
    done_when: bool,
    stdout_lines: u64,
    lines: mpsc::Receiver<String>,
}

impl Worker {
    fn launch(engine: Engine, model: &str, payload: String, directory: PathBuf, node_id: String, done_when: bool) -> io::Result<Self> {
        let mut command = engine_command(engine, model, &payload);
        command.current_dir(&directory).stdout(Stdio::piped()).stderr(Stdio::piped())
            .env("SWARM_NODE_ID", &node_id)
            .env("SWARM_INBOX", format!(".swarm/inbox/{node_id}.jsonl"));
        let mut process = Process::spawn(&mut command)?;
        let (sender, lines) = mpsc::sync_channel(256);
        if let Some(stdout) = process.0.stdout.take() {
            read_output(stdout, sender.clone());
        }
        if let Some(stderr) = process.0.stderr.take() {
            read_output(stderr, sender);
        }
        Ok(Self {
            process: Some(process),
            predicate: None,
            predicate_text: None,
            final_check: false,
            engine,
            payload,
            directory,
            node_id,
            done_when,
            stdout_lines: 0,
            lines,
        })
    }

    fn escalate(mut self, new_model: &str) -> io::Result<Self> {
        if matches!(self.engine, Engine::Shell | Engine::Neon) || self.process.is_none() {
            return Ok(self);
        }
        drop(self.process.take());
        drop(self.predicate.take());
        let payload = format!("{}\n\nResume in the current checkout. Inspect existing changes and read $SWARM_INBOX for steering before continuing.", self.payload);
        Self::launch(self.engine, new_model, payload, self.directory, self.node_id, self.done_when)
    }

    fn request_check(&mut self, predicate: &str) -> io::Result<()> {
        if self.predicate_text.is_none() {
            self.predicate_text = Some(predicate.to_owned());
        }
        if self.predicate.is_none() {
            self.final_check = self.process.is_none();
            self.predicate = Some(Process::spawn(Command::new("sh").args(["-c", predicate])
                .current_dir(&self.directory).stdout(Stdio::null()).stderr(Stdio::null()))?);
        }
        Ok(())
    }

    fn poll(&mut self) -> io::Result<Option<Event>> {
        if let Some(process) = &mut self.process
            && let Some(status) = process.0.try_wait()?
        {
            drop(self.process.take());
            if !status.success() || !self.done_when {
                return Ok(Some(Event::NodeExited {
                    node_id: self.node_id.clone(),
                    exit_code: status.code().unwrap_or(1),
                    summary: format!("process exited with {status}"),
                }));
            }
        }
        if let Some(predicate) = &mut self.predicate
            && let Some(status) = predicate.0.try_wait()?
        {
            drop(self.predicate.take());
            if self.final_check && !status.success() {
                return Ok(Some(Event::NodeExited {
                    node_id: self.node_id.clone(),
                    exit_code: 0,
                    summary: "process exited before the done predicate passed".to_owned(),
                }));
            }
            return Ok(Some(Event::NodeDoneCheck { node_id: self.node_id.clone(), passed: status.success() }));
        }
        if self.process.is_none() && self.predicate.is_none()
            && let Some(predicate) = self.predicate_text.clone()
        {
            self.request_check(&predicate)?;
        }
        Ok(None)
    }
}

fn engine_command(engine: Engine, model: &str, payload: &str) -> Command {
    match engine {
        Engine::Shell | Engine::Neon => {
            let mut command = Command::new("sh");
            command.args(["-c", payload]);
            command
        }
        Engine::Codex => {
            let mut command = Command::new("bunx");
            let (base, effort) = model.split_once(':').map_or((model, None), |(base, effort)| (base, Some(effort)));
            command.args(["@openai/codex@latest", "--yolo", "-m", base]);
            if let Some(effort) = effort {
                let effort = if effort == "med" { "medium" } else { effort };
                command.args(["-c", &format!("model_reasoning_effort={effort}")]);
            }
            command.args(["--", payload]);
            command
        }
        Engine::Claude => {
            let mut command = Command::new("claude");
            command.args(["-p", "--model", model, "--", payload]);
            command
        }
        Engine::Gemini => {
            let mut command = Command::new("gemini");
            command.args(["-m", model, "-p", payload]);
            command
        }
    }
}

fn file_progress_metric(path: &Path) -> f64 {
    match fs::read(path) {
        Ok(bytes) => {
            let lines = bytes.iter().filter(|&&b| b == b'\n').count();
            (bytes.len() + lines * 16) as f64
        }
        Err(_) => 0.0,
    }
}

fn demo_ab_report() -> AbCausalReport {
    let pairs = [
        (PairOrder::AB, 142.0, 118.0, 18.0, 12.0, 1420.0, 1680.0),
        (PairOrder::BA, 140.0, 117.0, 18.0, 12.0, 1420.0, 1680.0),
        (PairOrder::AB, 145.0, 120.0, 19.0, 12.0, 1420.0, 1680.0),
        (PairOrder::BA, 141.0, 116.0, 18.0, 12.0, 1420.0, 1680.0),
        (PairOrder::AB, 143.0, 119.0, 18.0, 12.0, 1420.0, 1680.0),
        (PairOrder::BA, 139.0, 115.0, 17.0, 12.0, 1420.0, 1680.0),
    ];
    let samples: Vec<AbPairSample> = pairs
        .into_iter()
        .enumerate()
        .map(|(idx, (order, a, b, fa, fb, ia, ib))| AbPairSample {
            pair_index: idx,
            order,
            a_wall_ms: a,
            b_wall_ms: b,
            a_metrics: IntermediateMetrics { fsyncs: fa, inlines: ia, parallelism: 5.4, rss_mb: 112.0 },
            b_metrics: IntermediateMetrics { fsyncs: fb, inlines: ib, parallelism: 6.1, rss_mb: 109.0 },
        })
        .collect();
    analyze_interleaved_ab("v6-baseline", "v7-2ir", &samples)
}

/// Runs randomized interleaved A/B pairs (`A, B, B, A, ...`) with bounded per-trial timeout.
pub(super) fn run_interleaved_ab(
    rev_a: &str,
    rev_b: &str,
    pairs: usize,
    cmd_a: &str,
    cmd_b: &str,
    seed: u64,
) -> Result<AbCausalReport, String> {
    if pairs == 0 {
        return Err(String::from("--pairs must be at least 1"));
    }
    let schedule = interleaved_schedule(pairs, seed);
    let mut samples = Vec::with_capacity(pairs);
    for (idx, order) in schedule.into_iter().enumerate() {
        let (a_wall_ms, a_metrics, b_wall_ms, b_metrics) = match order {
            PairOrder::AB => {
                let (aw, am) = run_ab_trial(rev_a, "A", cmd_a)?;
                let (bw, bm) = run_ab_trial(rev_b, "B", cmd_b)?;
                (aw, am, bw, bm)
            }
            PairOrder::BA => {
                let (bw, bm) = run_ab_trial(rev_b, "B", cmd_b)?;
                let (aw, am) = run_ab_trial(rev_a, "A", cmd_a)?;
                (aw, am, bw, bm)
            }
        };
        samples.push(AbPairSample {
            pair_index: idx,
            order,
            a_wall_ms,
            b_wall_ms,
            a_metrics,
            b_metrics,
        });
    }
    Ok(analyze_interleaved_ab(rev_a, rev_b, &samples))
}

const AB_TRIAL_TIMEOUT: Duration = Duration::from_secs(120);

fn run_ab_trial(rev: &str, arm: &str, cmd: &str) -> Result<(f64, IntermediateMetrics), String> {
    let start = Instant::now();
    let mut command = Command::new("sh");
    command
        .args(["-c", cmd])
        .env("ORC_REV", rev)
        .env("ORC_ARM", arm)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut process =
        Process::spawn(&mut command).map_err(|err| format!("ab trial {arm} ({rev}): {err}"))?;
    let stdout_pipe = process.0.stdout.take();
    let stderr_pipe = process.0.stderr.take();
    let drain = |pipe: Option<std::process::ChildStdout>| {
        thread::spawn(move || -> io::Result<Vec<u8>> {
            let mut buf = Vec::new();
            if let Some(mut p) = pipe {
                p.read_to_end(&mut buf)?;
            }
            Ok(buf)
        })
    };
    let drain_err = |pipe: Option<std::process::ChildStderr>| {
        thread::spawn(move || -> io::Result<Vec<u8>> {
            let mut buf = Vec::new();
            if let Some(mut p) = pipe {
                p.read_to_end(&mut buf)?;
            }
            Ok(buf)
        })
    };
    let out_handle = drain(stdout_pipe);
    let err_handle = drain_err(stderr_pipe);
    let deadline = start + AB_TRIAL_TIMEOUT;
    let status = loop {
        match process.0.try_wait().map_err(|err| format!("wait ab trial {arm} ({rev}): {err}"))? {
            Some(status) => break status,
            None if Instant::now() >= deadline => {
                drop(process);
                return Err(format!(
                    "ab trial {arm} ({rev}) timed out after {}s",
                    AB_TRIAL_TIMEOUT.as_secs()
                ));
            }
            None => thread::sleep(Duration::from_millis(10)),
        }
    };
    let wall_ms = start.elapsed().as_secs_f64() * 1000.0;
    let stdout = out_handle
        .join()
        .map_err(|_| format!("ab trial {arm} ({rev}): stdout reader panicked"))?
        .map_err(|err| format!("ab trial {arm} ({rev}): read stdout: {err}"))?;
    let stderr = err_handle
        .join()
        .map_err(|_| format!("ab trial {arm} ({rev}): stderr reader panicked"))?
        .map_err(|err| format!("ab trial {arm} ({rev}): read stderr: {err}"))?;
    if !status.success() {
        return Err(format!(
            "ab trial {arm} ({rev}) exited {status}: {}",
            String::from_utf8_lossy(&stderr).trim()
        ));
    }
    let metrics = parse_intermediate_metrics(&String::from_utf8_lossy(&stdout));
    Ok((wall_ms, metrics))
}

fn parse_intermediate_metrics(stdout: &str) -> IntermediateMetrics {
    let mut metrics = IntermediateMetrics::default();
    for line in stdout.lines() {
        let Some(rest) = line.trim().strip_prefix("ORC_KPI:") else {
            continue;
        };
        for pair in rest.split_whitespace() {
            if let Some((k, v)) = pair.split_once('=')
                && let Ok(num) = v.parse::<f64>()
                && num.is_finite()
            {
                match k {
                    "fsyncs" => metrics.fsyncs = num,
                    "inlines" => metrics.inlines = num,
                    "parallelism" => metrics.parallelism = num,
                    "rss_mb" => metrics.rss_mb = num,
                    _ => {}
                }
            }
        }
    }
    metrics
}

fn read_output(pipe: impl Read + Send + 'static, sender: mpsc::SyncSender<String>) {
    thread::spawn(move || {
        let mut input = BufReader::new(pipe);
        loop {
            let mut bytes = Vec::new();
            match input.by_ref().take(8_192).read_until(b'\n', &mut bytes) {
                Ok(0) | Err(_) => break,
                Ok(_) => {
                    let line = String::from_utf8_lossy(&bytes).trim_end().to_owned();
                    if sender.send(line).is_err() {
                        break;
                    }
                }
            }
        }
    });
}
