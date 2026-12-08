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

use blaze_script::json::{self, Put as _, Value};

use super::{
    lang::{Engine, PlanNotice, SwarmPlan, ValidationError, parse_and_validate},
    sched::{Directive, Event, NodeStatus, SwarmEngine},
};

pub(super) const TICK: Duration = Duration::from_millis(250);
const DEMO_STEP_MS: u64 = 15_000;

#[derive(Clone)]
pub(super) struct RuntimeHandle(Arc<Mutex<LiveSession>>);

struct LiveSession {
    engine: SwarmEngine,
    source: String,
    demo: bool,
    running: bool,
    clock: Instant,
    now_ms: u64,
    generation: u64,
    children: BTreeMap<String, Worker>,
    directories: BTreeMap<String, PathBuf>,
    subscribers: Vec<mpsc::SyncSender<String>>,
    logs: VecDeque<Value>,
}

impl RuntimeHandle {
    pub(super) fn new(source: &str, plan: SwarmPlan, demo: bool, running: bool) -> Self {
        let mut session = LiveSession {
            engine: SwarmEngine::new(plan),
            source: source.to_owned(),
            demo,
            running: false,
            clock: Instant::now(),
            now_ms: 0,
            generation: 0,
            children: BTreeMap::new(),
            directories: BTreeMap::new(),
            subscribers: Vec::new(),
            logs: VecDeque::new(),
        };
        if running {
            session.start();
        }
        Self(Arc::new(Mutex::new(session)))
    }

    fn lock(&self) -> MutexGuard<'_, LiveSession> {
        self.0.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    pub(super) fn state(&self) -> Value {
        self.lock().snapshot()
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
        let (sender, receiver) = mpsc::sync_channel(2);
        if sender.try_send(json::to_string(&session.snapshot())).is_ok() {
            session.subscribers.push(sender);
        }
        receiver
    }

    pub(super) fn tick(&self) -> bool {
        let mut session = self.lock();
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
        self.engine = SwarmEngine::new(plan);
        self.source = source;
        self.demo = demo;
        self.running = false;
        self.now_ms = 0;
        self.generation += 1;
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

    fn snapshot(&self) -> Value {
        let mut state = self.engine.snapshot();
        if let Some(fields) = state.as_map_mut() {
            drop(fields.put("demo", Value::Bool(self.demo)));
            drop(fields.put("source", json::text(&self.source)));
            drop(fields.put("running", Value::Bool(self.running && !self.engine.is_finished())));
            drop(fields.put("logs", json::list(self.logs.iter().cloned())));
        }
        state
    }

    fn publish(&mut self) {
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
            for directive in self.engine.step(self.now_ms, event) {
                if let Err((node_id, failure)) = self.apply(directive) {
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

    fn apply(&mut self, directive: Directive) -> Result<(), (String, io::Error)> {
        if let Directive::LogEvent { ts_ms, level, message } = directive {
            self.log(ts_ms, level, &message);
            return Ok(());
        }
        if self.demo {
            if let Directive::SampleProfile { node_id } = directive {
                self.log(self.now_ms, "info", &format!("{node_id}: demo profile sampled"));
            }
            return Ok(());
        }
        match directive {
            Directive::LaunchNode { node_id, engine, model, payload, worktree, leases: _ } => {
                self.launch(&node_id, engine, &model, payload, worktree.as_deref())
                    .map_err(|error| (node_id, error))
            }
            Directive::CancelNode { node_id, reason } => {
                drop(self.children.remove(&node_id));
                self.log(self.now_ms, "info", &format!("{node_id}: {reason}"));
                Ok(())
            }
            Directive::SteerNode { node_id, message } => {
                if let Err(error) = self.steer(&node_id, &message) {
                    self.log(self.now_ms, "error", &format!("{node_id}: write inbox: {error}"));
                }
                Ok(())
            }
            Directive::EscalateNode { node_id, new_model } => {
                if let Some(worker) = self.children.remove(&node_id) {
                    let result = worker.escalate(&new_model);
                    match result {
                        Ok(worker) => { self.children.insert(node_id, worker); }
                        Err(error) => return Err((node_id, error)),
                    }
                }
                Ok(())
            }
            Directive::SampleProfile { node_id } => {
                let path = self.directory(&node_id).join(".blaze/profile.txt");
                match profile_sample(&path) {
                    Ok(sample) => {
                        self.log(self.now_ms, "info", &format!("{node_id}: {sample}"));
                    }
                    Err(error) => {
                        self.log(self.now_ms, "warn", &format!("{node_id}: {}: {error}", path.display()));
                    }
                }
                Ok(())
            }
            Directive::CheckDoneWhen { node_id, predicate } => {
                if let Some(worker) = self.children.get_mut(&node_id) {
                    worker.request_check(&predicate).map_err(|error| (node_id, error))?;
                }
                Ok(())
            }
            Directive::LogEvent { .. } => Ok(()),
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
