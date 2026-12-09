//! Reactive multi-agent orchestration (`.orc`), causal decision & KPI engine,
//! stateful turn-by-turn Bash subscriptions, and live control plane for Blaze.

#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

#[path = "swarm/board.rs"]
mod board;
#[path = "swarm/causal.rs"]
mod causal;
#[path = "swarm/decision.rs"]
mod decision;
#[path = "swarm/exec.rs"]
mod exec;
#[path = "swarm/lang.rs"]
mod lang;
#[path = "swarm/sched.rs"]
mod sched;
#[path = "swarm/store.rs"]
mod store;
#[path = "swarm/ui.rs"]
mod ui;
#[cfg(test)]
#[path = "swarm/tests.rs"]
mod tests;

use std::{
    env, fs,
    io::{self, Write as _},
    os::unix::process::CommandExt as _,
    path::PathBuf,
    process::{Command, ExitCode, Stdio},
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
    thread,
    time::{Duration, Instant},
};

use blaze_script::{
    input::{self, Fields, Input, InputError},
    json::{self, Value},
};

use self::{
    causal::{KpiConfounders, KpiMetric, KpiSample, bocpd_detect, stratify_and_compare},
    exec::{RuntimeHandle, TICK, run_interleaved_ab, validation_report},
    lang::parse_and_validate,
    store::{
        RunStore, abort_run, append_kpi_sample, dashboard_ready_path, default_repo_kpis_path,
        default_repo_priors_path, export_baselines_tab, format_ab_tab, format_calibration_json,
        format_calibration_tab, format_handle_tab, format_kpi_report_tab, format_open_json,
        format_open_tab, format_status_tab, format_updates_json, format_updates_tab,
        generate_run_id, load_history, load_kpis, now_epoch_s, orc_dir, pid_alive, read_pid,
        read_state, read_updates, validate_safe_id, write_dashboard_pid, write_ready_file,
    },
    ui::{
        DEFAULT_PORT, DashboardProbe, HostOs, browser_open_command, dashboard_html, dashboard_url,
        open_in_browser, probe_dashboard,
    },
};

const EXAMPLE_FILE: &str = "examples/ship_2ir.orc";
const EXAMPLE: &str = include_str!("../../../examples/ship_2ir.orc");
const HELP: &str = r#"Usage: blaze run -q -p scripts --bin swarm -- <command>

  validate <file.orc>
  open [--port <port>] [--no-browser] [--demo] [--fg] [--json] [file.orc]
  run <file.orc> [--port <port>] [--no-ui]
  start <file.orc> [--bg] [--demo] [--port <port>] [--no-ui]
  updates <run_id> [--sub <subscriber_id>] [--since <cursor>] [--json]
  subscribe <run_id> [--sub <subscriber_id>] [--interval <ms>] [--json]
  status <run_id> [--json]
  abort <run_id>
  calibrate [--export <path>] [--json]
  kpi record --rev <id> --crate <name> [metrics & confounders]
  kpi report [--crate <name>] [--metric <name>] [--rev-a <A> --rev-b <B>] [--json]
  ab --rev-a <A> --rev-b <B> --pairs <N> --cmd <shell> [--cmd-b <shell>] [--seed <u64>] [--json]
  ui [--demo] [--port <port>] [file.orc]
  --demo [--port <port>]
  selftest
  -h, --help

The control plane listens on loopback, port 8787 by default. Port 0 picks a free port.
JSON input example: {"command":"validate","file":"examples/ship_2ir.orc"}
"#;

struct Validate {
    file: String,
}

impl Input for Validate {
    const FIELDS: &'static [&'static str] = &["command", "file"];

    fn parse(fields: &Fields<'_>) -> Result<Self, InputError> {
        fields.one_of("command", &["validate"], None)?;
        Ok(Self { file: fields.str("file", None)? })
    }
}

struct RunOptions<'a> {
    file: Option<&'a str>,
    demo: bool,
    port: Option<u16>,
    start: bool,
    bg: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct OpenOptions<'a> {
    file: Option<&'a str>,
    port: u16,
    no_browser: bool,
    demo: bool,
    foreground: bool,
    as_json: bool,
}

fn main() -> ExitCode {
    let args: Vec<_> = env::args().skip(1).collect();
    match entry(&args) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            drop(writeln!(io::stderr().lock(), "swarm: {error}"));
            ExitCode::FAILURE
        }
    }
}

fn entry(args: &[String]) -> Result<bool, String> {
    let Some((command, rest)) = args.split_first() else {
        output(HELP)?;
        return Ok(true);
    };
    match (command.as_str(), rest) {
        ("-h" | "--help", []) => {
            output(HELP)?;
            Ok(true)
        }
        ("validate", [file]) => validate(file),
        ("selftest", []) => selftest(),
        ("open", _) => open_command(&parse_open_options(rest)?),
        ("__dashboard", _) => dashboard_command(rest),
        ("run" | "ui" | "--demo", _) => run(&options(command, rest)?),
        ("start", _) => start_command(&options(command, rest)?),
        ("__daemon", _) => daemon_command(rest),
        ("updates", _) => updates_command(rest),
        ("subscribe", _) => subscribe_command(rest),
        ("status", _) => status_command(rest),
        ("abort", [run_id]) => {
            let base = orc_dir()?;
            output(&abort_run(&base, run_id)?)?;
            Ok(true)
        }
        ("calibrate", _) => calibrate_command(rest),
        ("kpi", _) => kpi_command(rest),
        ("ab", _) => ab_command(rest),
        (raw, []) if raw.trim_start().starts_with(['{', '[']) => {
            let value = input::read(raw).map_err(|error| error.0)?;
            let request = input::of::<Validate>(&value, "").map_err(|error| error.0)?;
            validate(&request.file)
        }
        _ => Err("invalid arguments; see --help".to_owned()),
    }
}

fn options<'a>(command: &str, rest: &'a [String]) -> Result<RunOptions<'a>, String> {
    let mut file = None;
    let mut demo = command == "--demo";
    let mut port = None;
    let mut no_ui = false;
    let mut bg = false;
    let mut args = rest.iter().map(String::as_str);
    while let Some(arg) = args.next() {
        match arg {
            "--port" if port.is_none() => {
                let raw = args.next().ok_or_else(|| "--port requires a number".to_owned())?;
                port = Some(raw.parse().map_err(|_| format!("invalid port {raw}"))?);
            }
            "--demo" if matches!(command, "ui" | "start") && !demo => demo = true,
            "--no-ui" if matches!(command, "run" | "start") && !no_ui => no_ui = true,
            "--bg" if command == "start" && !bg => bg = true,
            path if !path.starts_with('-') && file.is_none() && command != "--demo" => {
                file = Some(path)
            }
            other => return Err(format!("unexpected argument {other}")),
        }
    }
    if matches!(command, "run" | "start") && file.is_none() && !demo {
        return Err(format!("{command} requires a .orc file"));
    }
    if no_ui && port.is_some() {
        return Err("--port requires the control plane".to_owned());
    }
    let default_port = if command == "start" { 0 } else { DEFAULT_PORT };
    Ok(RunOptions {
        file,
        demo,
        port: (!no_ui).then_some(port.unwrap_or(default_port)),
        start: matches!(command, "run" | "start") || demo,
        bg,
    })
}

fn parse_open_options(rest: &[String]) -> Result<OpenOptions<'_>, String> {
    let mut file = None;
    let mut port = None;
    let mut no_browser = false;
    let mut demo = false;
    let mut foreground = false;
    let mut as_json = false;
    let mut args = rest.iter().map(String::as_str);
    while let Some(arg) = args.next() {
        match arg {
            "--port" if port.is_none() => {
                let raw = args.next().ok_or_else(|| "--port requires a number".to_owned())?;
                port = Some(raw.parse().map_err(|_| format!("invalid port {raw}"))?);
            }
            "--no-browser" if !no_browser => no_browser = true,
            "--demo" if !demo => demo = true,
            "--fg" if !foreground => foreground = true,
            "--json" if !as_json => as_json = true,
            path if !path.starts_with('-') && file.is_none() => file = Some(path),
            other => return Err(format!("unexpected open argument {other}")),
        }
    }
    Ok(OpenOptions {
        file,
        port: port.unwrap_or(DEFAULT_PORT),
        no_browser,
        demo,
        foreground,
        as_json,
    })
}

fn active_checkout_root() -> PathBuf {
    env::current_dir()
        .ok()
        .and_then(|dir| blaze_script::repo_root_from(&dir))
        .unwrap_or_else(blaze_script::repo_root)
}

/// Builds a `Command` that re-invokes `swarm` cleanly both when running as a standalone
/// binary and when hosted inside `blaze-launcher` (`blaze run -q -p scripts --bin swarm`).
fn spawn_self_command(args: &[String]) -> Result<Command, String> {
    let exe = env::current_exe().map_err(|err| format!("current_exe: {err}"))?;
    let is_launcher = exe
        .file_name()
        .and_then(|name| name.to_str())
        .is_some_and(|name| name == "blaze-launcher" || name == "blaze-launcher.exe");
    if is_launcher {
        let blaze_bin = ["blaze", "blaze-stage0"]
            .into_iter()
            .map(|candidate| exe.with_file_name(candidate))
            .find(|path| path.is_file())
            .unwrap_or_else(|| PathBuf::from("blaze"));
        let mut cmd = Command::new(blaze_bin);
        cmd.current_dir(active_checkout_root())
            .args(["run", "-q", "-p", "scripts", "--bin", "swarm", "--"])
            .args(args);
        Ok(cmd)
    } else {
        let mut cmd = Command::new(exe);
        cmd.args(args);
        Ok(cmd)
    }
}

fn resolve_file_arg(file: &str) -> String {
    let path = PathBuf::from(file);
    fs::canonicalize(&path)
        .unwrap_or_else(|_| {
            if path.is_absolute() {
                path
            } else {
                env::current_dir().map_or(path.clone(), |cwd| cwd.join(&path))
            }
        })
        .to_string_lossy()
        .into_owned()
}

/// Implements `swarm open [--port <port>] [--no-browser] [--demo] [--fg] [--json] [file.orc]`.
fn open_command(options: &OpenOptions<'_>) -> Result<bool, String> {
    let emit = |status: &str, url: &str, port: u16, pid: Option<u32>, browser: &str| {
        if options.as_json {
            output(&json::to_string_pretty(&format_open_json(status, url, port, pid, browser)))
        } else {
            output(&format_open_tab(status, url, port, pid, browser))
        }
    };

    if options.port != 0 {
        match probe_dashboard(options.port) {
            DashboardProbe::OrcRunning { url, port, pid } => {
                let browser = if options.no_browser {
                    "skipped"
                } else {
                    open_in_browser(&url)?;
                    "opened"
                };
                emit("reused", &url, port, pid, browser)?;
                return Ok(true);
            }
            DashboardProbe::OccupiedByOther(detail) => {
                return Err(format!(
                    "{detail}; choose another port with `open --port <port>` (or `--port 0`)"
                ));
            }
            DashboardProbe::NotListening => {}
        }
    }

    let source = read_plan(options.file)?;
    let result = parse_and_validate(&source);
    let plan = match result {
        Ok(plan) => plan,
        Err(_) => {
            output(&json::to_string_pretty(&validation_report(&result)))?;
            return Ok(false);
        }
    };

    let base_dir = orc_dir()?;
    if options.foreground {
        let handle = RuntimeHandle::new_dashboard(&source, plan, options.demo, base_dir.clone());
        let shutdown = Arc::new(AtomicBool::new(false));
        let (bound, server) = ui::serve(handle.clone(), options.port, Arc::clone(&shutdown))
            .map_err(|error| format!("start control plane: {error}"))?;
        let bound_port = bound.port();
        let url = dashboard_url(bound_port);
        let pid = std::process::id();
        handle.set_ui_url(url.clone());
        drop(write_dashboard_pid(&base_dir, bound_port, pid));
        if options.demo {
            handle.start();
        }
        let browser = if options.no_browser {
            "skipped"
        } else {
            open_in_browser(&url)?;
            "opened"
        };
        let written = emit("started", &url, bound_port, Some(pid), browser);
        if written.is_ok() {
            while !server.is_finished() {
                thread::sleep(TICK);
                handle.tick();
            }
        }
        shutdown.store(true, Ordering::Release);
        server.join().map_err(|_| "control plane thread panicked".to_owned())?;
        written?;
        return Ok(true);
    }

    let ready_path = dashboard_ready_path(&base_dir);
    let mut child_args = vec![
        String::from("__dashboard"),
        String::from("--port"),
        options.port.to_string(),
        String::from("--ready-file"),
        ready_path.to_string_lossy().into_owned(),
    ];
    if options.demo {
        child_args.push(String::from("--demo"));
    }
    if let Some(file) = options.file {
        child_args.push(String::from("--file"));
        child_args.push(resolve_file_arg(file));
    }

    let mut cmd = spawn_self_command(&child_args)?;
    cmd.stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .process_group(0);
    let mut child = cmd.spawn().map_err(|err| format!("spawn dashboard server: {err}"))?;

    let deadline = Instant::now() + Duration::from_secs(15);
    let mut ready_payload = None;
    while Instant::now() < deadline {
        if let Ok(text) = fs::read_to_string(&ready_path)
            && let Ok(parsed) = json::parse(&text)
        {
            ready_payload = Some(parsed);
            break;
        }
        if let Ok(Some(exit)) = child.try_wait() {
            if let Ok(text) = fs::read_to_string(&ready_path)
                && let Ok(parsed) = json::parse(&text)
            {
                ready_payload = Some(parsed);
                break;
            }
            drop(fs::remove_file(&ready_path));
            return Err(format!("dashboard server exited early ({exit}) before listening"));
        }
        thread::sleep(Duration::from_millis(25));
    }
    drop(fs::remove_file(&ready_path));

    let payload = ready_payload.ok_or_else(|| {
        format!("timed out waiting for dashboard server on port {}", options.port)
    })?;
    if let Some(err) = payload.get("error").and_then(Value::as_str) {
        return Err(format!("start dashboard server: {err}"));
    }
    let bound_port = payload
        .get("port")
        .and_then(Value::as_u64)
        .and_then(|p| u16::try_from(p).ok())
        .unwrap_or(options.port);
    let url = payload
        .get("url")
        .and_then(Value::as_str)
        .map_or_else(|| dashboard_url(bound_port), ToOwned::to_owned);
    let pid = payload
        .get("pid")
        .and_then(Value::as_u64)
        .and_then(|p| u32::try_from(p).ok())
        .or_else(|| Some(child.id()));

    let browser = if options.no_browser {
        "skipped"
    } else {
        open_in_browser(&url)?;
        "opened"
    };
    emit("started", &url, bound_port, pid, browser)?;
    Ok(true)
}

fn dashboard_command(rest: &[String]) -> Result<bool, String> {
    let mut file = None;
    let mut demo = false;
    let mut port = DEFAULT_PORT;
    let mut ready_file = None::<PathBuf>;
    let mut args = rest.iter().map(String::as_str);
    while let Some(arg) = args.next() {
        match arg {
            "--file" => {
                file = Some(args.next().ok_or_else(|| "--file requires a path".to_owned())?);
            }
            "--demo" => demo = true,
            "--port" => {
                let raw = args.next().ok_or_else(|| "--port requires a port".to_owned())?;
                port = raw.parse().map_err(|_| format!("invalid port {raw}"))?;
            }
            "--ready-file" => {
                let raw = args.next().ok_or_else(|| "--ready-file requires a path".to_owned())?;
                ready_file = Some(PathBuf::from(raw));
            }
            other => return Err(format!("unexpected __dashboard argument {other}")),
        }
    }

    let report_err = |msg: &str| {
        if let Some(path) = &ready_file {
            drop(write_ready_file(path, &json::object([("error", json::text(msg))])));
        }
    };

    let source = match read_plan(file) {
        Ok(source) => source,
        Err(err) => {
            report_err(&err);
            return Err(err);
        }
    };
    let plan = match parse_and_validate(&source) {
        Ok(plan) => plan,
        Err(errs) => {
            let msg = errs.iter().map(ToString::to_string).collect::<Vec<_>>().join("; ");
            report_err(&msg);
            return Err(msg);
        }
    };
    let base_dir = match orc_dir() {
        Ok(dir) => dir,
        Err(err) => {
            report_err(&err);
            return Err(err);
        }
    };

    let handle = RuntimeHandle::new_dashboard(&source, plan, demo, base_dir.clone());
    let shutdown = Arc::new(AtomicBool::new(false));
    let (bound, server) = match ui::serve(handle.clone(), port, Arc::clone(&shutdown)) {
        Ok(served) => served,
        Err(err) => {
            let msg = format!("bind 127.0.0.1:{port}: {err}");
            report_err(&msg);
            return Err(msg);
        }
    };
    let bound_port = bound.port();
    let url = dashboard_url(bound_port);
    let pid = std::process::id();
    handle.set_ui_url(url.clone());
    drop(write_dashboard_pid(&base_dir, bound_port, pid));
    if demo {
        handle.start();
    }
    if let Some(path) = &ready_file {
        let ready = json::object([
            ("url", json::text(&url)),
            ("port", json::of(&bound_port)),
            ("pid", json::of(&pid)),
        ]);
        drop(write_ready_file(path, &ready));
    }

    while !server.is_finished() {
        thread::sleep(TICK);
        handle.tick();
    }
    shutdown.store(true, Ordering::Release);
    server.join().map_err(|_| "control plane thread panicked".to_owned())?;
    Ok(true)
}

fn read_plan(file: Option<&str>) -> Result<String, String> {
    let path = file.unwrap_or(EXAMPLE_FILE);
    match fs::read_to_string(path) {
        Ok(source) => Ok(source),
        Err(error) if file.is_none() && error.kind() == io::ErrorKind::NotFound => {
            Ok(EXAMPLE.to_owned())
        }
        Err(error) => Err(format!("{path}: {error}")),
    }
}

fn output(text: &str) -> Result<(), String> {
    writeln!(io::stdout().lock(), "{text}").map_err(|error| error.to_string())
}

fn validate(file: &str) -> Result<bool, String> {
    let result = parse_and_validate(&read_plan(Some(file))?);
    output(&json::to_string_pretty(&validation_report(&result)))?;
    Ok(result.is_ok())
}

fn run(options: &RunOptions<'_>) -> Result<bool, String> {
    let source = read_plan(options.file)?;
    let result = parse_and_validate(&source);
    let plan = match result {
        Ok(plan) => plan,
        Err(_) => {
            output(&json::to_string_pretty(&validation_report(&result)))?;
            return Ok(false);
        }
    };

    let handle = if !options.start
        && let Ok(base_dir) = orc_dir()
    {
        RuntimeHandle::new_dashboard(&source, plan, options.demo, base_dir)
    } else {
        RuntimeHandle::new(&source, plan, options.demo, options.start && options.port.is_none())
    };
    run_handle(handle, options.port, options.start, false)
}

fn start_command(options: &RunOptions<'_>) -> Result<bool, String> {
    let source = read_plan(options.file)?;
    let result = parse_and_validate(&source);
    let plan = match result {
        Ok(plan) => plan,
        Err(_) => {
            output(&json::to_string_pretty(&validation_report(&result)))?;
            return Ok(false);
        }
    };

    let base_dir = orc_dir()?;
    let run_id = generate_run_id(&plan.name);
    if options.bg {
        let mut child_args = vec![String::from("__daemon"), run_id.clone()];
        if let Some(file) = options.file {
            child_args.push(String::from("--file"));
            child_args.push(resolve_file_arg(file));
        }
        if options.demo {
            child_args.push(String::from("--demo"));
        }
        match options.port {
            Some(port) => {
                child_args.push(String::from("--port"));
                child_args.push(port.to_string());
            }
            None => {
                child_args.push(String::from("--no-ui"));
            }
        }
        let mut cmd = spawn_self_command(&child_args)?;
        cmd.stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .process_group(0);
        let child = cmd.spawn().map_err(|err| format!("spawn background daemon: {err}"))?;
        let pid = child.id();

        let deadline = Instant::now() + Duration::from_secs(5);
        let mut ui_url = None;
        while Instant::now() < deadline {
            if let Ok(Some(state)) = read_state(&base_dir, &run_id) {
                ui_url = state.get("ui_url").and_then(Value::as_str).map(ToOwned::to_owned);
                break;
            }
            thread::sleep(Duration::from_millis(25));
        }
        output(&format_handle_tab(&run_id, pid, ui_url.as_deref(), 0))?;
        return Ok(true);
    }

    run_persistent_session(&run_id, &source, plan, options.demo, options.port, false)
}

fn daemon_command(rest: &[String]) -> Result<bool, String> {
    let Some((run_id, flags)) = rest.split_first() else {
        return Err("__daemon requires <run_id>".to_owned());
    };
    let run_id = validate_safe_id("run_id", run_id)?;
    let mut file = None;
    let mut demo = false;
    let mut port = Some(0_u16);
    let mut args = flags.iter().map(String::as_str);
    while let Some(arg) = args.next() {
        match arg {
            "--file" => {
                file = Some(args.next().ok_or_else(|| "--file requires a path".to_owned())?);
            }
            "--demo" => demo = true,
            "--no-ui" => port = None,
            "--port" => {
                let raw = args.next().ok_or_else(|| "--port requires a port".to_owned())?;
                port = Some(raw.parse().map_err(|_| format!("invalid port {raw}"))?);
            }
            other => return Err(format!("unexpected __daemon argument {other}")),
        }
    }
    let source = read_plan(file)?;
    let plan = parse_and_validate(&source).map_err(|errs| {
        errs.iter().map(ToString::to_string).collect::<Vec<_>>().join("; ")
    })?;
    run_persistent_session(run_id, &source, plan, demo, port, true)
}

fn run_persistent_session(
    run_id: &str,
    source: &str,
    plan: lang::SwarmPlan,
    demo: bool,
    port: Option<u16>,
    quiet: bool,
) -> Result<bool, String> {
    let base_dir = orc_dir()?;
    let run_store = RunStore::create(base_dir.clone(), run_id)?;
    run_store.write_pid(std::process::id())?;
    let priors_path = default_repo_priors_path();
    let kpis_path = default_repo_kpis_path();
    let history = load_history(&base_dir, priors_path.exists().then_some(priors_path.as_path()));
    let kpis = load_kpis(&base_dir, kpis_path.exists().then_some(kpis_path.as_path()));
    let handle = RuntimeHandle::new_persistent(
        source,
        plan,
        demo,
        port.is_none(),
        history,
        run_store,
        base_dir,
        kpis,
    );
    run_handle(handle, port, true, quiet)
}

fn run_handle(
    handle: RuntimeHandle,
    port: Option<u16>,
    start: bool,
    quiet: bool,
) -> Result<bool, String> {
    if let Some(port) = port {
        let shutdown = Arc::new(AtomicBool::new(false));
        let (bound, server) = ui::serve(handle.clone(), port, Arc::clone(&shutdown))
            .map_err(|error| format!("start control plane: {error}"))?;
        let url = format!("http://{bound}/");
        handle.set_ui_url(url.clone());
        if start {
            handle.start();
        }
        let written = if quiet {
            Ok(())
        } else {
            output(&format!("Swarm control plane at {url}"))
        };
        if written.is_ok() {
            while !server.is_finished() {
                thread::sleep(TICK);
                if handle.tick() && quiet {
                    break;
                }
            }
        }
        shutdown.store(true, Ordering::Release);
        server.join().map_err(|_| "control plane thread panicked".to_owned())?;
        written?;
        return Ok(true);
    }

    loop {
        if handle.tick() {
            let state = handle.state();
            if !quiet {
                output(&json::to_string_pretty(&state))?;
            }
            return Ok(headless_succeeded(&state));
        }
        thread::sleep(TICK);
    }
}

fn updates_command(rest: &[String]) -> Result<bool, String> {
    let mut run_id = None;
    let mut sub_id = "default";
    let mut since = None;
    let mut as_json = false;
    let mut args = rest.iter().map(String::as_str);
    while let Some(arg) = args.next() {
        match arg {
            "--sub" => {
                sub_id = args.next().ok_or_else(|| "--sub requires an id".to_owned())?;
            }
            "--since" => {
                let raw = args.next().ok_or_else(|| "--since requires a cursor".to_owned())?;
                since = Some(raw.parse::<u64>().map_err(|_| format!("invalid cursor {raw}"))?);
            }
            "--json" => as_json = true,
            id if !id.starts_with('-') && run_id.is_none() => run_id = Some(id),
            other => return Err(format!("unexpected updates argument {other}")),
        }
    }
    let run_id = run_id.ok_or_else(|| "updates requires <run_id>".to_owned())?;
    let base = orc_dir()?;
    let batch = read_updates(&base, run_id, sub_id, since)?;
    if as_json {
        output(&json::to_string_pretty(&format_updates_json(&batch)))?;
    } else {
        output(format_updates_tab(&batch).trim_end())?;
    }
    Ok(true)
}

fn subscribe_command(rest: &[String]) -> Result<bool, String> {
    let mut run_id = None;
    let mut sub_id = "default";
    let mut interval_ms = 500_u64;
    let mut as_json = false;
    let mut args = rest.iter().map(String::as_str);
    while let Some(arg) = args.next() {
        match arg {
            "--sub" => {
                sub_id = args.next().ok_or_else(|| "--sub requires an id".to_owned())?;
            }
            "--interval" => {
                let raw = args.next().ok_or_else(|| "--interval requires ms".to_owned())?;
                interval_ms = raw
                    .parse::<u64>()
                    .ok()
                    .filter(|&ms| ms >= 20)
                    .ok_or_else(|| format!("invalid interval {raw}"))?;
            }
            "--json" => as_json = true,
            id if !id.starts_with('-') && run_id.is_none() => run_id = Some(id),
            other => return Err(format!("unexpected subscribe argument {other}")),
        }
    }
    let run_id = run_id.ok_or_else(|| "subscribe requires <run_id>".to_owned())?;
    let base = orc_dir()?;
    loop {
        let batch = read_updates(&base, run_id, sub_id, None)?;
        let finished = batch
            .state
            .as_ref()
            .and_then(|s| s.get("finished"))
            .and_then(Value::as_bool)
            .unwrap_or(false);
        if !batch.events.is_empty() || finished {
            if as_json {
                output(&json::to_string(&format_updates_json(&batch)))?;
            } else {
                output(format_updates_tab(&batch).trim_end())?;
            }
        }
        if finished {
            return Ok(true);
        }
        thread::sleep(Duration::from_millis(interval_ms));
    }
}

fn status_command(rest: &[String]) -> Result<bool, String> {
    let mut run_id = None;
    let mut as_json = false;
    for arg in rest.iter().map(String::as_str) {
        match arg {
            "--json" => as_json = true,
            id if !id.starts_with('-') && run_id.is_none() => run_id = Some(id),
            other => return Err(format!("unexpected status argument {other}")),
        }
    }
    let run_id = run_id.ok_or_else(|| "status requires <run_id>".to_owned())?;
    let base = orc_dir()?;
    let pid = read_pid(&base, run_id)?;
    let alive = pid.is_some_and(pid_alive);
    let state = read_state(&base, run_id)?;
    let priors_path = default_repo_priors_path();
    let history = load_history(&base, priors_path.exists().then_some(priors_path.as_path()));
    let cal = history.calibration();
    if as_json {
        let payload = json::object([
            ("run_id", json::text(run_id)),
            ("pid", json::of(&pid)),
            ("alive", json::of(&alive)),
            ("calibration", cal.snapshot()),
            ("state", state.unwrap_or(Value::Null)),
        ]);
        output(&json::to_string_pretty(&payload))?;
    } else {
        output(format_status_tab(run_id, pid, alive, state.as_ref(), &cal).trim_end())?;
    }
    Ok(true)
}

fn calibrate_command(rest: &[String]) -> Result<bool, String> {
    let mut export_path = None::<PathBuf>;
    let mut as_json = false;
    let mut args = rest.iter().map(String::as_str);
    while let Some(arg) = args.next() {
        match arg {
            "--export" => {
                let path = args.next().ok_or_else(|| "--export requires a path".to_owned())?;
                export_path = Some(PathBuf::from(path));
            }
            "--json" => as_json = true,
            other => return Err(format!("unexpected calibrate argument {other}")),
        }
    }
    let base = orc_dir()?;
    let priors_path = default_repo_priors_path();
    let history = load_history(&base, priors_path.exists().then_some(priors_path.as_path()));
    if let Some(target) = export_path {
        let baselines = history.calibrated_baselines();
        export_baselines_tab(&target, &baselines)?;
        output(&format!(
            "{{exported: {} priors: {} brier_score: {:.4} bias_factor: {:.3}}}",
            target.display(),
            baselines.len(),
            history.calibration().brier_score,
            history.calibration().bias_factor
        ))?;
        return Ok(true);
    }
    if as_json {
        output(&json::to_string_pretty(&format_calibration_json(&history)))?;
    } else {
        output(format_calibration_tab(&history).trim_end())?;
    }
    Ok(true)
}

fn kpi_command(rest: &[String]) -> Result<bool, String> {
    let Some((sub, flags)) = rest.split_first() else {
        return Err("kpi requires `record` or `report`".to_owned());
    };
    let base = orc_dir()?;
    match sub.as_str() {
        "record" => {
            let mut rev = None;
            let mut crate_name = None;
            let mut cold_ms = 0.0_f64;
            let mut warm_ms = 0.0_f64;
            let mut inc_ms = 0.0_f64;
            let mut rss_mb = 0.0_f64;
            let mut binary_bytes = 0_u64;
            let mut fsyncs = 0_u64;
            let mut inlines = 0_u64;
            let mut parallelism = 1.0_f64;
            let mut brier_score = 0.0_f64;
            let mut cores = 16_u32;
            let mut cpu_load_milli = 100_u32;
            let mut warm_vs_cold = String::from("warm");
            let mut thermal = String::from("nominal");

            let mut args = flags.iter().map(String::as_str);
            while let Some(arg) = args.next() {
                match arg {
                    "--rev" => rev = Some(next_flag(&mut args, arg)?.to_owned()),
                    "--crate" => crate_name = Some(next_flag(&mut args, arg)?.to_owned()),
                    "--cold-ms" => {
                        cold_ms = next_flag(&mut args, arg)?
                            .parse()
                            .map_err(|_| "invalid --cold-ms".to_owned())?;
                    }
                    "--warm-ms" => {
                        warm_ms = next_flag(&mut args, arg)?
                            .parse()
                            .map_err(|_| "invalid --warm-ms".to_owned())?;
                    }
                    "--inc-ms" => {
                        inc_ms = next_flag(&mut args, arg)?
                            .parse()
                            .map_err(|_| "invalid --inc-ms".to_owned())?;
                    }
                    "--rss-mb" => {
                        rss_mb = next_flag(&mut args, arg)?
                            .parse()
                            .map_err(|_| "invalid --rss-mb".to_owned())?;
                    }
                    "--binary-bytes" => {
                        binary_bytes = next_flag(&mut args, arg)?
                            .parse()
                            .map_err(|_| "invalid --binary-bytes".to_owned())?;
                    }
                    "--fsyncs" => {
                        fsyncs = next_flag(&mut args, arg)?
                            .parse()
                            .map_err(|_| "invalid --fsyncs".to_owned())?;
                    }
                    "--inlines" => {
                        inlines = next_flag(&mut args, arg)?
                            .parse()
                            .map_err(|_| "invalid --inlines".to_owned())?;
                    }
                    "--parallelism" => {
                        parallelism = next_flag(&mut args, arg)?
                            .parse()
                            .map_err(|_| "invalid --parallelism".to_owned())?;
                    }
                    "--brier" => {
                        brier_score = next_flag(&mut args, arg)?
                            .parse()
                            .map_err(|_| "invalid --brier".to_owned())?;
                    }
                    "--cores" => {
                        cores = next_flag(&mut args, arg)?
                            .parse()
                            .map_err(|_| "invalid --cores".to_owned())?;
                    }
                    "--cpu-load" => {
                        cpu_load_milli = next_flag(&mut args, arg)?
                            .parse()
                            .map_err(|_| "invalid --cpu-load".to_owned())?;
                    }
                    "--mode" => warm_vs_cold = next_flag(&mut args, arg)?.to_owned(),
                    "--thermal" => thermal = next_flag(&mut args, arg)?.to_owned(),
                    other => return Err(format!("unexpected kpi record flag {other}")),
                }
            }
            let sample = KpiSample {
                revision_id: rev.ok_or_else(|| "kpi record requires --rev".to_owned())?,
                crate_name: crate_name.ok_or_else(|| "kpi record requires --crate".to_owned())?,
                cold_ms,
                warm_ms,
                inc_ms,
                rss_mb,
                binary_bytes,
                fsyncs,
                inlines,
                parallelism,
                brier_score,
                confounders: KpiConfounders { cores, cpu_load_milli, warm_vs_cold, thermal },
                ts_epoch_s: now_epoch_s(),
            };
            append_kpi_sample(&base, &sample)?;
            output(&format!(
                "{{recorded: true rev: {} crate: {} warm_ms: {:.2} cold_ms: {:.2}}}",
                sample.revision_id, sample.crate_name, sample.warm_ms, sample.cold_ms
            ))?;
            Ok(true)
        }
        "report" => {
            let mut crate_filter = None::<&str>;
            let mut metric = KpiMetric::WarmMs;
            let mut rev_a = None::<&str>;
            let mut rev_b = None::<&str>;
            let mut as_json = false;
            let mut args = flags.iter().map(String::as_str);
            while let Some(arg) = args.next() {
                match arg {
                    "--crate" => {
                        crate_filter =
                            Some(args.next().ok_or_else(|| "--crate requires a name".to_owned())?);
                    }
                    "--metric" => {
                        let raw =
                            args.next().ok_or_else(|| "--metric requires a name".to_owned())?;
                        metric = KpiMetric::parse(raw)?;
                    }
                    "--rev-a" => {
                        rev_a =
                            Some(args.next().ok_or_else(|| "--rev-a requires a rev".to_owned())?);
                    }
                    "--rev-b" => {
                        rev_b =
                            Some(args.next().ok_or_else(|| "--rev-b requires a rev".to_owned())?);
                    }
                    "--json" => as_json = true,
                    other => return Err(format!("unexpected kpi report flag {other}")),
                }
            }
            let repo_kpis = default_repo_kpis_path();
            let mut samples = load_kpis(&base, repo_kpis.exists().then_some(repo_kpis.as_path()));
            if let Some(crate_name) = crate_filter {
                samples.retain(|s| s.crate_name == crate_name);
            }
            let series: Vec<(String, f64)> = samples
                .iter()
                .map(|s| (s.revision_id.clone(), s.metric_value(metric)))
                .collect();
            let bocpd = bocpd_detect(&series, metric);
            let stratified = match (rev_a, rev_b) {
                (Some(a), Some(b)) => Some(stratify_and_compare(&samples, a, b, metric)),
                _ => None,
            };
            if as_json {
                let payload = json::object([
                    ("kpis", json::list(samples.iter().map(KpiSample::snapshot))),
                    ("bocpd", bocpd.snapshot()),
                    (
                        "stratified",
                        stratified.as_ref().map_or(Value::Null, causal::StratifiedEffect::snapshot),
                    ),
                ]);
                output(&json::to_string_pretty(&payload))?;
            } else {
                output(format_kpi_report_tab(&samples, &bocpd, stratified.as_ref()).trim_end())?;
            }
            Ok(true)
        }
        other => Err(format!("unknown kpi subcommand {other:?}; expected record or report")),
    }
}

fn ab_command(rest: &[String]) -> Result<bool, String> {
    let mut rev_a = None;
    let mut rev_b = None;
    let mut pairs = 6_usize;
    let mut cmd_a = None;
    let mut cmd_b = None;
    let mut seed = 42_u64;
    let mut as_json = false;
    let mut args = rest.iter().map(String::as_str);
    while let Some(arg) = args.next() {
        match arg {
            "--rev-a" => {
                rev_a = Some(args.next().ok_or_else(|| "--rev-a requires a value".to_owned())?);
            }
            "--rev-b" => {
                rev_b = Some(args.next().ok_or_else(|| "--rev-b requires a value".to_owned())?);
            }
            "--pairs" => {
                let raw = args.next().ok_or_else(|| "--pairs requires a count".to_owned())?;
                pairs = raw.parse().map_err(|_| format!("invalid --pairs {raw}"))?;
            }
            "--cmd" | "--cmd-a" => {
                cmd_a = Some(args.next().ok_or_else(|| "--cmd requires a command".to_owned())?);
            }
            "--cmd-b" => {
                cmd_b = Some(args.next().ok_or_else(|| "--cmd-b requires a command".to_owned())?);
            }
            "--seed" => {
                let raw = args.next().ok_or_else(|| "--seed requires a u64".to_owned())?;
                seed = raw.parse().map_err(|_| format!("invalid --seed {raw}"))?;
            }
            "--json" => as_json = true,
            other => return Err(format!("unexpected ab argument {other}")),
        }
    }
    let rev_a = rev_a.ok_or_else(|| "ab requires --rev-a".to_owned())?;
    let rev_b = rev_b.ok_or_else(|| "ab requires --rev-b".to_owned())?;
    let cmd_a = cmd_a.ok_or_else(|| "ab requires --cmd".to_owned())?;
    let cmd_b = cmd_b.unwrap_or(cmd_a);
    let report = run_interleaved_ab(rev_a, rev_b, pairs, cmd_a, cmd_b, seed)?;
    if as_json {
        output(&json::to_string_pretty(&report.snapshot()))?;
    } else {
        output(format_ab_tab(&report).trim_end())?;
    }
    Ok(true)
}

fn next_flag<'a>(iter: &mut impl Iterator<Item = &'a str>, flag: &str) -> Result<&'a str, String> {
    iter.next().ok_or_else(|| format!("{flag} requires a value"))
}

fn headless_succeeded(state: &Value) -> bool {
    let Some(Value::List(nodes)) = state.get("nodes") else {
        return false;
    };
    nodes.iter().all(|node| {
        !matches!(node.get("status").and_then(Value::as_str), Some("failed" | "aborted"))
    })
}

fn verify_dashboard_html(html: &str) -> Result<(), String> {
    for required in [
        "<!doctype html>",
        "Swarm Control Plane",
        "id=\"kpi-chart\"",
        "id=\"kpi-table\"",
        "id=\"calibration-badge\"",
        "id=\"cal-cards\"",
        "id=\"bocpd-list\"",
        "id=\"forbids\"",
        "id=\"recent-runs\"",
        "id=\"fleet-table\"",
        "id=\"amdahl-table\"",
        "id=\"speedup-alerts\"",
        "EventSource(\"/events\")",
    ] {
        if !html.contains(required) {
            return Err(format!("dashboard HTML missing required section {required:?}"));
        }
    }
    let lower = html.to_ascii_lowercase();
    for forbidden in ["<script src=", "<link rel=\"stylesheet\"", "https://", "cdn.", "@import"] {
        if lower.contains(forbidden) {
            return Err(format!("dashboard HTML contains forbidden external reference {forbidden:?}"));
        }
    }
    let without_svg_ns = lower.replace("http://www.w3.org/2000/svg", "");
    if without_svg_ns.contains("http://") {
        return Err(String::from("dashboard HTML contains unexpected http:// external reference"));
    }
    Ok(())
}

fn selftest_open_dashboard(plan: lang::SwarmPlan) -> Result<(), String> {
    let default_opts = parse_open_options(&[])?;
    if default_opts.port != DEFAULT_PORT || default_opts.no_browser || default_opts.demo {
        return Err(String::from("selftest: unexpected default open options"));
    }
    let headless_args =
        vec![String::from("--port"), String::from("4173"), String::from("--no-browser")];
    let headless_opts = parse_open_options(&headless_args)?;
    if headless_opts.port != 4173 || !headless_opts.no_browser {
        return Err(String::from("selftest: failed to parse `open --port 4173 --no-browser`"));
    }
    if dashboard_url(headless_opts.port) != "http://127.0.0.1:4173/" {
        return Err(String::from("selftest: unexpected dashboard_url resolution"));
    }

    let url = dashboard_url(DEFAULT_PORT);
    let mac = browser_open_command(HostOs::MacOs, &url);
    let linux = browser_open_command(HostOs::Linux, &url);
    let win = browser_open_command(HostOs::Windows, &url);
    if mac.program != "open" || mac.args != [url.as_str()] {
        return Err(format!("selftest: unexpected macOS browser command: {mac:?}"));
    }
    if linux.program != "xdg-open" || linux.args != [url.as_str()] {
        return Err(format!("selftest: unexpected Linux browser command: {linux:?}"));
    }
    if win.program != "cmd" || win.args != ["/c", "start", "", url.as_str()] {
        return Err(format!("selftest: unexpected Windows browser command: {win:?}"));
    }

    verify_dashboard_html(dashboard_html())?;

    let handle = RuntimeHandle::new(EXAMPLE, plan, false, false);
    let state = handle.state();
    for key in [
        "kpis",
        "bocpd",
        "calibration",
        "board",
        "recent_runs",
        "machines",
        "amdahl_scaling",
        "speedup_alerts",
        "server_pid",
    ] {
        if state.get(key).is_none() {
            return Err(format!("selftest: dashboard state missing key {key:?}"));
        }
    }

    let shutdown = Arc::new(AtomicBool::new(false));
    let (bound, server) = ui::serve(handle, 0, Arc::clone(&shutdown))
        .map_err(|err| format!("selftest: bind ephemeral dashboard: {err}"))?;
    let bound_port = bound.port();
    let probe = probe_dashboard(bound_port);
    shutdown.store(true, Ordering::Release);
    server.join().map_err(|_| String::from("selftest: dashboard server thread panicked"))?;

    let expected_url = dashboard_url(bound_port);
    match probe {
        DashboardProbe::OrcRunning { url: probed_url, port, pid }
            if probed_url == expected_url && port == bound_port && pid == Some(std::process::id()) =>
        {
            let formatted = format_open_tab("reused", &probed_url, port, pid, "skipped");
            if !formatted.contains(&expected_url) || !formatted.contains("browser: skipped") {
                return Err(format!("selftest: malformed open status line: {formatted}"));
            }
            Ok(())
        }
        other => Err(format!("selftest: expected OrcRunning on {bound_port}, got {other:?}")),
    }
}

fn selftest() -> Result<bool, String> {
    let result = parse_and_validate(EXAMPLE);
    let plan = match result {
        Ok(plan) => plan,
        Err(_) => {
            output(&json::to_string_pretty(&validation_report(&result)))?;
            return Ok(false);
        }
    };
    selftest_open_dashboard(plan.clone())?;
    let handle = RuntimeHandle::new(EXAMPLE, plan, true, true);
    for _ in 0..96 {
        handle.tick();
    }
    let state = handle.state();
    let Some(Value::List(nodes)) = state.get("nodes") else {
        return Err("selftest: missing nodes in snapshot".to_owned());
    };
    let status = |id| {
        nodes
            .iter()
            .find(|node| node.get("id").and_then(Value::as_str) == Some(id))
            .and_then(|node| node.get("status").and_then(Value::as_str))
    };
    let ok = status("fix_lir_a") == Some("succeeded")
        && status("fix_lir_b") == Some("cancelled")
        && status("legacy_aot_probe") == Some("forbidden")
        && status("build_check") == Some("succeeded");
    if ok {
        output("swarm selftest passed")?;
    } else {
        output(&json::to_string_pretty(&state))?;
    }
    Ok(ok)
}
