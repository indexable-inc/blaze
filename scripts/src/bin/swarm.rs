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
        RunStore, abort_run, append_kpi_sample, default_repo_kpis_path, default_repo_priors_path,
        export_baselines_tab, format_ab_tab, format_calibration_json, format_calibration_tab,
        format_handle_tab, format_kpi_report_tab, format_status_tab, format_updates_json,
        format_updates_tab, generate_run_id, load_history, load_kpis, now_epoch_s, orc_dir,
        pid_alive, read_pid, read_state, read_updates, validate_safe_id,
    },
};

const EXAMPLE_FILE: &str = "examples/ship_2ir.orc";
const EXAMPLE: &str = include_str!("../../../examples/ship_2ir.orc");
const HELP: &str = r#"Usage: blaze run -q -p scripts --bin swarm -- <command>

  validate <file.orc>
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
    let default_port = if command == "start" { 0 } else { 8787 };
    Ok(RunOptions {
        file,
        demo,
        port: (!no_ui).then_some(port.unwrap_or(default_port)),
        start: matches!(command, "run" | "start") || demo,
        bg,
    })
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

    let handle =
        RuntimeHandle::new(&source, plan, options.demo, options.start && options.port.is_none());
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
        let exe = env::current_exe().map_err(|err| format!("current_exe: {err}"))?;
        let mut cmd = Command::new(exe);
        cmd.arg("__daemon").arg(&run_id);
        if let Some(file) = options.file {
            cmd.arg("--file").arg(file);
        }
        if options.demo {
            cmd.arg("--demo");
        }
        match options.port {
            Some(port) => {
                cmd.arg("--port").arg(port.to_string());
            }
            None => {
                cmd.arg("--no-ui");
            }
        }
        cmd.stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .process_group(0);
        let child = cmd.spawn().map_err(|err| format!("spawn background daemon: {err}"))?;
        let pid = child.id();

        let deadline = Instant::now() + Duration::from_secs(3);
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

fn selftest() -> Result<bool, String> {
    let result = parse_and_validate(EXAMPLE);
    let plan = match result {
        Ok(plan) => plan,
        Err(_) => {
            output(&json::to_string_pretty(&validation_report(&result)))?;
            return Ok(false);
        }
    };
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
