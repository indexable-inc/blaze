//! Reactive multi-agent orchestration (`.orc`) and live control plane for Blaze.

#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

#[path = "swarm/board.rs"]
mod board;
#[path = "swarm/exec.rs"]
mod exec;
#[path = "swarm/lang.rs"]
mod lang;
#[path = "swarm/sched.rs"]
mod sched;
#[path = "swarm/ui.rs"]
mod ui;
#[cfg(test)]
#[path = "swarm/tests.rs"]
mod tests;

use std::{
    env, fs,
    io::{self, Write},
    process::ExitCode,
    sync::{Arc, atomic::{AtomicBool, Ordering}},
    thread,
};

use blaze_script::{
    input::{self, Fields, Input, InputError},
    json::{self, Value},
};

use self::exec::{RuntimeHandle, TICK, validation_report};
use self::lang::parse_and_validate;

const EXAMPLE_FILE: &str = "examples/ship_2ir.orc";
const EXAMPLE: &str = r#"# Ship Blaze's direct 2-IR pipeline with competing LIR strategies.
swarm ship_2ir [budget: wall 90m, cpu 6]:

# Agent and run declarations are top-level. Their ladders are indented.
agent fix_frontend [engine: codex, model: gpt-6.2-sol:low -> gpt-6.2-sol:med @ 10m, lease: crates/blaze-typeck/**, uses: cpu]:
    prompt: "Tighten body lowering and resolve 2-IR typeck mismatches"
    done when: "test -f .swarm/fix_frontend.ok"
    at 2m if stage != editing => sample_profile
    at 10m if rate < 2 => escalate
    at 30m => steer("Focus only on blocking diagnostics; skip refactors")
    at 45m => abort

agent fix_lir_a [engine: claude, model: sonnet -> opus @ 12m, lease: crates/blaze-lir/**, uses: cpu]:
    prompt: "Direct LIR lowering strategy A (SSA block-param pass)"
    done when: "test -f .swarm/lir_a.ok"
    at 2m => sample_profile
    at 12m if rate < 3 => escalate
    at 35m => pivot(fix_lir_b)

agent fix_lir_b [engine: gemini, model: flash -> pro @ 12m, lease: crates/blaze-lir/**, uses: cpu]:
    prompt: "Direct LIR lowering strategy B (region-coalesced pass)"
    done when: "test -f .swarm/lir_b.ok"
    at 2m => sample_profile
    at 12m if rate < 3 => escalate
    at 40m => abort

race(fix_lir_a, fix_lir_b)

agent neon_bench [engine: neon, model: fast -> deep @ 8m, lease: crates/blaze-emit/**, uses: cpu]:
    prompt: "Verify AArch64 NEON codegen hot loops on 2-IR output"
    done when: "test -f .swarm/neon.ok"
    at 3m => sample_profile
    at 8m if rate < 2 => escalate
    at 25m => abort

run legacy_aot_probe [cmd: "echo probing legacy_aot mode", reads: crates/blaze-emit/**, writes: .blaze/aot.out, uses: store]:
    at 1m => sample_profile
    at 15m => abort

run build_check [cmd: "echo blaze check --no-verify -p blaze-cli", reads: crates/**, writes: .blaze/check.out, uses: store, after: fix_frontend & (fix_lir_a | fix_lir_b)]:
    at 2m => sample_profile
    at 10m => escalate
    at 25m => abort

run diag_snapshot [cmd: "echo collecting profile snapshot", reads: .blaze/**, writes: .blaze/diag.out, uses: store, on_demand: true]:
    at 1m => sample_profile
    at 5m => abort

on fact(forbid(key, mode)) => cancel_matching(key, mode)
on fact(perf_regression(target)) => steer(neon_bench, "Investigate regression")
on fact(need_diag(node)) => spawn diag_snapshot
"#;
const HELP: &str = r#"Usage: blaze run -q -p scripts --bin swarm -- <command>

  validate <file.orc>
  run <file.orc> [--port <port>] [--no-ui]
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
    let mut args = rest.iter().map(String::as_str);
    while let Some(arg) = args.next() {
        match arg {
            "--port" if port.is_none() => {
                let raw = args.next().ok_or_else(|| "--port requires a number".to_owned())?;
                port = Some(raw.parse().map_err(|_| format!("invalid port {raw}"))?);
            }
            "--demo" if command == "ui" && !demo => demo = true,
            "--no-ui" if command == "run" && !no_ui => no_ui = true,
            path if !path.starts_with('-') && file.is_none() && command != "--demo" => file = Some(path),
            other => return Err(format!("unexpected argument {other}")),
        }
    }
    if command == "run" && file.is_none() {
        return Err("run requires a .orc file".to_owned());
    }
    if no_ui && port.is_some() {
        return Err("--port requires the control plane".to_owned());
    }
    Ok(RunOptions {
        file,
        demo,
        port: (!no_ui).then_some(port.unwrap_or(8787)),
        start: command == "run" || demo,
    })
}

fn read_plan(file: Option<&str>) -> Result<String, String> {
    let path = file.unwrap_or(EXAMPLE_FILE);
    match fs::read_to_string(path) {
        Ok(source) => Ok(source),
        Err(error) if file.is_none() && error.kind() == io::ErrorKind::NotFound => Ok(EXAMPLE.to_owned()),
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

    let handle = RuntimeHandle::new(&source, plan, options.demo, options.start && options.port.is_none());
    if let Some(port) = options.port {
        let shutdown = Arc::new(AtomicBool::new(false));
        let (bound, server) = ui::serve(handle.clone(), port, Arc::clone(&shutdown))
            .map_err(|error| format!("start control plane: {error}"))?;
        if options.start {
            handle.start();
        }
        let written = output(&format!("Swarm control plane at http://{bound}/"));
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

    loop {
        if handle.tick() {
            let state = handle.state();
            output(&json::to_string_pretty(&state))?;
            return Ok(headless_succeeded(&state));
        }
        thread::sleep(TICK);
    }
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
        nodes.iter().find(|node| node.get("id").and_then(Value::as_str) == Some(id))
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
