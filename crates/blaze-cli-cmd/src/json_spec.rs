//! Expand strict inline JSON command specs into the same argv used by the CLI.

use blaze_cli_core::env::{EnvError, env_var};
use blaze_report::frame::Choice;
use blaze_tool_rt::guarded;
use bstd::Cx;
use bstd::args::Args;
use bstd::out::{Out, OutError};

#[derive(Debug)]
pub enum JsonSpecError {
    Usage(&'static str),
    Env(EnvError),
    Out(OutError),
}

pub fn diagnostic_caps(
    env: Option<&bstd::env::Env>,
    err: &Out,
    color: Choice,
) -> Result<blaze_report::frame::Caps, EnvError> {
    if !err.is_terminal()
        || env_var(env, "BLAZE_UI")? == Some("plain")
        || env_var(env, "TF_BUILD")?.map_or(false, |value| !matches!(value, "" | "false" | "0"))
    {
        return Ok(blaze_report::frame::Caps::LINES);
    }
    blaze_tool_rt::entry::detect_caps(env, err, color, env_var)
}

pub enum JsonSpecExpansion {
    Passthrough,
    Expanded(Args),
    ReportedError,
}

/// Thin CLI adapter for strict inline JSON specs (`blaze build '{...}'`, `blaze test '{...}'`,
/// `blaze run '{...}'`, `blaze check '{...}'`).
///
/// If the word immediately after the command starts with `{`, decodes strictly via `blaze-api`
/// (refusing unknown keys and illegal enum combos with a crisp `FixBox` hint) and converts into
/// canonical internal argv over the exact same command core.
pub fn expand_json_spec_args(
    cx: &Cx,
    sub: &str,
    args: &Args,
    err: &Out,
    env: Option<&bstd::env::Env>,
    heap: &'static blaze_own::Heap,
) -> Result<JsonSpecExpansion, JsonSpecError> {
    let Some(first_arg) = args.get(2) else {
        return Ok(JsonSpecExpansion::Passthrough);
    };
    let trimmed = first_arg.trim_start();
    if !trimmed.starts_with('{') {
        return Ok(JsonSpecExpansion::Passthrough);
    }
    if args.len() > 3 {
        emit_json_spec_fix_box(
            cx,
            err,
            env,
            sub,
            "inline JSON spec cannot be mixed with extra CLI flags; put all options inside the JSON object",
            heap,
        )?;
        return Ok(JsonSpecExpansion::ReportedError);
    }
    let alloc = heap.alloc();
    let decoded = match sub {
        "build" => blaze_api::decode_build_spec_json(trimmed, alloc).map(|spec| spec.to_cli_argv_in(alloc)),
        "test" => blaze_api::decode_test_spec_json(trimmed, alloc).map(|spec| spec.to_cli_argv_in(alloc)),
        "run" => blaze_api::decode_run_spec_json(trimmed, alloc).map(|spec| spec.to_cli_argv_in(alloc)),
        "check" => blaze_api::decode_check_spec_json(trimmed, alloc).map(|spec| spec.to_cli_argv_in(alloc)),
        _other => return Ok(JsonSpecExpansion::Passthrough),
    };
    let argv_owned = match decoded {
        Ok(argv) => argv,
        Err(e) => {
            let msg = blaze_own::text::format(cx.frame(), core::format_args!("{e}"));
            emit_json_spec_fix_box(cx, err, env, sub, msg.as_str(), heap)?;
            return Ok(JsonSpecExpansion::ReportedError);
        }
    };
    let slices = with alloc = cx.frame().arena().alloc() {
        let mut slices = guarded::Scratch::with_capacity(argv_owned.len());
        for word in argv_owned.iter() {
            if word.as_str().contains('\0') {
                return Err(JsonSpecError::Usage("inline JSON arguments cannot contain NUL bytes"));
            }
            slices.push(word.as_str());
        }
        slices
    };
    let arg_list = bstd::args::ArgList::from_slices_in(slices.as_slice(), heap.shared());
    Ok(JsonSpecExpansion::Expanded(Args::from_list(arg_list)))
}

pub fn emit_json_spec_fix_box(
    cx: &Cx,
    err: &Out,
    env: Option<&bstd::env::Env>,
    sub: &str,
    detail: &str,
    heap: &'static blaze_own::Heap,
) -> Result<(), JsonSpecError> {
    use blaze_report::frame::{FixBox, FixOption, fix_box, message};

    let example_json = match sub {
        "build" => {
            r#"blaze build '{"packages":["blaze-api"],"emit":"precompiled","profile":"release"}'"#
        }
        "test" => r#"blaze test '{"packages":["blaze-api"],"filter":"dst"}'"#,
        "run" => r#"blaze run '{"packages":["demo"],"bin":"app","args":["--help"]}'"#,
        _other => r#"blaze check '{"packages":["blaze-api"]}'"#,
    };
    let example_repl = match sub {
        "build" => {
            r#"blaze eval 'crates.rdeps("blaze-flow").where(|c| !c.is_proc_macro).build(.{ emit: Precompiled, profile: Release })'"#
        }
        "test" => r#"blaze eval 'crates.named("blaze-*").test(.{ filter: "dst" })'"#,
        _other => r#"blaze eval 'crates.named("blaze-*").check()'"#,
    };

    let caps = diagnostic_caps(env, err, Choice::Auto).map_err(JsonSpecError::Env)?;
    let alloc = heap.alloc();
    let mut rendered = guarded::guard(blaze_own::cap::String::new(), alloc);
    let headline = blaze_own::text::format(cx.frame(), core::format_args!("invalid `{sub}` JSON spec: {detail}"));
    with alloc = alloc { message(&mut rendered.0, blaze_report::Severity::Error, headline.as_str(), &[], caps); }
    let options = [
        FixOption {
            label: "Pass a valid JSON spec",
            file_hint: "",
            command: example_json,
            code_lines: &[],
        },
        FixOption {
            label: if sub == "run" { "Or pass the arguments directly" } else { "Or use `blaze eval`" },
            file_hint: "",
            command: if sub == "run" { "blaze run -p demo --bin app -- --help" } else { example_repl },
            code_lines: &[],
        },
    ];
    with alloc = alloc { fix_box(&mut rendered.0, &FixBox { title: "fix", options: &options }, caps); }
    if !rendered.is_empty() {
        err.write_all(cx, rendered.as_bytes()).map_err(JsonSpecError::Out)?;
    }
    Ok(())
}
