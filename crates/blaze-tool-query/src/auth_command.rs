//! Explicit local Code DB login and logout.
use blaze_tool_rt::auth::{
    AuthError, BLAZE_CODE_DB_URL_VAR, BLAZE_TOKEN_VAR, OrgCodeDbAuth, clear_auth_json, save_auth_json,
};
use blaze_tool_rt::cli_util::env_var;
use blaze_tool_rt::entry::print_help;
use blaze_tool_rt::home::HomeRoot;
use bstd::{
    args::Args, cli::ParseOutcome, cx::Cx, entry::Status, env::Env, fs::Fs,
    out::Out, rng::Rng,
};

use crate::CliError;

pub(crate) fn run_login(
    cx: &Cx, args: &Args, fs: &Fs, env: Option<&Env>, rng: &mut Rng, out: &Out,
) -> Result<Status, CliError> {
    let erased = blaze_own::Erased::new(cx.frame());
    match blaze_tool_rt::entry::parse::<crate::AuthError>(args, erased.handle()) {
        Ok(ParseOutcome::Matched(ref parsed)) => {
            let url = match parsed.opt("url") {
                Some(url) => Some(url),
                None => env_var(env, BLAZE_CODE_DB_URL_VAR)?,
            }.ok_or_else(|| CliError::Usage("blaze login requires --url or BLAZE_CODE_DB_URL"))?;
            let org = parsed.opt("org").ok_or_else(|| CliError::Usage("blaze login requires --org"))?;
            let token = match parsed.opt("token") {
                Some(token) => Some(token),
                None => env_var(env, BLAZE_TOKEN_VAR)?,
            }.ok_or_else(|| CliError::Usage("blaze login requires --token or BLAZE_TOKEN"))?;
            let auth = OrgCodeDbAuth::new(url, org, token).map_err(CliError::Tool)?;
            let home = HomeRoot::from_env(env)?.ok_or(CliError::Tool(AuthError::NoHome))?
                .open_private(cx, fs).map_err(|error| CliError::Tool(AuthError::Home(error)))?;
            save_auth_json(cx, &home, &auth, rng, cx.frame()).map_err(CliError::Tool)?;
            out.line(cx, format_args!("Logged in to {} (org {})", auth.display_url(), auth.display_org()))?;
            Ok(Status::OK)
        }
        Ok(ParseOutcome::Help { .. }) => print_help(cx, Some("login"), out),
        Ok(ParseOutcome::Version { name, version }) => {
            out.line(cx, format_args!("{name} {version}"))?;
            Ok(Status::OK)
        }
        // Parser diagnostics can quote unrecognized arguments, including a misplaced token.
        Err(_) => Err(CliError::Usage("usage: blaze login --org <ORG> [--url <URL>] [--token <TOKEN>]")),
    }
}

pub(crate) fn run_logout(
    cx: &Cx, args: &Args, fs: &Fs, env: Option<&Env>, out: &Out,
) -> Result<Status, CliError> {
    let erased = blaze_own::Erased::new(cx.frame());
    match blaze_tool_rt::entry::parse::<crate::AuthError>(args, erased.handle()) {
        Ok(ParseOutcome::Matched(_)) => {
            let home = HomeRoot::from_env(env)?.ok_or(CliError::Tool(AuthError::NoHome))?
                .open_private(cx, fs).map_err(|error| CliError::Tool(AuthError::Home(error)))?;
            clear_auth_json(cx, &home).map_err(CliError::Tool)?;
            out.line(cx, "Logged out of the Org Code DB")?;
            Ok(Status::OK)
        }
        Ok(ParseOutcome::Help { .. }) => print_help(cx, Some("logout"), out),
        Ok(ParseOutcome::Version { name, version }) => {
            out.line(cx, format_args!("{name} {version}"))?;
            Ok(Status::OK)
        }
        Err(_) => Err(CliError::Usage("usage: blaze logout")),
    }
}

#[cfg(test)]
#[test]
fn login_redacts_secrets_and_logout_clears_saved_credentials() {
    use core::time::Duration;
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::TASK_FRAME;

    const SENTINEL_TOKEN: &str = "blz_tok_SECRET_DO_NOT_LEAK_9f8e7d6c";
    // Verify `run_login` stdout never prints the secret token.
    let mut world = SimWorld::new(33, Limits::USUAL);
    world.args = [
        "blaze",
        "login",
        "--url",
        "https://pkg.ix.dev/orgs/acme",
        "--org",
        "acme",
        "--token",
        SENTINEL_TOKEN,
    ]
    .into_iter()
    .map(Into::into)
    .collect();
    world.env.push(("HOME".into(), "/home".into()));
    let sim_io = Io::simulated(world);
    let Ok(sim_cx) = sim_io.cx(Duration::from_secs(30), TASK_FRAME) else { panic!("sim cx") };
    let Ok(sim_args) = sim_io.need_args() else { panic!("args") };
    let Ok(sim_fs) = sim_io.need_fs() else { panic!("fs") };
    let sim_env = sim_io.env();
    let Ok(mut sim_rng) = sim_io.need_rng() else { panic!("rng") };
    let Ok(sim_out) = sim_io.need_out() else { panic!("out") };
    let Ok(status) = run_login(&sim_cx, &sim_args, &sim_fs, sim_env.as_ref(), &mut sim_rng, &sim_out) else { panic!("run_login") };
    assert_eq!(status, Status::OK);
    let Some(bytes) = sim_io.script(|host| host.out.clone()) else { panic!("sim stdout") };
    let Ok(printed) = core::str::from_utf8(&bytes) else { panic!("utf8") };
    assert!(printed.contains("acme"));
    assert!(!printed.contains("SECRET_DO_NOT_LEAK"));
    assert!(!printed.contains("blz_tok_"));

    use blaze_tool_rt::auth::resolve_opt_in_code_db_auth;
    let resolve = || {
        match resolve_opt_in_code_db_auth(&sim_cx, &sim_fs, sim_env.as_ref(), None, sim_cx.frame()) {
            Ok(auth) => auth,
            Err(_) => panic!("resolve saved credentials"),
        }
    };
    assert!(resolve().is_some());
    let logout = Args::from_list(bstd::args::ArgList::from_slices_in(
        &["blaze", "logout"], blaze_own::testing::heap().shared(),
    ));
    assert!(matches!(
        run_logout(&sim_cx, &logout, &sim_fs, None, &sim_out),
        Err(CliError::Tool(AuthError::NoHome))
    ));
    assert!(resolve().is_some());
    for _ in 0..2 {
        let result = run_logout(&sim_cx, &logout, &sim_fs, sim_env.as_ref(), &sim_out);
        assert!(matches!(result, Ok(Status::OK)), "logout");
        assert!(resolve().is_none());
    }
}
