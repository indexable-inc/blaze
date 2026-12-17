use bstd::{Cx, args::Args, clock::Clock, env::Env, fs::Fs, out::Out};

pub(crate) fn maybe_warn_outdated_blaze(
    cx: &Cx, args: &Args, fs: &Fs, env: Option<&Env>, clock: &Clock, err: &Out,
) {
    blaze_cli_cmd::env_cmd::maybe_warn_outdated_blaze(
        cx, args, fs, env, clock, err, crate::BLAZE_VERSION,
    );
}
