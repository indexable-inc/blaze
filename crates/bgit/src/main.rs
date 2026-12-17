//! Thin CLI entry point over `libbgit` (`bgit::run_bgit_to_writers`).

#![forbid(unsafe_code)]

use std::{
    alloc::Global,
    env,
    io::{self, IsTerminal as _, Write as _},
    process::ExitCode,
};

use blaze_own::Erased;

fn main() -> ExitCode {
    let erased = Erased::new(Global);
    let alloc = erased.handle();
    let mut stderr = io::stderr().lock();
    let mut owned_args = Vec::new();
    for arg in env::args_os().skip(1) {
        match arg.into_string() {
            Ok(arg) => owned_args.push(arg),
            Err(_) => {
                if writeln!(stderr, "bgit: expected a UTF-8 command argument").is_err() {
                    return ExitCode::FAILURE;
                }
                return ExitCode::from(2);
            }
        }
    }
    let arg_refs: Vec<&str> = owned_args.iter().map(String::as_str).collect();
    let cwd = match env::current_dir() {
        Ok(path) => path,
        Err(e) => {
            if writeln!(stderr, "bgit: current directory: {e}").is_err() {
                return ExitCode::from(2);
            }
            return ExitCode::FAILURE;
        }
    };
    let use_color = io::stdout().is_terminal();

    let mut stdout = io::stdout().lock();
    let code = bgit::run_bgit_to_writers(&arg_refs, &cwd, use_color, &mut stdout, &mut stderr, alloc);
    ExitCode::from(u8::try_from(code.max(0)).unwrap_or(u8::MAX))
}
