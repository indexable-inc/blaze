//! Thin CLI entry point over `libbgit` (`bgit::run_bgit_to_writers`).

#![feature(allocator_api)]
#![forbid(unsafe_code)]

use std::{
    alloc::Global,
    env,
    io::{self, IsTerminal as _, Write as _},
    process::ExitCode,
};

use blaze_git::guarded::Scratch;
use blaze_own::Erased;

fn main() -> ExitCode {
    let erased = Erased::new(Global);
    let alloc = erased.handle();
    let mut stderr = io::stderr().lock();
    let mut owned_args = Scratch::new_in(alloc);
    for arg in env::args_os().skip(1) {
        match arg.into_string() {
            Ok(arg) => owned_args.push_in(arg),
            Err(_) => {
                if writeln!(stderr, "bgit: expected a UTF-8 command argument").is_err() {
                    return ExitCode::FAILURE;
                }
                return ExitCode::from(2);
            }
        }
    }
    let mut arg_refs = Scratch::with_capacity_in(owned_args.len(), alloc);
    for arg in &owned_args {
        arg_refs.push_in(arg.as_str());
    }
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
