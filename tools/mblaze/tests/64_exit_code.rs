// Preserve the status through the native C entry point.
use std::process::ExitCode;

fn status(ok: bool) -> ExitCode {
    if ok { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}

fn main() -> ExitCode {
    let _ = status(true);
    ExitCode::from(17)
}
