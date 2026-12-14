//! The Rust caller supplies return storage and runs Termination::report.
fn main() -> std::process::ExitCode {
    std::process::ExitCode::from(42u8)
}
