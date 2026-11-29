//! The command whose work the status line shows.

/// The command whose build this is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Command {
    Build,
    Check,
    Run,
    Test,
    /// `doc`, `bench`, any other command that builds: shown as a build.
    Other,
}

impl Command {
    pub const fn word(self) -> &'static str {
        match self {
            Command::Build | Command::Other => "build",
            Command::Check => "check",
            Command::Run => "run",
            Command::Test => "test",
        }
    }
}
