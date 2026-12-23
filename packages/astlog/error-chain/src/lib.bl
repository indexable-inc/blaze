//! Operator-facing rendering for a Rust error and its source chain, and the command-line reader
//! ([`args`]) whose refusals it renders: the two ends of a command the person runs.
#![forbid(unsafe_code)]

use std::fmt::{self, Write as _};
use std::io::Write as _;

pub mod args;

const MAX_CAUSES: usize = 64;
const MAX_BYTES: usize = 64 * 1024;

struct Diagnostic(String);

impl fmt::Write for Diagnostic {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let mut end = MAX_BYTES - self.0.len();
        if text.len() <= end {
            self.0.push_str(text);
            return Ok(());
        }
        while !text.is_char_boundary(end) {
            end -= 1;
        }
        self.0.push_str(text.get(..end).ok_or(fmt::Error)?);
        Err(fmt::Error)
    }
}

/// Render `error: source: deeper source` without internal type or backtrace
/// noise. Bound both cyclic source chains and oversized individual messages.
#[must_use]
pub fn format(error: &(dyn std::error::Error + 'static)) -> String {
    let mut message = Diagnostic(String::new());
    let mut cause = error;
    for depth in 0..MAX_CAUSES {
        let separator = if depth == 0 { "" } else { ": " };
        if write!(message, "{separator}{cause}").is_err() {
            message.0.push_str("…");
            return message.0;
        }
        let Some(next) = cause.source() else { return message.0 };
        cause = next;
    }
    message.0.push_str(": …");
    message.0
}

/// Run a CLI body, render any chained error with its command prefix, and
/// return the conventional process exit code.
pub fn main<E>(prefix: &str, run: impl FnOnce() -> Result<(), E>) -> std::process::ExitCode
where
    E: std::error::Error + 'static,
{
    match run() {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(error) => {
            // Even when stderr is closed, preserve the command's failure status.
            let _diagnostic = writeln!(std::io::stderr().lock(), "{prefix}: {}", format(&error));
            std::process::ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::format;

    #[derive(Debug)]
    struct Cycle;

    impl std::fmt::Display for Cycle {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("loop")
        }
    }

    impl std::error::Error for Cycle {
        fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
            Some(self)
        }
    }

    #[test]
    fn truncates_cycles_and_large_unicode_messages() {
        assert_eq!(format(&Cycle), "loop: ".repeat(super::MAX_CAUSES) + "…");
        let error = std::io::Error::new(std::io::ErrorKind::Other, "界".repeat(super::MAX_BYTES));
        let message = format(&error);
        assert!(message.ends_with('…'));
        assert!(message.len() <= super::MAX_BYTES + '…'.len_utf8());
    }

    #[derive(Debug)]
    struct Layer {
        message: &'static str,
        source: Option<Box<Self>>,
    }

    impl std::fmt::Display for Layer {
        fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            formatter.write_str(self.message)
        }
    }

    impl std::error::Error for Layer {
        fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
            self.source.as_deref().map(|source| source as _)
        }
    }

    #[test]
    fn renders_every_source_in_order() {
        let error = Layer {
            message: "outer",
            source: Some(Box::new(Layer {
                message: "middle",
                source: Some(Box::new(Layer { message: "leaf", source: None })),
            })),
        };

        assert_eq!(format(&error), "outer: middle: leaf");
    }
}
