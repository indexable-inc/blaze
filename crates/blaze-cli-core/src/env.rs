//! Shared command-line parsing, diagnostics and environment access.

use alloc::boxed::Box;
use blaze_core::cpu_slots::MachineCpuSlots;
use blaze_report::frame::Choice;
use bstd::mem::Frame;
use core::fmt;
use core::num::NonZeroU32;

pub use blaze_tool_rt::cli_util::{EnvReadError as EnvError, blaze_home, env_var, format_usage_text, user_home};
pub use blaze_tool_rt::home::HomeRoot;

/// One-line experimental notice printed on stderr when running on Windows v0.2.
pub const WINDOWS_EXPERIMENTAL_BANNER: &str =
    "note: Windows support is experimental in v0.2 — please report issues on #1389 or https://discord.gg/KWnzdyJpZ3";

/// Whether `subcommand` emits [`WINDOWS_EXPERIMENTAL_BANNER`] on stderr on Windows hosts.
/// Machine-consumed and installer-hook commands (`__complete`, `rpc`, `mcp`, `toolchain`) stay clean.
pub fn show_windows_banner(subcommand: &str) -> bool {
    !matches!(subcommand, "__complete" | "rpc" | "mcp" | "toolchain" | "sysroot")
}

/// A manifest refusal whose diagnostic outlives the frame used to format it.
#[derive(Debug)]
pub struct ManifestRefused {
    pub why: Box<str>,
}

impl ManifestRefused {
    pub fn of(why: &dyn fmt::Display, frame: &Frame) -> Self {
        let words = blaze_own::text::format(frame, core::format_args!("{why}"));
        Self { why: Box::from(words.as_str()) }
    }
}

impl fmt::Display for ManifestRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // `RunError::Manifest`'s words (blaze-ladder run.rs).
        write!(f, "the package's manifest: {}", self.why)
    }
}

pub fn needs_shell_quote(word: &str) -> bool {
    word.is_empty()
        || !word.bytes().all(|b| {
            b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'/' | b':' | b'@' | b'=' | b'+' | b',')
        })
}

pub fn push_shell_word(out: &mut blaze_own::String<&Frame>, word: &str) {
    if !needs_shell_quote(word) {
        out.push_str(word);
        return;
    }
    out.push('\'');
    for ch in word.chars() {
        if ch == '\'' {
            out.push_str("'\\''");
        } else {
            out.push(ch);
        }
    }
    out.push('\'');
}

pub fn push_shell_arg(out: &mut blaze_own::String<&Frame>, word: &str) {
    out.push(' ');
    push_shell_word(out, word);
}

pub fn parse_power(word: &str) -> Result<blaze_core::cores::PowerMode, &'static str> {
    blaze_core::cores::PowerMode::parse(word).ok_or("--power takes auto, eco, or max")
}

/// The worker budget and any machine CPU slots held for its lifetime.
#[must_use = "keep the lease alive while its workers are running"]
pub struct SwarmWorkerLease {
    pub workers: NonZeroU32,
    _slots: Option<MachineCpuSlots>,
}

impl SwarmWorkerLease {
    /// Simulated runs and hosts without CPU slot locks use the requested budget.
    pub fn unreserved(workers: NonZeroU32) -> Self {
        Self { workers, _slots: None }
    }

    pub fn reserved(slots: MachineCpuSlots) -> Self {
        Self { workers: slots.count(), _slots: Some(slots) }
    }
}

pub fn color_choice(word: &str) -> Option<Choice> {
    match blaze_tool_rt::cli_util::choice(word) {
        Ok(choice) => Some(choice),
        Err(_) => None,
    }
}

pub fn telemetry_level(args: &bstd::args::Args) -> bstd::telemetry::Level {
    match args.each().skip(2).take_while(|arg| *arg != "--").any(|arg| arg == "--stats") {
        true => bstd::telemetry::Level::Spans,
        false => bstd::telemetry::Level::Totals,
    }
}

/// `text` copied into `frame`, held as long as it is.
pub fn held_str<'f>(text: &str, frame: &'f Frame) -> &'f str {
    frame.alloc_str(text)
}
