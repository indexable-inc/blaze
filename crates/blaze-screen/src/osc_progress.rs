//! Shared OSC 9;4 native terminal progress bar detection and zero-allocation encoder
//! (`#![no_std]`, `#![forbid(unsafe_code)]`, sans-IO).
//!
//! One home (Rule 30) shared by `blaze check`, `blaze build`, `blaze run`, and `blaze test`:
//! - Detects terminals that render native progress bars in the tab/title/window chrome
//!   (`GHOSTTY_RESOURCES_DIR`, `TERM_PROGRAM=ghostty`, `TERM=xterm-ghostty`, `WT_SESSION`,
//!   `TERM_PROGRAM=WezTerm`, `TERM_PROGRAM=iTerm.app`, `KITTY_WINDOW_ID`, `TERM=xterm-kitty`,
//!   `ConEmuANSI=ON`), strictly gated off on non-TTY, `NO_COLOR`, `CI`, `TF_BUILD`,
//!   `TERM=dumb`, and `BLAZE_UI=plain`.
//! - Encodes exact ConEmu / Ghostty OSC 9;4 sequences:
//!   - Clear: `\x1b]9;4;0\x07`
//!   - Normal: `\x1b]9;4;1;<0..=100>\x07`
//!   - Error: `\x1b]9;4;2;<0..=100>\x07`
//!   - Indeterminate: `\x1b]9;4;3\x07`
//!   - Paused: `\x1b]9;4;4;<0..=100>\x07`
//!   With optional tmux DCS passthrough (`\x1bPtmux;\x1b...\x1b\\`).

pub use blaze_report::terminal::{Progress as OscProgress, write_osc_progress};

/// Raw OSC 9;4 clear sequence (`\x1b]9;4;0\x07`) for signal handlers, panic hooks, and `Drop` guards.
pub const OSC_PROGRESS_CLEAR: &[u8] = b"\x1b]9;4;0\x07";

/// Whether the terminal environment supports OSC 9;4 native progress bars (direct, outside tmux).
///
/// Pure over `var` and `is_tty`: strictly returns `false` off a TTY, or under `NO_COLOR`, `CI`,
/// `TF_BUILD`, `TERM=dumb`, `BLAZE_UI=plain`, or inside a multiplexer (`TMUX` / `STY` / `TERM=tmux*` /
/// `TERM=screen*`). Use [`supports_osc_progress_with_tmux`] when tmux passthrough is configured.
pub fn supports_osc_progress<S: AsRef<str>>(var: impl Fn(&str) -> Option<S>, is_tty: bool) -> bool {
    supports_osc_progress_with_tmux(var, is_tty, false)
}

/// Like [`supports_osc_progress`], additionally allowing OSC 9;4 inside tmux when
/// `tmux_passthrough` is `true`.
pub fn supports_osc_progress_with_tmux<S: AsRef<str>>(
    var: impl Fn(&str) -> Option<S>,
    is_tty: bool,
    tmux_passthrough: bool,
) -> bool {
    if !crate::caps::live(&var, is_tty) {
        return false;
    }
    let is_eq = |name: &str, value: &str| var(name).is_some_and(|it| it.as_ref() == value);
    let is_nonempty = |name: &str| var(name).is_some_and(|it| !it.as_ref().is_empty());
    if is_nonempty("NO_COLOR") {
        return false;
    }

    let term = var("TERM");
    let term_str = term.as_ref().map_or("", AsRef::as_ref);
    let tmux = is_nonempty("TMUX") || term_str.starts_with("tmux");
    if is_nonempty("STY") || (!tmux && term_str.starts_with("screen")) || (tmux && !tmux_passthrough) {
        return false;
    }

    let program = var("TERM_PROGRAM");
    let program_str = program.as_ref().map_or("", AsRef::as_ref);

    is_nonempty("GHOSTTY_RESOURCES_DIR")
        || program_str == "ghostty"
        || term_str == "xterm-ghostty"
        || is_nonempty("WT_SESSION")
        || program_str == "WezTerm"
        || program_str == "iTerm.app"
        || is_nonempty("KITTY_WINDOW_ID")
        || term_str == "xterm-kitty"
        || is_eq("ConEmuANSI", "ON")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::LineBuf;

    fn env_of(pairs: &'static [(&'static str, &'static str)]) -> impl Fn(&str) -> Option<&'static str> {
        move |name: &str| pairs.iter().find(|(k, _)| *k == name).map(|(_, v)| *v)
    }

    #[test]
    fn osc94_detection_enables_supported_terminals_and_gates_off_non_tty_ci_and_no_color() {
        // Supported terminals on a TTY -> enabled.
        assert!(supports_osc_progress(env_of(&[("GHOSTTY_RESOURCES_DIR", "/Applications/Ghostty.app/Contents/Resources")]), true));
        assert!(supports_osc_progress(env_of(&[("TERM_PROGRAM", "ghostty")]), true));
        assert!(supports_osc_progress(env_of(&[("TERM", "xterm-ghostty")]), true));
        assert!(supports_osc_progress(env_of(&[("WT_SESSION", "1234-5678")]), true));
        assert!(supports_osc_progress(env_of(&[("TERM_PROGRAM", "WezTerm")]), true));
        assert!(supports_osc_progress(env_of(&[("TERM_PROGRAM", "iTerm.app")]), true));
        assert!(supports_osc_progress(env_of(&[("KITTY_WINDOW_ID", "1")]), true));
        assert!(supports_osc_progress(env_of(&[("TERM", "xterm-kitty")]), true));
        assert!(supports_osc_progress(env_of(&[("ConEmuANSI", "ON")]), true));

        // Unknown / basic terminal -> off.
        assert!(!supports_osc_progress(env_of(&[("TERM", "xterm-256color")]), true));
        assert!(!supports_osc_progress(env_of(&[]), true));

        // Non-TTY, NO_COLOR, CI, TF_BUILD, TERM=dumb, BLAZE_UI=plain -> strictly OFF even on Ghostty.
        assert!(!supports_osc_progress(env_of(&[("TERM_PROGRAM", "ghostty")]), false));
        assert!(!supports_osc_progress(env_of(&[("GHOSTTY_RESOURCES_DIR", "/r"), ("NO_COLOR", "1")]), true));
        assert!(!supports_osc_progress(env_of(&[("TERM_PROGRAM", "ghostty"), ("CI", "true")]), true));
        assert!(!supports_osc_progress(env_of(&[("TERM_PROGRAM", "ghostty"), ("TF_BUILD", "1")]), true));
        assert!(!supports_osc_progress(env_of(&[("TERM_PROGRAM", "ghostty"), ("TERM", "dumb")]), true));
        assert!(!supports_osc_progress(env_of(&[("TERM_PROGRAM", "ghostty"), ("BLAZE_UI", "plain")]), true));

        // CI=0 does not disable progress.
        assert!(supports_osc_progress(env_of(&[("TERM_PROGRAM", "ghostty"), ("CI", "0")]), true));

        // tmux blocks unless passthrough is enabled.
        assert!(!supports_osc_progress(env_of(&[("TERM_PROGRAM", "ghostty"), ("TMUX", "/tmp/tmux-1000")]), true));
        assert!(supports_osc_progress_with_tmux(env_of(&[("TERM_PROGRAM", "ghostty"), ("TMUX", "/tmp/tmux-1000")]), true, true));
        assert!(!supports_osc_progress(env_of(&[("TERM_PROGRAM", "ghostty"), ("STY", "123.screen")]), true));
        assert!(!supports_osc_progress_with_tmux(
            env_of(&[("TERM_PROGRAM", "ghostty"), ("STY", "123.screen")]), true, true,
        ));
        assert!(!supports_osc_progress_with_tmux(
            env_of(&[("TERM_PROGRAM", "ghostty"), ("TERM", "screen-256color")]), true, true,
        ));
        assert!(supports_osc_progress_with_tmux(
            env_of(&[("TERM_PROGRAM", "ghostty"), ("TERM", "screen-256color"), ("TMUX", "/tmp/tmux")]),
            true,
            true,
        ));
        assert!(supports_osc_progress(env_of(&[("TERM_PROGRAM", "ghostty"), ("STY", "")]), true));
    }

    #[test]
    fn osc94_emission_formats_all_states_and_clears_cleanly() {
        let mut buf = LineBuf::<256>::new();

        // Disabled -> zero bytes.
        write_osc_progress(&mut buf, OscProgress::Normal(50), false, false).expect("fit");
        assert!(buf.as_str().is_empty());

        // Indeterminate pulse.
        write_osc_progress(&mut buf, OscProgress::Indeterminate, true, false).expect("fit");
        assert_eq!(buf.as_str(), "\x1b]9;4;3\x07");

        // Normal (clamped to 100).
        let mut buf = LineBuf::<256>::new();
        write_osc_progress(&mut buf, OscProgress::Normal(63), true, false).expect("fit");
        assert_eq!(buf.as_str(), "\x1b]9;4;1;63\x07");
        let mut buf = LineBuf::<256>::new();
        write_osc_progress(&mut buf, OscProgress::Normal(150), true, false).expect("fit");
        assert_eq!(buf.as_str(), "\x1b]9;4;1;100\x07");

        // Error state.
        let mut buf = LineBuf::<256>::new();
        write_osc_progress(&mut buf, OscProgress::Error(42), true, false).expect("fit");
        assert_eq!(buf.as_str(), "\x1b]9;4;2;42\x07");

        // Clear state (always emitted on exit / Ctrl-C).
        let mut buf = LineBuf::<256>::new();
        write_osc_progress(&mut buf, OscProgress::Clear, true, false).expect("fit");
        assert_eq!(buf.as_bytes(), OSC_PROGRESS_CLEAR);

        // Tmux passthrough wrapping.
        let mut buf = LineBuf::<256>::new();
        write_osc_progress(&mut buf, OscProgress::Clear, true, true).expect("fit");
        assert_eq!(buf.as_str(), "\x1bPtmux;\x1b\x1b]9;4;0\x07\x1b\\");
    }
}
