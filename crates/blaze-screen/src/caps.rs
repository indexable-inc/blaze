//! What the terminal is, as the driver found it ([`Caps`]), and the two answers its variables
//! give ([`live`], [`unicode`]). The driver reads the environment and hands each variable in
//! through `var`; nothing here reads it in place, and nothing here allocates.

/// What the terminal is, as the driver found it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Caps {
    /// A terminal a line can be redrawn on. Off (a pipe, a file, CI, a dumb terminal) nothing
    /// live is drawn.
    pub live: bool,
    pub cols: u16,
    pub rows: u16,
    /// Glyphs outside ASCII are drawn.
    pub unicode: bool,
}

impl Caps {
    /// A pipe.
    pub const PIPE: Caps = Caps { live: false, cols: 0, rows: 0, unicode: false };

    /// Whether the terminal is live and large enough (`cols >= 60 && rows >= 14`) for the
    /// full-screen alt-screen dashboard rather than the compact inline fallback.
    pub const fn supports_alt_screen(self) -> bool {
        self.live && self.cols >= 60 && self.rows >= 14
    }
}

/// Whether the full-screen alt-screen dashboard is allowed by the environment: `is_live` must
/// be true and `BLAZE_UI` must not opt out via `"plain"` or `"inline"`.
pub fn alt_screen<S: AsRef<str>>(var: impl Fn(&str) -> Option<S>, is_live: bool) -> bool {
    let is = |name: &str, value: &str| var(name).is_some_and(|it| it.as_ref() == value);
    is_live && !is("BLAZE_UI", "plain") && !is("BLAZE_UI", "inline")
}

/// Whether a line is redrawn on the stream: it is a `terminal`, not a dumb one, not a CI
/// worker's (which may hand out a pseudo-terminal whose log is read as text), and
/// `BLAZE_UI=plain` does not ask for lines. `var` reads the environment for the caller, in
/// whatever owned or borrowed text the caller holds it.
pub fn live<S: AsRef<str>>(var: impl Fn(&str) -> Option<S>, terminal: bool) -> bool {
    terminal && interactive_env(&var) && !var("BLAZE_UI").is_some_and(|v| v.as_ref() == "plain")
}

pub(super) fn interactive_env<S: AsRef<str>>(var: &impl Fn(&str) -> Option<S>) -> bool {
    let set = |name: &str| var(name).is_some_and(|v| !matches!(v.as_ref(), "" | "false" | "0"));
    !var("TERM").is_some_and(|v| v.as_ref() == "dumb") && !set("CI") && !set("TF_BUILD")
}

/// Whether the terminal draws glyphs outside ASCII, as its locale says (`LC_ALL`, then
/// `LC_CTYPE`, then `LANG`, the first that is set and not empty).
pub fn unicode<S: AsRef<str>>(var: impl Fn(&str) -> Option<S>) -> bool {
    for name in ["LC_ALL", "LC_CTYPE", "LANG"] {
        if let Some(it) = var(name) {
            let it = it.as_ref();
            if !it.is_empty() {
                return names_utf8(it.as_bytes());
            }
        }
    }
    false
}

/// `locale` names UTF-8 (`utf-8` or `utf8`, in any case).
fn names_utf8(locale: &[u8]) -> bool {
    let holds = |word: &[u8]| locale.windows(word.len()).any(|at| at.eq_ignore_ascii_case(word));
    holds(b"utf-8") || holds(b"utf8")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_locale_names_utf8_in_any_case() {
        let env = |pairs: &'static [(&'static str, &'static str)]| {
            move |name: &str| pairs.iter().find(|(key, _)| *key == name).map(|(_, value)| *value)
        };
        assert!(unicode(env(&[("LANG", "en_US.UTF-8")])));
        assert!(unicode(env(&[("LC_ALL", "C.utf8")])));
        // The first that is set and not empty decides.
        assert!(!unicode(env(&[("LC_ALL", "C"), ("LANG", "en_US.UTF-8")])));
        assert!(unicode(env(&[("LC_ALL", ""), ("LANG", "en_US.UTF-8")])));
        assert!(!unicode(env(&[])));
        assert!(live(env(&[("TERM", "xterm")]), true));
        assert!(!live(env(&[("TERM", "dumb")]), true));
        assert!(!live(env(&[("CI", "1")]), true));
        assert!(live(env(&[("CI", "0")]), true));
        assert!(!live(env(&[("BLAZE_UI", "plain")]), true));
        assert!(!live(env(&[]), false));
        assert!(alt_screen(env(&[]), true));
        assert!(!alt_screen(env(&[("BLAZE_UI", "inline")]), true));
        assert!(!alt_screen(env(&[("BLAZE_UI", "plain")]), true));
        assert!(!alt_screen(env(&[]), false));
        assert!(Caps { live: true, cols: 60, rows: 14, unicode: true }.supports_alt_screen());
        assert!(!Caps { live: true, cols: 59, rows: 14, unicode: true }.supports_alt_screen());
        assert!(!Caps { live: true, cols: 60, rows: 13, unicode: true }.supports_alt_screen());
        assert!(!Caps::PIPE.supports_alt_screen());
    }
}
