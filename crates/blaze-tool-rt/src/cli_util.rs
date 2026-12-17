//! Shared CLI edge helpers (usage text truncation, `--color` choice, and explicit `bstd::env::Env`
//! reads) shared by lean core `blaze` and sibling tool binaries.

#![blaze::host_glue]

use core::fmt;

use blaze_own::fixed::{FixedString, TextHead};
use blaze_report::frame::Choice;

/// Why reading a named environment variable from an explicit [`bstd::env::Env`] grant failed.
#[derive(Debug)]
pub enum EnvReadError {
    Name(bstd::env::VarNameError),
    NotAllowed(bstd::env::NotAllowed),
}

impl fmt::Display for EnvReadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EnvReadError::Name(err) => fmt::Display::fmt(err, f),
            EnvReadError::NotAllowed(err) => fmt::Display::fmt(err, f),
        }
    }
}

impl core::error::Error for EnvReadError {}

/// Reads `name` from `env` explicitly (Rule 75): `None` when there is no environment grant or
/// the variable is unset; invalid names or narrowed grants fail loudly (Rule 3).
pub fn env_var<'e>(env: Option<&'e bstd::env::Env>, name: &str) -> Result<Option<&'e str>, EnvReadError> {
    let Some(env) = env else { return Ok(None) };
    let key = bstd::env::VarName::new(name).map_err(EnvReadError::Name)?;
    env.get(&key).map_err(EnvReadError::NotAllowed)
}

/// Resolves the explicit `BLAZE_HOME` override from `env` (`Some(path)` when non-empty).
pub fn blaze_home<'e>(env: Option<&'e bstd::env::Env>) -> Result<Option<&'e str>, EnvReadError> {
    Ok(env_var(env, blaze_paths::env_vars::BLAZE_HOME)?.filter(|val| !val.is_empty()))
}

/// Resolves the user's home directory from `env` (`HOME` on Unix; `HOME` -> `USERPROFILE` ->
/// `LOCALAPPDATA` on Windows).
pub fn user_home<'e>(env: Option<&'e bstd::env::Env>) -> Result<Option<&'e str>, EnvReadError> {
    #[cfg(not(windows))]
    {
        env_var(env, blaze_paths::env_vars::HOME)
    }
    #[cfg(windows)]
    {
        for name in [
            blaze_paths::env_vars::HOME,
            blaze_paths::env_vars::USERPROFILE,
            blaze_paths::env_vars::LOCALAPPDATA,
        ] {
            if let Some(val) = env_var(env, name)? {
                if !val.is_empty() {
                    return Ok(Some(val));
                }
            }
        }
        Ok(None)
    }
}

/// Parses `--color=auto|always|never`.
pub fn choice(word: &str) -> Result<Choice, &'static str> {
    match word {
        "auto" => Ok(Choice::Auto),
        "always" => Ok(Choice::Always),
        "never" => Ok(Choice::Never),
        _ => Err("--color is auto, always or never"),
    }
}

/// Formats a usage diagnostic into a bounded inline [`FixedString<160>`] with UTF-8-safe ellipsis.
pub fn format_usage_text(display: &dyn fmt::Display) -> FixedString<160> {
    let head = TextHead::<160>::shown(&display);
    let mut out = FixedString::new();
    // TextHead bounds both writes. If that invariant changes, return the
    // sticky refusal so callers can still inspect the required capacity.
    let prefix = TextHead::<157>::of(head.kept());
    let parts = if head.is_cut() { [prefix.kept(), "..."] } else { [head.kept(), ""] };
    for part in parts {
        if out.try_push_str(part).is_err() {
            break;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::format_usage_text;

    #[test]
    fn truncation_reserves_the_ellipsis_across_writes() {
        let Ok(prefix) = core::str::from_utf8(&[b'a'; 156]) else { panic!("ASCII prefix") };
        let exact = format_usage_text(&format_args!("{prefix}𐐀"));
        assert!(exact.len() == 160);
        assert!(exact.as_str().ends_with('𐐀'));
        let cut = format_usage_text(&format_args!("{prefix}𐐀{}", 1));
        assert!(cut.as_str().strip_suffix("...") == Some(prefix));
    }
}
