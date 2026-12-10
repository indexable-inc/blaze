//! Shared CLI edge helpers (usage text truncation, `--color` choice, and explicit `bstd::env::Env`
//! reads) shared by lean core `blaze` and sibling tool binaries.

#![blaze::host_glue]

use core::fmt;

use blaze_own::fixed::FixedString;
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
            EnvReadError::Name(err) => write!(f, "{err}"),
            EnvReadError::NotAllowed(err) => write!(f, "{err}"),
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
    struct Capped {
        buf: FixedString<160>,
        truncated: bool,
    }
    impl fmt::Write for Capped {
        fn write_str(&mut self, s: &str) -> fmt::Result {
            if self.truncated {
                return Ok(());
            }
            let room = self.buf.capacity().saturating_sub(self.buf.len());
            if s.len() <= room {
                if self.buf.try_push_str(s).is_err() {
                    self.truncated = true;
                }
                return Ok(());
            }
            self.truncated = true;
            if room >= 3 {
                let mut take = room - 3;
                while take > 0 && !s.is_char_boundary(take) {
                    take -= 1;
                }
                if let Some(prefix) = s.get(..take)
                    && self.buf.try_push_str(prefix).is_ok()
                    && self.buf.try_push_str("...").is_err()
                {
                    return Ok(());
                }
            }
            Ok(())
        }
    }
    let mut out = Capped { buf: FixedString::new(), truncated: false };
    if fmt::write(&mut out, format_args!("{display}")).is_err() {
        out.truncated = true;
    }
    out.buf
}
