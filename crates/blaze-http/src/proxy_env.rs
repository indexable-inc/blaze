//! Driver: the proxies the process's environment names, read once as a client is made: not
//! part of the core, which is handed them in its [`crate::Config`]. It names `std` for the one
//! ambient read it exists for, `std::env::var_os` of each proxy variable, lending each value to
//! the core's [`Proxies::from_vars`] as a borrowed `&str` from an `OsString` on this stack, so
//! the core never sees std. Which variables, and how they are read, is [`crate::proxy`]'s
//! documentation.

use blaze_own::{EnvView, OsStr, SharedAlloc};

use crate::proxy::{Proxies, ProxyError, Var};

/// The proxies `env` names (the caller's environment handed down, rule 75: nothing read from
/// the process), in `alloc`; an error names the variable that can't be used. `windows` is the
/// target's (`cfg!(windows)` at the caller), which decides whether names are case-folded.
/// Replaces [`from_env`], which reads the process's environment in place.
pub fn from_view<'a>(env: EnvView<'_>, windows: bool, alloc: SharedAlloc<'a>) -> Result<Proxies<'a>, ProxyError> {
    Proxies::from_vars(
        |name, put| {
            let value = env.get(OsStr::from_text(name));
            put(value.map(|value| value.to_str().map_or(Var::NotUnicode, Var::Text)));
        },
        windows,
        alloc,
    )
}

/// The proxies this process's environment names, in `alloc`; an error names the variable that
/// can't be used.
#[allow(
    clippy::disallowed_methods,
    reason = "the proxy variables curl and cargo read, read once where a client is made and handed to it typed"
)]
pub fn from_env<'a>(alloc: SharedAlloc<'a>) -> Result<Proxies<'a>, ProxyError> {
    Proxies::from_vars(
        |name, put| {
            let value = std::env::var_os(name);
            put(value.as_ref().map(|value| value.to_str().map_or(Var::NotUnicode, Var::Text)));
        },
        cfg!(windows),
        alloc,
    )
}
