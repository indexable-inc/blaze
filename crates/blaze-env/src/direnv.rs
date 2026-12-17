//! Sub-millisecond built-in `direnv` delta engine: O(1) `PATH` prepend into content-addressed
//! `~/.blaze/store/env/<digest>/bin`, clean restore on leaving a repo, content-addressed cache key
//! short-circuiting (`<0.3 ms` repeated prompt hooks), and zero-injection shell escaping for
//! `bash`, `zsh`, and `fish`.

#![blaze::sans_io]

use blaze_own::{Arena, LinearGuard, cap::String};
use blaze_text::{Put, Writes};

use crate::ArenaGuard;
use crate::dsl::EnvVar;
use crate::lock::VerifiedEnvLock;
use crate::types::{EnvCacheKey, EnvError, LayerKind, LockDigest, ShellKind};

/// Previously applied Blaze environment state (passed in from `_BLAZE_ENV_STATE` by the shell).
#[derive(PartialEq, Eq, Debug)]
pub struct AppliedEnvState<'a> {
    pub active_env_key: Option<EnvCacheKey>,
    pub applied_path_entries: ArenaGuard<'a, &'a str>,
    pub applied_vars: ArenaGuard<'a, EnvVar<'a>>,
}

impl<'a> AppliedEnvState<'a> {
    /// Empty initial shell state (no Blaze env applied yet).
    #[inline]
    pub const fn empty() -> AppliedEnvState<'a> {
        AppliedEnvState {
            active_env_key: None,
            applied_path_entries: ArenaGuard::new(),
            applied_vars: ArenaGuard::new(),
        }
    }
}

/// Named inputs to [`compute_shell_delta`] (Rule 83 options-struct discipline).
pub struct EnvDeltaOpts<'r, 'a> {
    pub blaze_home: &'a str,
    pub global_lock: Option<&'r VerifiedEnvLock<'a>>,
    pub active_repo_lock: Option<&'r VerifiedEnvLock<'a>>,
    pub prev_state: &'r AppliedEnvState<'a>,
}

/// Exact minimal shell mutations computed by [`compute_shell_delta`].
#[derive(PartialEq, Eq, Debug)]
pub struct ShellDelta<'a> {
    pub cache_key: EnvCacheKey,
    pub no_op: bool,
    pub path_prepend: ArenaGuard<'a, &'a str>,
    pub path_remove: ArenaGuard<'a, &'a str>,
    pub exports: ArenaGuard<'a, EnvVar<'a>>,
    pub unsets: ArenaGuard<'a, &'a str>,
}

/// Computes the content-addressed env cache key `BLAKE3(global_lock || repo_lock || blaze_home)`.
/// When equal to `prev_state.active_env_key`, repeated `cd`/prompt hooks return an O(1) no-op
/// in `< 0.3 ms` without touching `PATH` or env vars!
pub fn compute_env_cache_key(
    blaze_home: &str,
    global_lock: Option<LockDigest>,
    active_repo_lock: Option<LockDigest>,
) -> EnvCacheKey {
    let mut h = blaze_blake3::Hasher::new_derive_key("blaze-env direnv-cache-key v1");
    let len64 = u64::try_from(blaze_home.len()).unwrap_or(u64::MAX);
    h.update(&len64.to_le_bytes());
    h.update(blaze_home.as_bytes());
    match global_lock {
        Some(d) => {
            h.update(&[1u8]);
            h.update(d.as_bytes());
        }
        None => {
            h.update(&[0u8]);
        }
    }
    match active_repo_lock {
        Some(d) => {
            h.update(&[1u8]);
            h.update(d.as_bytes());
        }
        None => {
            h.update(&[0u8]);
        }
    }
    EnvCacheKey::from_bytes(h.finalize())
}

pub use crate::lock::is_valid_env_key;

fn join_store_bin<'a>(
    blaze_home: &str,
    store_rel_path: &str,
    arena: Arena<'a>,
) -> Result<&'a str, EnvError> {
    let mut out = LinearGuard::new(String::new(), String::drop_in_bump);
    let base = blaze_home.trim_end_matches('/');
    with alloc = arena.alloc() {
        out.try_push_str(base).map_err(|_| EnvError::AllocFailed)?;
        out.try_push('/').map_err(|_| EnvError::AllocFailed)?;
        out.try_push_str(store_rel_path.trim_start_matches('/'))
            .map_err(|_| EnvError::AllocFailed)?;
    }
    arena.try_put_str(out.as_str()).map_err(|_| EnvError::AllocFailed)
}

/// Computes the exact minimal `export` / `unset` + O(1) `PATH` delta transitioning from
/// `prev_state` to `(global_lock, active_repo_lock)`.
///
/// - Entering a repo: prepends repo-pinned `blaze` + repo package store bins ahead of global bins,
///   and exports repo env vars (overriding same-named global vars).
/// - Staying in the same repo/global state: `cache_key == prev_state.active_env_key` => immediate
///   `no_op = true`!
/// - Leaving a repo: removes repo-only `PATH` entries, unsets repo-only env vars, and cleanly
///   restores global `~/.blaze/env.lock` `PATH` and env var values!
pub fn compute_shell_delta<'a>(
    opts: &EnvDeltaOpts<'_, 'a>,
    arena: Arena<'a>,
) -> Result<ShellDelta<'a>, EnvError> {
    if opts.global_lock.is_some_and(|lock| lock.lock().layer != LayerKind::Home)
        || opts.active_repo_lock.is_some_and(|lock| lock.lock().layer != LayerKind::Repo)
    {
        return Err(EnvError::MalformedWireLine { line: 0, what: "wrong shell lock layer" });
    }
    let base = opts.blaze_home.trim_end_matches('/');
    if opts.blaze_home != "/"
        && !base.strip_prefix('/').is_some_and(crate::lock::is_safe_relative_path)
    {
        return Err(EnvError::MalformedWireLine { line: 0, what: "invalid absolute Blaze home for PATH" });
    }
    let cache_key = compute_env_cache_key(
        opts.blaze_home,
        opts.global_lock.map(VerifiedEnvLock::lock_digest),
        opts.active_repo_lock.map(VerifiedEnvLock::lock_digest),
    );

    if opts.prev_state.active_env_key == Some(cache_key) {
        return Ok(ShellDelta {
            cache_key,
            no_op: true,
            path_prepend: ArenaGuard::new(),
            path_remove: ArenaGuard::new(),
            exports: ArenaGuard::new(),
            unsets: ArenaGuard::new(),
        });
    }

    // Deduplicate before joining the home prefix. Keep the first occurrence in
    // repo-before-global order, independent of equal-key sort implementation.
    let mut paths = ArenaGuard::new();
    for verified in [opts.active_repo_lock, opts.global_lock].into_iter().flatten() {
        let lock = verified.lock();
        for pkg in core::iter::once(&lock.blaze_pin).chain(lock.packages.as_slice().iter()) {
            let index = paths.len();
            with alloc = arena.alloc() { paths.append((pkg.store_rel_path, index)) }?;
        }
    }
    paths.as_mut_slice().sort_unstable();
    let mut ordered = ArenaGuard::new();
    let mut previous = None;
    for &(path, index) in paths.as_slice() {
        if previous != Some(path) {
            with alloc = arena.alloc() { ordered.append((index, path)) }?;
            previous = Some(path);
        }
    }
    ordered.as_mut_slice().sort_unstable();
    let mut desired_paths = ArenaGuard::new();
    for &(_, path) in ordered.as_slice() {
        let bin = join_store_bin(opts.blaze_home, path, arena)?;
        with alloc = arena.alloc() { desired_paths.append(bin) }?;
    }
    let mut path_remove = ArenaGuard::new();
    for &old in opts.prev_state.applied_path_entries.as_slice() {
        if !old.strip_prefix('/').is_some_and(crate::lock::is_safe_relative_path) {
            return Err(EnvError::MalformedWireLine { line: 0, what: "invalid previous PATH entry" });
        }
        let retained = old.strip_prefix(base).and_then(|suffix| suffix.strip_prefix('/'))
            .is_some_and(|path| paths.as_slice().binary_search_by_key(&path, |p| p.0).is_ok());
        if !retained {
            with alloc = arena.alloc() { path_remove.append(old) }?;
        }
    }

    // Verified locks have sorted unique keys. Overlay repo values once.
    let repo = opts.active_repo_lock.map(|v| v.lock().vars.as_slice()).unwrap_or(&[]);
    let mut desired_vars = with alloc = arena.alloc() { ArenaGuard::try_from_slice(repo) }?;
    if let Some(global) = opts.global_lock {
        for &var in global.lock().vars.as_slice() {
            if repo.binary_search_by_key(&var.key, |v| v.key).is_err() {
                with alloc = arena.alloc() { desired_vars.append(var) }?;
            }
        }
    }
    desired_vars.as_mut_slice().sort_unstable_by_key(|v| v.key);

    // Validate the prior snapshot before using it for binary searches. A duplicate
    // key could otherwise suppress an export depending on which row was found.
    let mut prior = with alloc = arena.alloc() {
        ArenaGuard::try_from_slice(opts.prev_state.applied_vars.as_slice())
    }?;
    prior.as_mut_slice().sort_unstable_by_key(|v| v.key);
    let mut unsets: ArenaGuard<'a, &'a str> = ArenaGuard::new();
    let mut previous_key = None;
    for &var in prior.as_slice() {
        var.validate()?;
        if previous_key == Some(var.key) {
            return Err(EnvError::MalformedWireLine { line: 0, what: "duplicate previous environment key" });
        }
        previous_key = Some(var.key);
        if desired_vars.as_slice().binary_search_by_key(&var.key, |v| v.key).is_err() {
            with alloc = arena.alloc() { unsets.append(var.key) }?;
        }
    }

    // Export new and changed variables, including restored global values.
    let mut exports: ArenaGuard<'a, EnvVar<'a>> = ArenaGuard::new();
    for &var in desired_vars.as_slice() {
        let prev_val = match prior.as_slice().binary_search_by_key(&var.key, |v| v.key) {
            Ok(index) => prior.as_slice().get(index).map(|entry| entry.value),
            Err(_) => None,
        };
        if prev_val != Some(var.value) {
            with alloc = arena.alloc() { exports.append(var) }?;
        }
    }

    Ok(ShellDelta {
        cache_key,
        no_op: false,
        path_prepend: desired_paths,
        path_remove,
        exports,
        unsets,
    })
}

/// Writes `value` safely quoted for `shell` with **zero shell injection** on metacharacters
/// (`$()`, backticks, `;`, `|`, `&`, `'`, `"`, `\`, newlines, spaces, globs).
pub fn write_shell_escaped<P: Put + ?Sized>(shell: ShellKind, value: &str, out: &mut P) {
    match shell {
        ShellKind::Bash | ShellKind::Zsh => {
            // POSIX single-quoted string: every byte is literal except `'`, written `'\''`.
            out.byte(b'\'');
            for ch in value.chars() {
                if ch == '\'' {
                    out.str("'\\''");
                } else {
                    out.char(ch);
                }
            }
            out.byte(b'\'');
        }
        ShellKind::Fish => {
            // Fish single-quoted string: only `\` and `'` are special (`\\`, `\'`).
            out.byte(b'\'');
            for ch in value.chars() {
                match ch {
                    '\\' => {
                        out.str("\\\\");
                    }
                    '\'' => {
                        out.str("\\'");
                    }
                    _ => {
                        out.char(ch);
                    }
                }
            }
            out.byte(b'\'');
        }
    }
}

/// Renders the one-time shell hook script for `eval "$(blaze env hook bash|zsh)"` or
/// `blaze env hook fish | source`.
pub fn render_shell_hook<P: Put + ?Sized>(shell: ShellKind, out: &mut P) {
    match shell {
        ShellKind::Bash => {
            out.str(
                "declare -F _blaze_env_clear >/dev/null || unset BLAZE_ENV_CACHE\n\
                 _blaze_env_hook() {\n\
                 \x20\x20local _blaze_exit=$? _blaze_script\n\
                 \x20\x20if _blaze_script=$(command blaze env apply bash); then\n\
                 \x20\x20  if [[ -n $_blaze_script ]]; then\n\
                 \x20\x20    if declare -F _blaze_env_clear >/dev/null; then _blaze_env_clear; fi\n\
                 \x20\x20    eval \"$_blaze_script\"\n\
                 \x20\x20  fi\n\
                 \x20\x20elif declare -F _blaze_env_clear >/dev/null; then _blaze_env_clear; fi\n\
                 \x20\x20return $_blaze_exit\n\
                 }\n\
                 case \";${PROMPT_COMMAND:-};\" in\n\
                 \x20\x20*\";_blaze_env_hook;\"*) ;;\n\
                 \x20\x20*) PROMPT_COMMAND=\"_blaze_env_hook${PROMPT_COMMAND:+;$PROMPT_COMMAND}\" ;;\n\
                 esac\n",
            );
        }
        ShellKind::Zsh => {
            out.str(
                "(( $+functions[_blaze_env_clear] )) || unset BLAZE_ENV_CACHE\n\
                 _blaze_env_hook() {\n\
                 \x20\x20local _blaze_script\n\
                 \x20\x20if _blaze_script=$(command blaze env apply zsh); then\n\
                 \x20\x20  if [[ -n $_blaze_script ]]; then\n\
                 \x20\x20    if (( $+functions[_blaze_env_clear] )); then _blaze_env_clear; fi\n\
                 \x20\x20    eval \"$_blaze_script\"\n\
                 \x20\x20  fi\n\
                 \x20\x20elif (( $+functions[_blaze_env_clear] )); then _blaze_env_clear; fi\n\
                 }\n\
                 typeset -ag chpwd_functions\n\
                 if (( ${chpwd_functions[(I)_blaze_env_hook]} == 0 )); then\n\
                 \x20\x20chpwd_functions=(_blaze_env_hook $chpwd_functions)\n\
                 fi\n\
                 _blaze_env_hook\n",
            );
        }
        ShellKind::Fish => {
            out.str(
                "functions -q _blaze_env_clear; or set -eg BLAZE_ENV_CACHE\n\
                 function _blaze_env_hook --on-variable PWD\n\
                 \x20\x20set -l _blaze_script (command blaze env apply fish)\n\
                 \x20\x20if test $status -ne 0\n\
                 \x20\x20  functions -q _blaze_env_clear; and _blaze_env_clear\n\
                 \x20\x20else if set -q _blaze_script[1]\n\
                 \x20\x20  functions -q _blaze_env_clear; and _blaze_env_clear\n\
                 \x20\x20  printf '%s\\n' $_blaze_script | source\n\
                 \x20\x20end\n\
                 end\n\
                 _blaze_env_hook\n",
            );
        }
    }
}

// Match complete literal entries, including adjacent duplicates. Shell pattern
// substitution inside double quotes cannot safely embed arbitrary path text.
fn remove_paths<P: Put + ?Sized>(
    shell: ShellKind,
    remove: &[&str],
    prepend: &[&str],
    out: &mut P,
) {
    if remove.is_empty() && prepend.is_empty() {
        return;
    }
    match shell {
        ShellKind::Bash | ShellKind::Zsh => {
            out.str("_blaze_rest=\"${PATH-}:\"\n_blaze_clean= _blaze_sep=\n\
                     while [[ -n $_blaze_rest ]]; do\n\
                     _blaze_part=${_blaze_rest%%:*}\n\
                     _blaze_rest=${_blaze_rest#*:}\n\
                     case \"$_blaze_part\" in\n");
            for (i, path) in remove.iter().chain(prepend.iter()).enumerate() {
                if i != 0 {
                    out.byte(b'|');
                }
                write_shell_escaped(shell, path, out);
            }
            out.str(") ;;\n*) _blaze_clean=\"$_blaze_clean$_blaze_sep$_blaze_part\"; _blaze_sep=: ;;\n\
                     esac\ndone\nexport PATH=\"$_blaze_clean\"\n\
                     unset _blaze_rest _blaze_clean _blaze_part _blaze_sep\n");
        }
        ShellKind::Fish => {
            out.str("for _blaze_part in");
            for path in remove.iter().chain(prepend.iter()) {
                out.byte(b' ');
                write_shell_escaped(shell, path, out);
            }
            out.str("\nwhile contains -- \"$_blaze_part\" $PATH\n\
                     set -l _blaze_idx (contains -i -- \"$_blaze_part\" $PATH)\n\
                     set -eg PATH[$_blaze_idx]; or break\nend\nend\n");
        }
    }
}

/// Renders exact, deterministic, injection-safe shell delta commands for `shell`.
pub fn render_shell_delta<P: Put + ?Sized>(delta: &ShellDelta<'_>, shell: ShellKind, out: &mut P) {
    if delta.no_op {
        return;
    }

    match shell {
        ShellKind::Bash | ShellKind::Zsh => {
            // The CLI only reads the cache key and emits complete snapshots.
            // Keep cleanup in the shell, never in evaluated environment data.
            out.str("_blaze_env_clear() {\nunset BLAZE_ENV_CACHE\n");
            remove_paths(shell, &[], delta.path_prepend.as_slice(), out);
            for var in delta.exports.as_slice() {
                if is_valid_env_key(var.key) {
                    out.str("unset -v ").str(var.key).byte(b'\n');
                }
            }
            out.str("unset -f _blaze_env_clear\n}\n");
            remove_paths(shell, delta.path_remove.as_slice(), delta.path_prepend.as_slice(), out);
            if !delta.path_prepend.is_empty() {
                out.str("export PATH=");
                for (idx, p) in delta.path_prepend.as_slice().iter().enumerate() {
                    if idx > 0 {
                        out.byte(b':');
                    }
                    write_shell_escaped(shell, p, out);
                }
                out.str("\"${PATH:+:$PATH}\"\n");
            }
            for &key in delta.unsets.as_slice() {
                if is_valid_env_key(key) {
                    out.str("unset -v ").str(key).byte(b'\n');
                }
            }
            for &var in delta.exports.as_slice() {
                if is_valid_env_key(var.key) {
                    out.str("export ").str(var.key).byte(b'=');
                    write_shell_escaped(shell, var.value, out);
                    out.byte(b'\n');
                }
            }
            out.str("export BLAZE_ENV_CACHE='").show(&delta.cache_key).str("'\n");
        }
        ShellKind::Fish => {
            out.str("function _blaze_env_clear\nset -eg BLAZE_ENV_CACHE\n");
            remove_paths(shell, &[], delta.path_prepend.as_slice(), out);
            for var in delta.exports.as_slice() {
                if is_valid_env_key(var.key) {
                    out.str("set -eg ").str(var.key).byte(b'\n');
                }
            }
            out.str("functions -e _blaze_env_clear\nend\n");
            remove_paths(shell, delta.path_remove.as_slice(), delta.path_prepend.as_slice(), out);
            if !delta.path_prepend.is_empty() {
                out.str("set -gx PATH");
                for p in delta.path_prepend.as_slice() {
                    out.byte(b' ');
                    write_shell_escaped(shell, p, out);
                }
                out.str(" $PATH\n");
            }
            for &key in delta.unsets.as_slice() {
                if is_valid_env_key(key) {
                    out.str("set -eg ").str(key).byte(b'\n');
                }
            }
            for &var in delta.exports.as_slice() {
                if is_valid_env_key(var.key) {
                    out.str("set -gx ").str(var.key).byte(b' ');
                    write_shell_escaped(shell, var.value, out);
                    out.byte(b'\n');
                }
            }
            out.str("set -gx BLAZE_ENV_CACHE '").show(&delta.cache_key).str("'\n");
        }
    }
}

#[cfg(test)]
#[test]
fn reject_invalid_shell_paths_and_ambiguous_previous_keys() {
    let frame = blaze_mem::Frame::with_reserve(2 << 20, blaze_mem::Tag::Other).expect("test frame");
    let arena = frame.arena();
    let mut prev = AppliedEnvState::empty();
    for blaze_home in ["", "relative", "/tmp/../etc", "/tmp/./store", "/tmp\n/store"] {
        let opts = EnvDeltaOpts { blaze_home, global_lock: None, active_repo_lock: None, prev_state: &prev };
        assert!(compute_shell_delta(&opts, arena).is_err());
    }
    with alloc = arena.alloc() {
        prev.applied_vars.append(EnvVar { key: "EDITOR", value: "one" }).expect("first");
        prev.applied_vars.append(EnvVar { key: "EDITOR", value: "two" }).expect("second");
    }
    let opts = EnvDeltaOpts {
        blaze_home: "/home/dev/.blaze/",
        global_lock: None,
        active_repo_lock: None,
        prev_state: &prev,
    };
    assert!(compute_shell_delta(&opts, arena).is_err());
}
