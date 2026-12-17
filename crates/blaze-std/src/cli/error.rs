//! Zero-allocation Damerau-Levenshtein fuzzy command/flag matching and TTY-aware CLI error
//! rendering for [`bstd::cli`](super).
//!
//! - [`damerau_levenshtein`]: bounded-stack (`<= 64` bytes per DP row), zero-heap-allocation
//!   Optimal String Alignment distance over ASCII-lowercased bytes.
//! - [`suggest_subcommand`], [`suggest_long_option`], [`suggest_short_option`]: zero-allocation
//!   typo suggestions combining edit distance `<= 2` with unambiguous prefix matching.
//! - [`format_error_into`] / [`format_error_in`] / [`write_error`]: sleek TTY-aware layout with
//!   a rounded emerald/teal `╭─ fix ──╮` callout box (matching `blaze-report`'s `fix_box`),
//!   full command-line preservation (`blaze tun -- seize` → `blaze run -- seize`), dimmed
//!   `commands:` / `run <bin> --help` footer, and pure escape-free, box-free plain-text fallback
//!   when stderr is not a TTY or `NO_COLOR` is set.

use core::alloc::Allocator;
use core::fmt::{self, Write as _};

use blaze_own::{AllocFailure, String};
use blaze_report::frame::{Caps, Choice, Colour, Form, detect};

use crate::ansi::{Color, Style, char_width};

use super::{
    CliError, CommandSpec, MAX_SUBCOMMAND_DEPTH, TryStringWriter, find_long_flag, find_long_opt,
    find_renamed, find_short_flag, find_short_opt, find_subcommand, has_long, has_short,
};

/// Maximum byte length of tokens compared by [`damerau_levenshtein`] (so every DP row fits in a
/// 64-byte stack array `[u8; 64]` with zero heap allocation).
pub const MAX_SUGGEST_TOKEN_LEN: usize = 63;

/// Maximum Damerau-Levenshtein edit distance considered for typo suggestions.
const MAX_SUGGESTION_DISTANCE: usize = 2;

/// Minimum length for unambiguous prefix matching when edit distance exceeds the threshold.
const MIN_PREFIX_LEN: usize = 2;

/// Options controlling how [`format_error_into`] / [`format_error_in`] renders a [`CliError`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ErrorRenderOpts {
    /// Emit ANSI SGR styling (false for pipes, `NO_COLOR`, or `TERM=dumb`).
    pub color: bool,
    /// Use 24-bit RGB emerald/teal accents matching `blaze-report::frame::fix_box` (`Caps::RICH`);
    /// falls back to 16-color green/cyan when false (`Caps::ANSI`).
    pub truecolor: bool,
    /// Use Unicode rounded box-drawing characters (`╭─ fix ──╮`); crisp ASCII (`+- fix --+`)
    /// when false. Ignored when `box_chrome` is false.
    pub unicode: bool,
    /// Draw the framed `fix` callout box (true on human TTYs; false on pipes / `NO_COLOR` / CI).
    pub box_chrome: bool,
    /// Terminal width in columns (clamped to at least 20).
    pub width: u16,
}

impl ErrorRenderOpts {
    /// Clean, escape-free, box-free plain text for pipes, CI, agents, and `NO_COLOR`.
    pub const PLAIN: Self = Self {
        color: false,
        truecolor: false,
        unicode: false,
        box_chrome: false,
        width: 80,
    };

    /// Full-color 24-bit Unicode TTY layout matching `blaze_report::frame::Caps::RICH`.
    pub const RICH: Self = Self {
        color: true,
        truecolor: true,
        unicode: true,
        box_chrome: true,
        width: 80,
    };

    /// 16-color Unicode TTY layout matching `blaze_report::frame::Caps::ANSI`.
    pub const ANSI: Self = Self {
        color: true,
        truecolor: false,
        unicode: true,
        box_chrome: true,
        width: 80,
    };

    /// Convert terminal capabilities detected by [`blaze_report::frame::detect`] into CLI error
    /// rendering options.
    ///
    /// Pipes (`Form::Lines`) and `NO_COLOR` (`Colour::None`) use the box-free [`Self::PLAIN`]
    /// layout so redirected output and `NO_COLOR` environments never receive ANSI escapes or
    /// box-drawing chrome.
    #[must_use]
    pub const fn from_caps(caps: Caps) -> Self {
        match (caps.form, caps.colour) {
            (Form::Lines, _) | (_, Colour::None) => Self::PLAIN,
            (Form::Frames, colour) => Self {
                color: true,
                truecolor: matches!(colour, Colour::True),
                unicode: caps.unicode,
                box_chrome: true,
                width: if caps.width < 20 { 20 } else { caps.width },
            },
        }
    }

    /// Sans-IO capability detection delegating to [`blaze_report::frame::detect`] (Rule 30: one
    /// canonical TTY / `NO_COLOR` / `CI` / `TERM=dumb` / `COLORTERM` / locale detector).
    #[must_use]
    pub fn detect_with<'v>(
        var: &dyn Fn(&str) -> Option<&'v str>,
        is_tty: bool,
        width: Option<u16>,
    ) -> Self {
        Self::from_caps(detect(var, is_tty, width, Choice::Auto))
    }

    /// Detect rendering options directly from a `bstd::out::Out` stream and optional `bstd::env::Env`.
    #[must_use]
    pub fn from_out(out: &crate::out::Out, env: Option<&crate::env::Env>) -> Self {
        let lookup = |name: &str| -> Option<&str> {
            let env = env?;
            let key = crate::env::VarName::new(name).ok()?;
            env.get(&key).ok().flatten()
        };
        Self::detect_with(&lookup, out.is_terminal(), out.size().map(|s| s.cols))
    }
}

/// Zero-allocation Optimal String Alignment (restricted Damerau-Levenshtein) distance over
/// ASCII-lowercased bytes using bounded 64-byte stack rows (`[u8; 64]`).
///
/// Counts single-character insertions, deletions, substitutions, and adjacent transpositions
/// (`clena` ↔ `clean`) each as distance `1`. Returns `None` when either input is empty, exceeds
/// [`MAX_SUGGEST_TOKEN_LEN`] (63 bytes), or cannot reach distance `<= 2`.
#[must_use]
pub fn damerau_levenshtein(a: &str, b: &str) -> Option<usize> {
    let ab = a.as_bytes();
    let bb = b.as_bytes();
    let m = ab.len();
    let n = bb.len();
    if m == 0 || n == 0 || m > MAX_SUGGEST_TOKEN_LEN || n > MAX_SUGGEST_TOKEN_LEN {
        return None;
    }
    if m.abs_diff(n) > MAX_SUGGESTION_DISTANCE {
        return None;
    }

    let mut prev2 = [0u8; MAX_SUGGEST_TOKEN_LEN + 1];
    let mut prev1 = [0u8; MAX_SUGGEST_TOKEN_LEN + 1];
    let mut curr = [0u8; MAX_SUGGEST_TOKEN_LEN + 1];

    let mut j = 0usize;
    while j <= n {
        let Ok(distance) = u8::try_from(j) else {
            return None;
        };
        prev1[j] = distance;
        j += 1;
    }

    let mut i = 1usize;
    while i <= m {
        let Ok(distance) = u8::try_from(i) else {
            return None;
        };
        curr[0] = distance;
        let mut row_min = curr[0];
        let a_i = ab[i - 1].to_ascii_lowercase();

        let mut j = 1usize;
        while j <= n {
            let b_j = bb[j - 1].to_ascii_lowercase();
            let cost = u8::from(a_i != b_j);

            let del = prev1[j].saturating_add(1);
            let ins = curr[j - 1].saturating_add(1);
            let sub = prev1[j - 1].saturating_add(cost);
            let mut cell = del.min(ins).min(sub);

            if i > 1
                && j > 1
                && a_i == bb[j - 2].to_ascii_lowercase()
                && ab[i - 2].to_ascii_lowercase() == b_j
            {
                let trans = prev2[j - 2].saturating_add(1);
                if trans < cell {
                    cell = trans;
                }
            }

            curr[j] = cell;
            if cell < row_min {
                row_min = cell;
            }
            j += 1;
        }

        // Even an adjacent transposition on row `i + 1` can only beat `row_min` by at most 1.
        if usize::from(row_min) > MAX_SUGGESTION_DISTANCE + 1 {
            return None;
        }

        prev2 = prev1;
        prev1 = curr;
        i += 1;
    }

    let dist = usize::from(prev1[n]);
    (dist <= MAX_SUGGESTION_DISTANCE).then_some(dist)
}

#[inline]
const fn effective_max_distance(query_len: usize, candidate_len: usize) -> usize {
    let min_len = if query_len < candidate_len { query_len } else { candidate_len };
    if min_len <= 2 { 1 } else { MAX_SUGGESTION_DISTANCE }
}

#[inline]
fn starts_with_ignore_ascii_case(candidate: &str, prefix: &str) -> bool {
    if candidate.len() < prefix.len() {
        return false;
    }
    match candidate.as_bytes().get(..prefix.len()) {
        Some(head) => head.eq_ignore_ascii_case(prefix.as_bytes()),
        None => false,
    }
}

fn consider_distance<'a>(
    query: &str,
    compare: &str,
    canonical: &'a str,
    best: &mut Option<(&'a str, usize)>,
) {
    let Some(dist) = damerau_levenshtein(query, compare) else {
        return;
    };
    if dist > effective_max_distance(query.len(), compare.len()) {
        return;
    }
    let is_better = match *best {
        None => true,
        Some((_, prev)) => dist < prev,
    };
    if is_better {
        *best = Some((canonical, dist));
    }
}

/// Zero-allocation typo suggestion for an unknown subcommand against `spec.subcommands`.
///
/// Prefers the closest visible subcommand within Damerau-Levenshtein distance `<= 2` (distance
/// `<= 1` when either token is `<= 2` bytes), falling back to an unambiguous ASCII
/// case-insensitive prefix match for queries of length `>= 2`.
#[must_use]
pub fn suggest_subcommand<'a>(spec: &'a CommandSpec<'a>, query: &str) -> Option<&'a str> {
    if query.is_empty() {
        return None;
    }
    let mut best: Option<(&'a str, usize)> = None;
    for sub in spec.subcommands {
        if sub.hidden {
            continue;
        }
        consider_distance(query, sub.name, sub.name, &mut best);
        for &alias in sub.aliases {
            consider_distance(query, alias, sub.name, &mut best);
        }
    }
    if let Some((name, _)) = best {
        return Some(name);
    }

    if query.len() >= MIN_PREFIX_LEN {
        let mut prefix_match: Option<&'a str> = None;
        for sub in spec.subcommands {
            if sub.hidden {
                continue;
            }
            if starts_with_ignore_ascii_case(sub.name, query) {
                if prefix_match.is_some() {
                    return None;
                }
                prefix_match = Some(sub.name);
            }
        }
        return prefix_match;
    }

    None
}

/// Zero-allocation typo suggestion for an unknown `--<query>` long flag/option against `spec`.
///
/// Checks:
/// 1. Single-character `--c` matching a declared short flag/option `-c` (e.g. `--v` → `--verbose`).
/// 2. Closest visible flag/option (plus built-in `help` / `version`) within Damerau-Levenshtein
///    distance `<= 2` (`<= 1` for short tokens `<= 2` bytes).
/// 3. Unambiguous ASCII case-insensitive prefix match for queries of length `>= 2`.
#[must_use]
pub fn suggest_long_option<'a>(spec: &'a CommandSpec<'a>, query: &str) -> Option<&'a str> {
    if query.is_empty() {
        return None;
    }

    let builtin_help = !has_long(spec, "help");
    let builtin_version = spec.version.is_some() && !has_long(spec, "version");

    // 1. Single-character `--v` targeting a declared `-v` short flag/option.
    if query.len() == 1 {
        let ch = query.chars().next()?;
        for f in spec.flags {
            if !f.hidden && f.short == Some(ch) {
                return Some(f.long);
            }
        }
        for o in spec.opts {
            if !o.hidden && o.short == Some(ch) {
                return Some(o.long);
            }
        }
        if builtin_help && ch == 'h' && !has_short(spec, 'h') {
            return Some("help");
        }
        if builtin_version && ch == 'V' && !has_short(spec, 'V') {
            return Some("version");
        }
    }

    // 2. Damerau-Levenshtein edit distance.
    let mut best: Option<(&'a str, usize)> = None;
    for f in spec.flags {
        if !f.hidden {
            consider_distance(query, f.long, f.long, &mut best);
        }
    }
    for o in spec.opts {
        if !o.hidden {
            consider_distance(query, o.long, o.long, &mut best);
        }
    }
    if builtin_help {
        consider_distance(query, "help", "help", &mut best);
    }
    if builtin_version {
        consider_distance(query, "version", "version", &mut best);
    }
    if let Some((name, _)) = best {
        return Some(name);
    }

    // 3. Unambiguous prefix match.
    if query.len() >= MIN_PREFIX_LEN {
        let mut prefix_match: Option<&'a str> = None;
        let mut consider_prefix = |cand: &'a str| -> bool {
            if starts_with_ignore_ascii_case(cand, query) {
                if prefix_match.is_some() {
                    return false;
                }
                prefix_match = Some(cand);
            }
            true
        };
        for f in spec.flags {
            if !f.hidden && !consider_prefix(f.long) {
                return None;
            }
        }
        for o in spec.opts {
            if !o.hidden && !consider_prefix(o.long) {
                return None;
            }
        }
        if builtin_help && !consider_prefix("help") {
            return None;
        }
        if builtin_version && !consider_prefix("version") {
            return None;
        }
        return prefix_match;
    }

    None
}

/// Zero-allocation suggestion for an unknown `-<ch>` short flag against `spec`.
///
/// Suggests `--<long>` when **exactly one** visible flag/option (or built-in `help`/`version`)
/// starts with `ch` (ASCII case-insensitive) — for example `-v` → `--verbose` on commands where
/// `--verbose` does not declare a `-v` short flag.
#[must_use]
pub fn suggest_short_option<'a>(spec: &'a CommandSpec<'a>, ch: char) -> Option<&'a str> {
    if !ch.is_ascii_alphanumeric() {
        return None;
    }
    let target = ch.to_ascii_lowercase();
    let builtin_help = !has_long(spec, "help");
    let builtin_version = spec.version.is_some() && !has_long(spec, "version");

    let mut found: Option<&'a str> = None;
    let mut consider = |cand: &'a str| -> bool {
        if cand.as_bytes().first().is_some_and(|&b| char::from(b).to_ascii_lowercase() == target) {
            if found.is_some() {
                return false;
            }
            found = Some(cand);
        }
        true
    };

    for f in spec.flags {
        if !f.hidden && !consider(f.long) {
            return None;
        }
    }
    for o in spec.opts {
        if !o.hidden && !consider(o.long) {
            return None;
        }
    }
    if builtin_help && !consider("help") {
        return None;
    }
    if builtin_version && !consider("version") {
        return None;
    }
    found
}

// ---------------------------------------------------------------------------
// Failure location & full command-line reconstruction (zero-alloc)
// ---------------------------------------------------------------------------

struct FailureContext<'a> {
    active: &'a CommandSpec<'a>,
    path: [&'a str; MAX_SUBCOMMAND_DEPTH + 1],
    path_len: usize,
    bad_idx: Option<usize>,
}

impl<'a> FailureContext<'a> {
    fn path_slice(&self) -> &[&'a str] {
        self.path.get(..self.path_len).unwrap_or(&[])
    }
}

/// Walk `args` against `root` without allocating to determine the active [`CommandSpec`],
/// resolved command path, and index of the token that triggered `err`.
fn locate_failure<'a>(
    root: &'a CommandSpec<'a>,
    args: &[&'a str],
    err: &CliError<'_>,
) -> FailureContext<'a> {
    let mut active = root;
    let mut path = [""; MAX_SUBCOMMAND_DEPTH + 1];
    path[0] = root.name;
    let mut path_len = 1usize;

    let mut after_double_dash = false;
    let mut saw_positional = false;
    let mut idx = 0usize;

    'walk: while let Some(&arg) = args.get(idx) {
        if after_double_dash {
            idx += 1;
            continue;
        }

        if arg == "--" {
            if !active.accepts_passthrough {
                return FailureContext { active, path, path_len, bad_idx: Some(idx) };
            }
            after_double_dash = true;
            idx += 1;
            continue;
        }

        if (arg == "--help" && !has_long(active, "help"))
            || (arg == "--version" && !has_long(active, "version") && active.version.is_some())
        {
            break;
        }

        if let Some(rest) = arg.strip_prefix("--") {
            let (name, inline_val) = match rest.split_once('=') {
                Some((n, v)) => (n, Some(v)),
                None => (rest, None),
            };
            if find_long_flag(active, name).is_some() {
                if inline_val.is_some() {
                    return FailureContext { active, path, path_len, bad_idx: Some(idx) };
                }
                idx += 1;
                continue;
            }
            if let Some(opt_spec) = find_long_opt(active, name) {
                if opt_spec.rest_until_flag {
                    if inline_val.is_some() {
                        idx += 1;
                    } else {
                        let mut end = idx + 1;
                        while let Some(&tok) = args.get(end) {
                            if tok.starts_with("--") {
                                break;
                            }
                            end += 1;
                        }
                        idx = end;
                    }
                    continue;
                }
                if inline_val.is_none() && opt_spec.default_missing_value.is_none() {
                    idx += 1;
                    if args.get(idx).is_none() {
                        return FailureContext {
                            active,
                            path,
                            path_len,
                            bad_idx: Some(idx.saturating_sub(1)),
                        };
                    }
                }
                idx += 1;
                continue;
            }
            return FailureContext { active, path, path_len, bad_idx: Some(idx) };
        }

        if let Some(rest) = arg.strip_prefix('-').filter(|s| !s.is_empty()) {
            for (byte_pos, ch) in rest.char_indices() {
                if (ch == 'h' && !has_short(active, 'h'))
                    || (ch == 'V' && !has_short(active, 'V') && active.version.is_some())
                {
                    break 'walk;
                }
                if find_short_flag(active, ch).is_some() {
                    continue;
                }
                if let Some(opt_spec) = find_short_opt(active, ch) {
                    let val_start = byte_pos + ch.len_utf8();
                    let tail = rest.get(val_start..).unwrap_or("");
                    if opt_spec.rest_until_flag {
                        if !tail.is_empty() {
                            idx += 1;
                        } else {
                            let mut end = idx + 1;
                            while let Some(&tok) = args.get(end) {
                                if tok.starts_with("--") {
                                    break;
                                }
                                end += 1;
                            }
                            idx = end;
                        }
                        continue 'walk;
                    }
                    if tail.is_empty() && opt_spec.default_missing_value.is_none() {
                        idx += 1;
                        if args.get(idx).is_none() {
                            return FailureContext {
                                active,
                                path,
                                path_len,
                                bad_idx: Some(idx.saturating_sub(1)),
                            };
                        }
                    }
                    break;
                }
                return FailureContext { active, path, path_len, bad_idx: Some(idx) };
            }
            idx += 1;
            continue;
        }

        if !saw_positional {
            if !active.subcommands.is_empty() && path_len <= MAX_SUBCOMMAND_DEPTH {
                if let Some(sub) = find_subcommand(active, arg) {
                    active = sub.spec;
                    if let Some(slot) = path.get_mut(path_len) {
                        *slot = sub.name;
                        path_len += 1;
                    }
                    idx += 1;
                    continue;
                }
                if find_renamed(active, arg).is_some() {
                    return FailureContext { active, path, path_len, bad_idx: Some(idx) };
                }
                if arg == "help" {
                    let mut target = active;
                    let mut look = idx + 1;
                    while let Some(&tok) = args.get(look) {
                        if tok.starts_with('-') || path_len > MAX_SUBCOMMAND_DEPTH {
                            break;
                        }
                        if let Some(sub) = find_subcommand(target, tok) {
                            target = sub.spec;
                            if let Some(slot) = path.get_mut(path_len) {
                                *slot = sub.name;
                                path_len += 1;
                            }
                            look += 1;
                        } else if find_renamed(target, tok).is_some() {
                            return FailureContext {
                                active: target,
                                path,
                                path_len,
                                bad_idx: Some(look),
                            };
                        } else {
                            return FailureContext {
                                active: target,
                                path,
                                path_len,
                                bad_idx: Some(look),
                            };
                        }
                    }
                    break;
                }
                if active.positionals.is_empty() {
                    return FailureContext { active, path, path_len, bad_idx: Some(idx) };
                }
            } else if find_renamed(active, arg).is_some() {
                return FailureContext { active, path, path_len, bad_idx: Some(idx) };
            }
        }

        saw_positional = true;
        idx += 1;
    }

    // Fallback: if the caller synthesized `CliError::UnknownSubcommand` or `UnknownFlag`
    // directly with a partial args slice, locate the first matching token.
    let bad_idx = match *err {
        CliError::UnknownSubcommand { name, .. } => args.iter().position(|&a| a == name),
        CliError::UnknownFlag { flag, .. } => args.iter().position(|&a| {
            a.strip_prefix("--").is_some_and(|rest| {
                let head = rest.split_once('=').map_or(rest, |(n, _)| n);
                head == flag
            })
        }),
        CliError::UnknownShort { flag, .. } => args.iter().position(|&a| {
            a.starts_with('-') && !a.starts_with("--") && a.contains(flag)
        }),
        CliError::RenamedCommand { old, .. } => args.iter().position(|&a| a == old),
        CliError::PassthroughNotAllowed { .. }
        | CliError::MissingValue { .. }
        | CliError::MissingRequiredOpt { .. }
        | CliError::MissingRequiredPositional { .. }
        | CliError::DuplicateOpt { .. }
        | CliError::UnexpectedValue { .. }
        | CliError::UnexpectedPositional { .. }
        | CliError::InvalidValue { .. }
        | CliError::InvalidPossibleValue { .. }
        | CliError::Alloc(_) => None,
    };

    FailureContext { active, path, path_len, bad_idx }
}

/// Write the full reconstructed command line with the suggested replacement substituted in place
/// (for example `blaze tun -- seize` → `blaze run -- seize`), preserving all surrounding arguments
/// and inline `=value` suffixes.
///
/// Returns `Ok(true)` if an actionable suggestion was written, or `Ok(false)` when `err` has no
/// suggestion (leaving `out` untouched).
pub fn suggest_command_line_into<W: fmt::Write>(
    spec: &CommandSpec<'_>,
    args: &[&str],
    err: &CliError<'_>,
    out: &mut W,
) -> Result<bool, fmt::Error> {
    let ctx = locate_failure(spec, args, err);
    write_suggested_command(spec, args, err, &ctx, out)
}

fn write_suggested_command<W: fmt::Write>(
    root: &CommandSpec<'_>,
    args: &[&str],
    err: &CliError<'_>,
    ctx: &FailureContext<'_>,
    out: &mut W,
) -> Result<bool, fmt::Error> {
    enum Replacement<'a> {
        Subcommand(&'a str),
        LongFlag(&'a str),
        ShortToLong { bad: char, long: &'a str },
    }

    let replacement = match *err {
        CliError::UnknownSubcommand { suggestion: Some(s), .. } => Replacement::Subcommand(s),
        CliError::UnknownFlag { suggestion: Some(s), .. } => Replacement::LongFlag(s),
        CliError::UnknownShort { flag, suggestion: Some(s) } => {
            Replacement::ShortToLong { bad: flag, long: s }
        }
        CliError::RenamedCommand { old, .. } => {
            let Some(ren) = find_renamed(ctx.active, old) else {
                return Ok(false);
            };
            if ren.new_cmd.is_empty() {
                return Ok(false);
            }
            Replacement::Subcommand(ren.new_cmd)
        }
        CliError::UnknownSubcommand { suggestion: None, .. }
        | CliError::UnknownFlag { suggestion: None, .. }
        | CliError::UnknownShort { suggestion: None, .. }
        | CliError::PassthroughNotAllowed { .. }
        | CliError::MissingValue { .. }
        | CliError::MissingRequiredOpt { .. }
        | CliError::MissingRequiredPositional { .. }
        | CliError::DuplicateOpt { .. }
        | CliError::UnexpectedValue { .. }
        | CliError::UnexpectedPositional { .. }
        | CliError::InvalidValue { .. }
        | CliError::InvalidPossibleValue { .. }
        | CliError::Alloc(_) => return Ok(false),
    };

    let Some(bad_idx) = ctx.bad_idx else {
        // Still produce a useful command even if caller passed an empty `args` slice.
        write_safe_str(out, root.name)?;
        for seg in ctx.path_slice().iter().skip(1) {
            out.write_char(' ')?;
            write_safe_str(out, seg)?;
        }
        out.write_char(' ')?;
        match replacement {
            Replacement::Subcommand(s) => write_safe_str(out, s)?,
            Replacement::LongFlag(s) | Replacement::ShortToLong { long: s, .. } => {
                out.write_str("--")?;
                write_safe_str(out, s)?;
            }
        }
        return Ok(true);
    };

    write_safe_str(out, root.name)?;
    for (i, &arg) in args.iter().enumerate() {
        out.write_char(' ')?;
        if i == bad_idx {
            match replacement {
                Replacement::Subcommand(s) => write_safe_str(out, s)?,
                Replacement::LongFlag(s) => {
                    out.write_str("--")?;
                    write_safe_str(out, s)?;
                    if let Some(rest) = arg.strip_prefix("--") {
                        if let Some((_, val)) = rest.split_once('=') {
                            out.write_char('=')?;
                            write_shell_token(out, val)?;
                        }
                    }
                }
                Replacement::ShortToLong { bad, long } => {
                    let rest = arg.strip_prefix('-').unwrap_or("");
                    let has_other_shorts = rest.chars().any(|c| c != bad);
                    if has_other_shorts {
                        out.write_char('-')?;
                        for c in rest.chars() {
                            if c != bad {
                                write_safe_char(out, c)?;
                            }
                        }
                        out.write_str(" --")?;
                        write_safe_str(out, long)?;
                    } else {
                        out.write_str("--")?;
                        write_safe_str(out, long)?;
                    }
                }
            }
        } else {
            write_shell_token(out, arg)?;
        }
    }

    Ok(true)
}

// ---------------------------------------------------------------------------
// TTY-aware error renderer (`design-ux` compliant)
// ---------------------------------------------------------------------------

/// Format a [`CliError`] for `spec` and `args` into `out` with zero heap allocation.
///
/// - On a colored TTY (`opts.box_chrome == true`): renders a bold red `error` headline with no
///   raw `bstd::cli:` prefix and no literal backticks, a prominent emerald/teal `╭─ fix ──╮`
///   callout box containing `Did you mean   <full corrected command>` when a suggestion exists,
///   and a compact dimmed `commands: ...` / `run <bin> --help for full usage` footer.
/// - Off a TTY or under `NO_COLOR` (`opts.box_chrome == false`): renders clean, escape-free,
///   box-free plain text with backtick-delimited code spans and zero ANSI escapes.
pub fn format_error_into<W: fmt::Write>(
    spec: &CommandSpec<'_>,
    args: &[&str],
    err: &CliError<'_>,
    opts: ErrorRenderOpts,
    out: &mut W,
) -> fmt::Result {
    let ctx = locate_failure(spec, args, err);
    let palette = ErrorPalette::new(opts);

    // 1. Headline: `error  <message>` (TTY) or `error: <message>` (plain).
    write_headline(err, opts, palette, out)?;
    out.write_char('\n')?;

    // Check whether a suggested command line exists (zero-alloc measurement pass).
    let mut cmd_measure = WidthMeasure::new();
    let has_fix = write_suggested_command(spec, args, err, &ctx, &mut cmd_measure)?;

    // 2. Prominent emerald/teal `╭─ fix ──╮` callout box (or plain `  fix: ...` line).
    if has_fix {
        if opts.box_chrome {
            out.write_char('\n')?;
            write_fix_box(spec, args, err, &ctx, cmd_measure.width, opts, palette, out)?;
        } else {
            out.write_str("  fix: Did you mean `")?;
            let _ = write_suggested_command(spec, args, err, &ctx, out)?;
            out.write_str("`\n")?;
        }
    }

    // 3. Compact dimmed footer: available commands (for unknown subcommand), possible values (for
    //    invalid possible value), and `run <bin ...> --help for full usage`.
    let show_commands = matches!(err, CliError::UnknownSubcommand { .. })
        && ctx.active.subcommands.iter().any(|s| !s.hidden);
    let show_possible = matches!(
        err,
        CliError::InvalidPossibleValue { allowed, .. } if allowed.iter().any(|pv| !pv.hidden)
    );

    if opts.box_chrome {
        out.write_char('\n')?;
    }

    if show_commands {
        write_commands_footer(ctx.active, opts, palette, out)?;
    }

    if show_possible {
        if let CliError::InvalidPossibleValue { allowed, .. } = *err {
            write_possible_values_footer(allowed, opts, palette, out)?;
        }
    }

    write_help_footer(ctx.path_slice(), opts, palette, out)?;
    Ok(())
}

/// Format a [`CliError`] into a freshly allocated [`String`] in `alloc`.
pub fn format_error_in<A: Allocator + Copy>(
    spec: &CommandSpec<'_>,
    args: &[&str],
    err: &CliError<'_>,
    opts: ErrorRenderOpts,
    alloc: A,
) -> Result<String<A>, AllocFailure> {
    let mut buf = String::new_in(alloc);
    let mut writer = TryStringWriter { buf: &mut buf, err: None };
    if format_error_into(spec, args, err, opts, &mut writer).is_err() {
        let len = writer.buf.len();
        return Err(writer.err.unwrap_or(AllocFailure::CapacityOverflow {
            what: "bstd::cli::format_error_in",
            len,
            additional: 1,
        }));
    }
    Ok(buf)
}

/// Render and write a [`CliError`] directly to `out` (typically stderr), automatically detecting
/// TTY, `NO_COLOR`, `CI`, `TERM=dumb`, Unicode support, and terminal width from `out` and `env`.
pub fn write_error(
    cx: &crate::cx::Cx,
    out: &crate::out::Out,
    env: Option<&crate::env::Env>,
    spec: &CommandSpec<'_>,
    args: &[&str],
    err: &CliError<'_>,
) -> Result<(), crate::out::OutError> {
    let opts = ErrorRenderOpts::from_out(out, env);
    let mut writer = out.with(cx);
    let _ = format_error_into(spec, args, err, opts, &mut writer);
    writer.finish()
}

// ---------------------------------------------------------------------------
// Palette & low-level zero-alloc drawing helpers
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct ErrorPalette {
    err_word: Style,
    subject: Style,
    border: Style,
    fix_title: Style,
    accent: Style,
    cmd: Style,
    dim: Style,
}

impl ErrorPalette {
    const fn new(opts: ErrorRenderOpts) -> Self {
        if opts.color {
            let emerald = if opts.truecolor { Color::Rgb(63, 185, 80) } else { Color::Green };
            let teal = if opts.truecolor { Color::Rgb(126, 224, 210) } else { Color::Cyan };
            Self {
                err_word: Style::new().bold().fg(Color::Red),
                subject: Style::new().bold(),
                border: Style::new().dim().fg(emerald),
                fix_title: Style::new().bold().fg(emerald),
                accent: Style::new().fg(teal),
                cmd: Style::new().bold(),
                dim: Style::new().dim(),
            }
        } else {
            Self {
                err_word: Style::PLAIN,
                subject: Style::PLAIN,
                border: Style::PLAIN,
                fix_title: Style::PLAIN,
                accent: Style::PLAIN,
                cmd: Style::PLAIN,
                dim: Style::PLAIN,
            }
        }
    }
}

struct BoxGlyphs {
    tl: &'static str,
    tr: &'static str,
    bl: &'static str,
    br: &'static str,
    h: &'static str,
    v: &'static str,
}

const UNICODE_BOX: BoxGlyphs = BoxGlyphs {
    tl: "╭",
    tr: "╮",
    bl: "╰",
    br: "╯",
    h: "─",
    v: "│",
};

const ASCII_BOX: BoxGlyphs = BoxGlyphs {
    tl: "+",
    tr: "+",
    bl: "+",
    br: "+",
    h: "-",
    v: "|",
};

/// Display wrapper that sanitizes control/bidi bytes while writing `s`.
struct Safe<'a>(&'a str);

impl fmt::Display for Safe<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_safe_str(f, self.0)
    }
}

struct PrefixedSafe<'a> {
    prefix: &'a str,
    body: &'a str,
    suffix: &'a str,
}

impl fmt::Display for PrefixedSafe<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.prefix)?;
        write_safe_str(f, self.body)?;
        f.write_str(self.suffix)
    }
}

struct ShortSafe(char);

impl fmt::Display for ShortSafe {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_char('-')?;
        write_safe_char(f, self.0)
    }
}

/// Write a code token following `design-ux`: bold with zero literal backticks in colored mode,
/// backtick-delimited in plain / no-color mode.
fn write_code<W: fmt::Write>(
    out: &mut W,
    prefix: &str,
    body: &str,
    suffix: &str,
    opts: ErrorRenderOpts,
    palette: ErrorPalette,
) -> fmt::Result {
    let token = PrefixedSafe { prefix, body, suffix };
    if opts.color {
        write!(out, "{}", palette.subject.paint(token))
    } else {
        write!(out, "`{token}`")
    }
}

/// Write prose that may contain `` `code` `` spans: strips paired backticks and bolds code spans
/// in colored mode (`design-ux` `Pen::inline_rich` rule); preserves backticks verbatim when
/// `!opts.color`.
fn write_inline_rich<W: fmt::Write>(
    out: &mut W,
    text: &str,
    opts: ErrorRenderOpts,
    palette: ErrorPalette,
) -> fmt::Result {
    if !opts.color {
        return write_safe_str(out, text);
    }
    let mut rest = text;
    while let Some(open) = rest.find('`') {
        let (before, after_open) = rest.split_at(open);
        let tail = &after_open[1..];
        let Some(close) = tail.find('`') else {
            write_safe_str(out, rest)?;
            return Ok(());
        };
        let (code, after_close) = tail.split_at(close);
        write_safe_str(out, before)?;
        if !code.is_empty() {
            write!(out, "{}", palette.subject.paint(Safe(code)))?;
        }
        rest = &after_close[1..];
    }
    write_safe_str(out, rest)
}

fn write_headline<W: fmt::Write>(
    err: &CliError<'_>,
    opts: ErrorRenderOpts,
    palette: ErrorPalette,
    out: &mut W,
) -> fmt::Result {
    if opts.box_chrome {
        write!(out, "{}  ", palette.err_word.paint("error"))?;
    } else {
        out.write_str("error: ")?;
    }
    match *err {
        CliError::UnknownSubcommand { name, .. } => {
            out.write_str("unknown command ")?;
            write_code(out, "", name, "", opts, palette)
        }
        CliError::UnknownFlag { flag, .. } => {
            out.write_str("unknown option ")?;
            write_code(out, "--", flag, "", opts, palette)
        }
        CliError::UnknownShort { flag, .. } => {
            out.write_str("unknown short flag ")?;
            if opts.color {
                write!(out, "{}", palette.subject.paint(ShortSafe(flag)))
            } else {
                write!(out, "`{}`", ShortSafe(flag))
            }
        }
        CliError::RenamedCommand { old, instead } => {
            out.write_str("no ")?;
            write_code(out, "", old, "", opts, palette)?;
            out.write_str(" command: ")?;
            write_inline_rich(out, instead, opts, palette)
        }
        CliError::PassthroughNotAllowed { command } => {
            write_code(out, "", command, "", opts, palette)?;
            out.write_str(" does not accept ")?;
            write_code(out, "--", "", "", opts, palette)?;
            out.write_str(" passthrough arguments")
        }
        CliError::MissingValue { opt } => {
            out.write_str("option ")?;
            write_code(out, "--", opt, "", opts, palette)?;
            out.write_str(" requires a value")
        }
        CliError::MissingRequiredOpt { opt } => {
            out.write_str("missing required option ")?;
            write_code(out, "--", opt, "", opts, palette)
        }
        CliError::MissingRequiredPositional { name } => {
            out.write_str("missing required argument ")?;
            write_code(out, "<", name, ">", opts, palette)
        }
        CliError::DuplicateOpt { opt } => {
            out.write_str("option ")?;
            write_code(out, "--", opt, "", opts, palette)?;
            out.write_str(" may only be passed once")
        }
        CliError::UnexpectedValue { flag } => {
            out.write_str("flag ")?;
            write_code(out, "--", flag, "", opts, palette)?;
            out.write_str(" does not take a value")
        }
        CliError::UnexpectedPositional { value } => {
            out.write_str("unexpected argument ")?;
            write_code(out, "", value, "", opts, palette)
        }
        CliError::InvalidValue { opt, value } => {
            out.write_str("invalid value ")?;
            write_code(out, "", value, "", opts, palette)?;
            out.write_str(" for option ")?;
            write_code(out, "--", opt, "", opts, palette)
        }
        CliError::InvalidPossibleValue { opt, value, .. } => {
            out.write_str("invalid value ")?;
            write_code(out, "", value, "", opts, palette)?;
            out.write_str(" for ")?;
            write_code(out, "", opt, "", opts, palette)
        }
        CliError::Alloc(ref e) => write!(out, "allocation failed ({e})"),
    }
}

#[expect(clippy::too_many_arguments, reason = "zero-alloc callout renderer taking explicit borrowed state and options")]
fn write_fix_box<W: fmt::Write>(
    spec: &CommandSpec<'_>,
    args: &[&str],
    err: &CliError<'_>,
    ctx: &FailureContext<'_>,
    cmd_width: usize,
    opts: ErrorRenderOpts,
    palette: ErrorPalette,
    out: &mut W,
) -> fmt::Result {
    const INDENT: usize = 2;
    const TITLE: &str = "fix";
    const LABEL: &str = "Did you mean";
    const GAP: usize = 3;

    let g = if opts.unicode { &UNICODE_BOX } else { &ASCII_BOX };
    let max_inner = usize::from(opts.width.max(20)).saturating_sub(INDENT + 2).max(16);
    // `  Did you mean   <cmd>  `
    let row_content_w = cmd_width.saturating_add(2 + LABEL.len() + GAP);
    let desired_inner = row_content_w.saturating_add(2).max(TITLE.len() + 6);
    let min_inner = 42usize.min(max_inner);
    let inner = desired_inner.clamp(min_inner, max_inner);

    // Top border: `  ╭─ fix ───────────────────╮`
    write_spaces(out, INDENT)?;
    write!(out, "{}", palette.border.paint(g.tl))?;
    write!(out, "{}", palette.border.paint(g.h))?;
    out.write_char(' ')?;
    write!(out, "{}", palette.fix_title.paint(TITLE))?;
    out.write_char(' ')?;
    let header_used = 3 + TITLE.len();
    let top_fill = inner.saturating_sub(header_used);
    write_repeat_styled(out, g.h, top_fill, palette.border)?;
    write!(out, "{}", palette.border.paint(g.tr))?;
    out.write_char('\n')?;

    // Content row: `  │  Did you mean   <cmd>  │`
    // On narrow terminals where the command overflows `inner`, leave the right border open so
    // copy-pasting never splits a shell command (`design-ux` rule).
    write_spaces(out, INDENT)?;
    write!(out, "{}", palette.border.paint(g.v))?;
    out.write_str("  ")?;
    write!(out, "{}", palette.accent.paint(LABEL))?;
    write_spaces(out, GAP)?;

    struct BoldCmd<'a, 'b> {
        spec: &'a CommandSpec<'a>,
        args: &'b [&'a str],
        err: &'b CliError<'a>,
        ctx: &'b FailureContext<'a>,
    }
    impl fmt::Display for BoldCmd<'_, '_> {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            let _ = write_suggested_command(self.spec, self.args, self.err, self.ctx, f)?;
            Ok(())
        }
    }

    write!(out, "{}", palette.cmd.paint(BoldCmd { spec, args, err, ctx }))?;
    if row_content_w <= inner {
        write_spaces(out, inner - row_content_w)?;
        write!(out, "{}", palette.border.paint(g.v))?;
    }
    out.write_char('\n')?;

    // Bottom border: `  ╰─────────────────────────╯`
    write_spaces(out, INDENT)?;
    write!(out, "{}", palette.border.paint(g.bl))?;
    write_repeat_styled(out, g.h, inner, palette.border)?;
    write!(out, "{}", palette.border.paint(g.br))?;
    out.write_char('\n')
}

fn write_commands_footer<W: fmt::Write>(
    active: &CommandSpec<'_>,
    opts: ErrorRenderOpts,
    palette: ErrorPalette,
    out: &mut W,
) -> fmt::Result {
    const PREFIX: &str = "  commands: ";
    const CONT_INDENT: usize = PREFIX.len();
    let max_cols = usize::from(opts.width.max(20));

    write!(out, "{}", palette.dim.paint(PREFIX))?;
    let mut col = PREFIX.len();
    let mut first = true;
    for sub in active.subcommands {
        if sub.hidden {
            continue;
        }
        let sep_w = if first { 0 } else { 2 };
        let name_w = sub.name.len();
        let next_col = col.saturating_add(sep_w).saturating_add(name_w);
        if opts.box_chrome && !first && next_col > max_cols {
            write!(out, "{}", palette.dim.paint(","))?;
            out.write_char('\n')?;
            write_spaces(out, CONT_INDENT)?;
            write!(out, "{}", palette.dim.paint(sub.name))?;
            col = CONT_INDENT + name_w;
        } else {
            if !first {
                write!(out, "{}", palette.dim.paint(", "))?;
            }
            write!(out, "{}", palette.dim.paint(sub.name))?;
            col = next_col;
        }
        first = false;
    }
    out.write_char('\n')
}

fn write_possible_values_footer<W: fmt::Write>(
    allowed: &[super::PossibleValue<'_>],
    _opts: ErrorRenderOpts,
    palette: ErrorPalette,
    out: &mut W,
) -> fmt::Result {
    write!(out, "{}", palette.dim.paint("  possible values: "))?;
    let mut first = true;
    for pv in allowed {
        if pv.hidden {
            continue;
        }
        if !first {
            write!(out, "{}", palette.dim.paint(", "))?;
        }
        write!(out, "{}", palette.dim.paint(pv.name))?;
        first = false;
    }
    out.write_char('\n')
}

fn write_help_footer<W: fmt::Write>(
    path: &[&str],
    opts: ErrorRenderOpts,
    palette: ErrorPalette,
    out: &mut W,
) -> fmt::Result {
    struct HelpInvocation<'a>(&'a [&'a str]);
    impl fmt::Display for HelpInvocation<'_> {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            for (i, seg) in self.0.iter().enumerate() {
                if i > 0 {
                    f.write_char(' ')?;
                }
                write_safe_str(f, seg)?;
            }
            f.write_str(" --help")
        }
    }

    if opts.color {
        write!(
            out,
            "{}{}{}\n",
            palette.dim.paint("  run "),
            palette.dim.paint(HelpInvocation(path)),
            palette.dim.paint(" for full usage"),
        )
    } else {
        write!(out, "  run `{}` for full usage\n", HelpInvocation(path))
    }
}

fn write_spaces<W: fmt::Write>(out: &mut W, count: usize) -> fmt::Result {
    for _ in 0..count {
        out.write_char(' ')?;
    }
    Ok(())
}

fn write_repeat_styled<W: fmt::Write>(
    out: &mut W,
    piece: &str,
    count: usize,
    style: Style,
) -> fmt::Result {
    struct Repeat<'a>(&'a str, usize);
    impl fmt::Display for Repeat<'_> {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            for _ in 0..self.1 {
                f.write_str(self.0)?;
            }
            Ok(())
        }
    }
    if count == 0 {
        return Ok(());
    }
    write!(out, "{}", style.paint(Repeat(piece, count)))
}

// ---------------------------------------------------------------------------
// Hostile-byte sanitization & shell-safe token quoting (zero-alloc)
// ---------------------------------------------------------------------------

#[inline]
const fn needs_escape(c: char) -> bool {
    matches!(
        c,
        '\u{0}'..='\u{1f}'
            | '\u{7f}'..='\u{9f}'
            | '\u{200e}'
            | '\u{200f}'
            | '\u{202a}'..='\u{202e}'
            | '\u{2066}'..='\u{2069}'
            | '\u{2028}'
            | '\u{2029}'
    )
}

fn write_safe_char<W: fmt::Write>(out: &mut W, c: char) -> fmt::Result {
    if !needs_escape(c) {
        return out.write_char(c);
    }
    match c {
        '\x1b' => out.write_str("\\x1b"),
        '\n' => out.write_str("\\n"),
        '\r' => out.write_str("\\r"),
        '\t' => out.write_str("\\t"),
        '\0' => out.write_str("\\0"),
        other => write!(out, "\\u{{{:x}}}", u32::from(other)),
    }
}

fn write_safe_str<W: fmt::Write>(out: &mut W, s: &str) -> fmt::Result {
    if !s.chars().any(needs_escape) {
        return out.write_str(s);
    }
    for c in s.chars() {
        write_safe_char(out, c)?;
    }
    Ok(())
}

fn needs_shell_quotes(s: &str) -> bool {
    if s.is_empty() {
        return true;
    }
    s.bytes().any(|b| {
        matches!(
            b,
            b' ' | b'\t' | b'\n' | b'\r' | b'\'' | b'"' | b'\\' | b'$' | b'`' | b';' | b'|'
                | b'&' | b'<' | b'>' | b'(' | b')' | b'*' | b'?' | b'[' | b']' | b'#' | b'~'
        )
    })
}

fn write_shell_token<W: fmt::Write>(out: &mut W, token: &str) -> fmt::Result {
    if !needs_shell_quotes(token) {
        return write_safe_str(out, token);
    }
    out.write_char('\'')?;
    for c in token.chars() {
        if c == '\'' {
            out.write_str("'\\''")?;
        } else {
            write_safe_char(out, c)?;
        }
    }
    out.write_char('\'')
}

/// Zero-allocation `fmt::Write` measuring terminal display column width.
struct WidthMeasure {
    width: usize,
}

impl WidthMeasure {
    const fn new() -> Self {
        Self { width: 0 }
    }
}

impl fmt::Write for WidthMeasure {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        if s.is_ascii() {
            for &b in s.as_bytes() {
                if (0x20..=0x7e).contains(&b) {
                    self.width = self.width.saturating_add(1);
                }
            }
        } else {
            for ch in s.chars() {
                self.width = self.width.saturating_add(char_width(ch));
            }
        }
        Ok(())
    }
}
