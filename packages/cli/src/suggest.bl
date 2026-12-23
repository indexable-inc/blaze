//! Command and option suggestions for parser errors.

use super::{CommandSpec, has_long, has_short};

/// Maximum byte length of tokens compared by [`damerau_levenshtein`] (so every DP row fits in a
/// 64-byte stack array `[u8; 64]` with zero heap allocation).
pub const MAX_SUGGEST_TOKEN_LEN: usize = 63;

/// Maximum Damerau-Levenshtein edit distance considered for typo suggestions.
const MAX_SUGGESTION_DISTANCE: usize = 2;

/// Minimum length for unambiguous prefix matching when edit distance exceeds the threshold.
const MIN_PREFIX_LEN: usize = 2;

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
