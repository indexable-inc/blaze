//! Local risk signals and signed projections. Only graph.rs supplies evidence
//! from other methods, so embedding happens after graph construction.

use crate::{
    proc::fnv1a_64,
    types::{Fields, Function, Names},
};

pub const MOTIF_DIM: usize = 64;
pub const SKETCH_DIM: usize = 128;
pub const EMBED_DIM: usize = MOTIF_DIM + SKETCH_DIM;

// Keep index, wire name and prior strength together. Indices are persistent
// coordinates in the ledger, so changes require an index format migration.
macro_rules! motifs {
    ($($id:ident = $n:literal, $name:literal, $weight:literal;)*) => {
        $(pub const $id: usize = $n;)*
        pub const MOTIF_NAMES: [&str; MOTIF_DIM] = [$($name),*];
        const WEIGHTS: [f32; MOTIF_DIM] = [$($weight),*];
        const _: () = {
            let indices = [$($id),*];
            let mut i = 0;
            while i < MOTIF_DIM {
                assert!(indices[i] == i);
                i += 1;
            }
        };
    }
}

motifs! {
    FLAG_TRY = 0, "state_flag_mut_with_try", 1.45;
    FLAG_ERR = 1, "state_flag_mut_return_err", 1.25;
    FLAG_NO_RESET = 2, "state_flag_without_reset", 0.70;
    WILDCARD = 3, "wildcard_match_arm", 0.24;
    OK = 4, "ok_drop", 0.38;
    OK_TRY = 5, "ok_try", 0.36;
    IGNORED = 6, "let_ignored", 0.44;
    UNSAFE = 7, "unsafe_block", 0.33;
    UNSAFE_FN = 8, "unsafe_fn", 0.39;
    RAW_CAST = 9, "raw_pointer_cast", 0.65;
    RAW_TYPE = 10, "raw_pointer_type", 0.26;
    ARITH = 11, "unchecked_arithmetic", 0.08;
    MAGIC_SUB = 12, "magic_byte_subtraction", 0.75;
    INDEX = 13, "unchecked_index", 0.17;
    NESTED = 14, "nested_loop", 0.40;
    LINEAR = 15, "linear_scan_in_loop", 0.82;
    QUADRATIC = 16, "linear_scan_in_nested_loop", 1.15;
    LINT = 17, "lint_allow", 0.23;
    TODO = 18, "todo_macro", 0.68;
    INCOMPLETE = 19, "unimplemented_macro", 0.68;
    PANIC = 20, "panic_macro", 0.55;
    UNREACHABLE = 21, "unreachable_macro", 0.50;
    UNWRAP = 22, "unwrap_non_test", 0.37;
    EXPECT = 23, "expect_non_test", 0.29;
    ENV = 24, "environment_read", 0.25;
    ALLOWLIST = 25, "hardcoded_string_allowlist", 0.25;
    ALLOC_LOOP = 26, "arena_in_loop", 0.65;
    ALLOC_PARSE = 27, "arena_in_decode", 0.44;
    LOCK_TRY = 28, "lock_across_try", 0.78;
    LOCK_CALL = 29, "lock_across_call", 0.32;
    CLONE = 30, "structural_clone", 0.14;
    NEAR_CLONE = 31, "near_clone_drift", 0.61;
    ASYMMETRY = 32, "coupled_field_asymmetry", 0.68;
    SPLIT_WRITER = 33, "split_writer_bundle", 0.74;
    COUPLED_BOOL = 34, "coupled_bool_flag_bundle", 0.90;
    LOCK_LOOP = 35, "lock_in_loop", 0.66;
    DEEP = 36, "deep_nesting", 0.19;
    FANOUT = 37, "high_branch_fanout", 0.22;
    NARROW = 38, "cast_truncation", 0.35;
    TRANSMUTE = 39, "transmute", 0.95;
    FROM_RAW = 40, "from_raw", 0.83;
    FORGET = 41, "mem_forget", 0.51;
    STATIC_MUT = 42, "static_mut", 0.86;
    FS_WRITE = 43, "non_atomic_fs_write", 0.57;
    STRING_SLICE = 44, "string_byte_slice", 0.48;
    FLOAT_EQ = 45, "float_equality", 0.38;
    UTF8 = 46, "unchecked_utf8", 0.90;
    CLONE_LOOP = 47, "clone_in_loop", 0.42;
    FORMAT_LOOP = 48, "format_in_loop", 0.46;
    MAGIC_LEN = 49, "magic_without_len_check", 0.74;
    QUESTION = 50, "try_operator", 0.02;
    RETURN_ERR = 51, "early_return_err", 0.04;
    LOCK = 52, "lock_acquisition", 0.15;
    FLAG_WRITE = 53, "state_flag_write", 0.12;
    DIVISION = 54, "unchecked_division", 0.16;
    SHIFT = 55, "unchecked_shift", 0.16;
    RECURSION = 56, "recursive_call", 0.21;
    LOOP = 57, "unbounded_loop", 0.19;
    HEAP_LOOP = 58, "allocation_in_loop", 0.35;
    UNCHECKED = 59, "unchecked_access", 0.79;
    WRAPPING = 60, "wrapping_arithmetic", 0.21;
    DEFAULT = 61, "error_default", 0.25;
    ARENA = 62, "arena_pass_through", 0.09;
    LOCK_WAIT = 63, "lock_across_await", 1.28;
}

/// Saturate repeated sightings within a function. The probability-like scale
/// gives one strong signal ~0.5, and several independent strong signals ~0.9.
pub fn prior(counts: &[u32; MOTIF_DIM]) -> f32 {
    let evidence: f32 = counts
        .iter()
        .zip(WEIGHTS)
        .map(|(&n, weight)| weight * (1.0 + f32::from(n.min(8).to_le_bytes()[0])).log2())
        .sum();
    1.0 - (-0.5 * evidence).exp()
}

pub fn stems(name: &str) -> Vec<String> {
    let mut parts = Vec::new();
    for word in name
        .split(|c: char| !c.is_alphanumeric())
        .filter(|s| !s.is_empty())
    {
        let mut start = 0;
        let mut lower = false;
        let mut chars = word.char_indices().peekable();
        while let Some((at, c)) = chars.next() {
            if at > start
                && c.is_uppercase()
                && (lower || chars.peek().is_some_and(|(_, next)| next.is_lowercase()))
            {
                parts.push(word[start..at].to_lowercase());
                start = at;
            }
            lower = c.is_lowercase() || c.is_numeric();
        }
        parts.push(word[start..].to_lowercase());
    }
    parts
}

/// Round the wide accumulator once to the stored IEEE binary32 score.
/// Normal values drop 29 fraction bits, rounding halfway cases to even.
/// Adding 2^-97 gives subnormals the required 2^-149 spacing in binary64.
pub(crate) fn score_f32(value: f64) -> f32 {
    let sign = u32::from(value.is_sign_negative()) << 31;
    let magnitude = value.abs();
    let bits = magnitude.to_bits();
    let payload = if magnitude.is_nan() {
        return f32::NAN;
    } else if magnitude < f64::from(f32::MIN_POSITIVE) {
        const BIAS: u64 = (1023 - 97) << 52;
        (magnitude + f64::from_bits(BIAS)).to_bits() - BIAS
    } else if bits >= (1023 + 128) << 52 {
        return f32::from_bits(sign | f32::INFINITY.to_bits());
    } else {
        let biased = bits - ((1023 - 127) << 52);
        (biased + ((1 << 28) - 1) + ((biased >> 29) & 1)) >> 29
    };
    f32::from_bits(sign | u32::try_from(payload).unwrap_or(f32::NAN.to_bits()))
}

fn normalize(xs: &mut [f32], scale: f32) {
    // Widen before squaring and scaling, even for subnormal f32 inputs.
    let norm = xs.iter().map(|&v| f64::from(v).powi(2)).sum::<f64>().sqrt();
    if !norm.is_finite() {
        xs.fill(0.0);
    } else if norm > 0.0 {
        let factor = f64::from(scale) / norm;
        for x in xs {
            *x = score_f32(f64::from(*x) * factor);
        }
    }
}

pub fn sketch(grams: &[u64], words: &[String]) -> [f32; SKETCH_DIM] {
    let mut out = [0.0; SKETCH_DIM];
    let mut add = |hash: u64, weight: f32| {
        // The low byte retains every bucket bit for the 128-wide sketch.
        let bucket = usize::from(hash.to_le_bytes()[0]) % SKETCH_DIM;
        out[bucket] += if hash >> 63 == 0 { weight } else { -weight };
    };
    for &hash in grams {
        add(hash, 1.0);
    }
    for word in words {
        add(fnv1a_64(word.as_bytes()), 0.32);
    }
    normalize(&mut out, 1.0);
    out
}

pub fn embed(counts: &[u32; MOTIF_DIM], sketch: &[f32; SKETCH_DIM]) -> [f32; EMBED_DIM] {
    let mut out = [0.0; EMBED_DIM];
    let (motifs, structure) = out.split_at_mut(MOTIF_DIM);
    for ((x, &n), w) in motifs.iter_mut().zip(counts).zip(WEIGHTS) {
        *x = (1.0 + score_f32(f64::from(n))).ln() * (w + 0.1).sqrt();
    }
    normalize(motifs, 0.8);
    structure.copy_from_slice(sketch);
    normalize(structure, 0.6);
    if out.iter().all(|&x| x == 0.0) {
        out[MOTIF_DIM] = 1.0;
    }
    normalize(&mut out, 1.0);
    out
}

fn token<'a>(tokens: &[&'a str], at: usize) -> &'a str {
    tokens.get(at).copied().unwrap_or("")
}

fn pointer(tokens: &[&str], i: usize) -> bool {
    token(tokens, i) == "*" && matches!(token(tokens, i + 1), "mut" | "const")
}

fn string_literal(t: &str) -> bool {
    t.starts_with('"') || (t.starts_with('r') && t.contains('"'))
}

fn float(t: &str) -> bool {
    t.ends_with("f32")
        || t.ends_with("f64")
        || (t.as_bytes().first().is_some_and(u8::is_ascii_digit) && t.contains('.'))
}

fn value(t: &str) -> bool {
    matches!(t, ")" | "]")
        || (t
            .chars()
            .next()
            .is_some_and(|c| c.is_alphanumeric() || c == '_')
            && !matches!(
                t,
                "let" | "return" | "in" | "mut" | "as" | "const" | "static"
            ))
}

fn signature_counts(tokens: &[&str], counts: &mut [u32; MOTIF_DIM]) {
    for (i, &t) in tokens.iter().enumerate() {
        if pointer(tokens, i) {
            counts[RAW_TYPE] += 1;
        }
        if t == "allow" && token(tokens, i + 1) == "(" {
            counts[LINT] += 1;
        }
    }
}

fn field_counts(f: &Function, fields: Option<&Fields>, counts: &mut [u32; MOTIF_DIM]) {
    for name in &f.writes {
        if fields.is_some_and(|s| s.bools.contains(name)) || f.bool_assignments.contains(name) {
            counts[FLAG_WRITE] += 1;
            counts[FLAG_NO_RESET] += u32::from(!f.resets.contains(name));
            counts[FLAG_TRY] += u32::from(counts[QUESTION] > 0);
            counts[FLAG_ERR] += u32::from(counts[RETURN_ERR] > 0);
        }
    }
}

fn method(name: &str, arg: &str, loops: usize, test: bool, counts: &mut [u32; MOTIF_DIM]) {
    if name == "ok" {
        counts[OK] += 1;
    } else if name == "unwrap" && !test {
        counts[UNWRAP] += 1;
    } else if name == "expect" && !test {
        counts[EXPECT] += 1;
    } else if matches!(
        name,
        "unwrap_or" | "unwrap_or_default" | "unwrap_or_else" | "map_or"
    ) {
        counts[DEFAULT] += 1;
    }
    if loops > 0 {
        if matches!(
            name,
            "position" | "contains" | "find" | "any" | "retain" | "rposition" | "find_map"
        ) || (name == "remove" && arg == "0")
        {
            counts[LINEAR] += 1;
            counts[QUADRATIC] += u32::from(loops > 1);
        }
        if matches!(name, "clone" | "to_owned" | "to_string" | "to_vec") {
            counts[CLONE_LOOP] += 1;
        }
    }
}

fn macros(name: &str, in_loop: bool, counts: &mut [u32; MOTIF_DIM]) {
    if name == "todo" {
        counts[TODO] += 1;
    } else if name == "unimplemented" {
        counts[INCOMPLETE] += 1;
    } else if name == "panic" {
        counts[PANIC] += 1;
    } else if name == "unreachable" {
        counts[UNREACHABLE] += 1;
    } else if in_loop && name == "format" {
        counts[FORMAT_LOOP] += 1;
    } else if in_loop && name == "vec" {
        counts[HEAP_LOOP] += 1;
    } else if matches!(name, "env" | "option_env") {
        counts[ENV] += 1;
    }
}

fn operations(body: &[&str], i: usize, counts: &mut [u32; MOTIF_DIM]) {
    let t = body[i];
    let prev = token(body, i.wrapping_sub(1));
    let next = token(body, i + 1);
    if pointer(body, i) {
        counts[RAW_TYPE] += 1;
        counts[RAW_CAST] += u32::from(prev == "as");
    } else if (value(prev) && matches!(t, "-" | "+" | "*" | "-=" | "+=" | "*="))
        || t.starts_with("unchecked_")
    {
        counts[ARITH] += 1;
        if matches!(t, "-" | "-=")
            && matches!(
                next.split(['u', 'i']).next().unwrap_or(""),
                "8" | "16" | "24" | "32" | "64" | "4096" | "4_096"
            )
        {
            counts[MAGIC_SUB] += 1;
        }
    } else if matches!(t, "/" | "%" | "/=" | "%=") {
        counts[DIVISION] += 1;
    } else if matches!(t, "<<=" | ">>=" | "<<" | ">>") || (matches!(t, "<" | ">") && next == t) {
        counts[SHIFT] += 1;
    } else if t == "as" && matches!(next, "u8" | "u16" | "u32" | "i8" | "i16" | "i32" | "f32") {
        counts[NARROW] += 1;
    } else if t.starts_with("wrapping_") {
        counts[WRAPPING] += 1;
    } else if matches!(t, "transmute" | "transmute_copy") {
        counts[TRANSMUTE] += 1;
    } else if matches!(
        t,
        "from_raw" | "from_raw_parts" | "from_raw_parts_mut" | "from_raw_fd"
    ) {
        counts[FROM_RAW] += 1;
    } else if matches!(t, "from_utf8_unchecked" | "from_utf8_unchecked_mut") {
        counts[UTF8] += 1;
    } else if t.ends_with("_unchecked") || t.ends_with("_unchecked_mut") {
        counts[UNCHECKED] += 1;
    } else if t == "static" && next == "mut" {
        counts[STATIC_MUT] += 1;
    } else if t == "forget" && next == "(" {
        counts[FORGET] += 1;
    }
}

/// Lexical approximation to guard lifetimes. A binding survives its acquisition
/// statement until an explicit drop or the closing brace of its scope.
fn guard_params<'a>(sig: &[&'a str], f: &Function) -> Vec<(&'a str, usize)> {
    let mut held = Vec::new();
    for (i, &name) in sig.iter().enumerate() {
        if f.locks.contains(name)
            && token(sig, i + 1) == ":"
            && sig[i + 2..]
                .iter()
                .take_while(|&&s| !matches!(s, "," | ")"))
                .any(|s| s.ends_with("Guard"))
        {
            held.push((name, 0));
        }
    }
    held
}

fn param_types(sig: &[&str], wanted: &[&str]) -> Names {
    let mut names = Names::new();
    for (i, &t) in sig.iter().enumerate() {
        if i > 0
            && t == ":"
            && sig[i + 1..]
                .iter()
                .take_while(|&&s| !matches!(s, "," | ")"))
                .any(|s| wanted.contains(s))
        {
            names.insert(sig[i - 1].to_owned());
        }
    }
    names
}

pub fn analyze(
    sig: &[&str],
    body: &[&str],
    f: &Function,
    fields: Option<&Fields>,
) -> [u32; MOTIF_DIM] {
    let mut counts = [0; MOTIF_DIM];
    counts[UNSAFE_FN] = u32::from(f.is_unsafe);
    signature_counts(sig, &mut counts);
    let strings = param_types(sig, &["str", "String"]);
    let floats = param_types(sig, &["f32", "f64"]);
    let helper = stems(&f.name)
        .iter()
        .any(|s| matches!(s.as_str(), "decode" | "parse" | "read" | "deserialize"));
    let mut loops = 0usize;
    let mut pending_loop = false;
    let mut held = guard_params(sig, f);
    let mut binding = None;
    let mut acquiring = false;
    let mut scopes = Vec::new();
    let mut peak = 0;
    let mut branches = 0u32;
    let mut header = false;
    let mut length = false;
    let mut allowlist = false;

    for (i, &t) in body.iter().enumerate() {
        let prev = token(body, i.wrapping_sub(1));
        let prev2 = token(body, i.wrapping_sub(2));
        let next = token(body, i + 1);
        let arg = token(body, i + 2);
        operations(body, i, &mut counts);
        if matches!(t, "for" | "while" | "loop") {
            pending_loop = true;
            if t == "loop" {
                counts[LOOP] += 1;
            }
        } else if t == "{" {
            scopes.push(loops);
            peak = peak.max(scopes.len());
            if pending_loop {
                loops += 1;
                counts[NESTED] += u32::from(loops > 1);
                counts[LOCK_LOOP] += u32::from(!held.is_empty());
                pending_loop = false;
            }
        } else if t == "}" {
            if let Some(outer_loops) = scopes.pop() {
                loops = outer_loops;
                held.retain(|&(_, depth)| depth <= scopes.len());
            }
            binding = None;
            acquiring = false;
        } else if t == ";" {
            pending_loop = false;
            // The acquisition's own .await or ? precedes the binding.
            if let Some(name) = binding.filter(|_| acquiring) {
                held.push((name, scopes.len()));
            }
            binding = None;
            acquiring = false;
        } else if t == "let" {
            let name = if next == "mut" { arg } else { next };
            binding = (name != "_" && value(name)).then_some(name);
            acquiring = false;
            if next == "_" && matches!(arg, "=" | ":") {
                counts[IGNORED] += 1;
            }
        } else if t == "?" {
            counts[QUESTION] += 1;
            counts[LOCK_TRY] += u32::from(!held.is_empty());
        } else if t == "await" && !held.is_empty() {
            counts[LOCK_WAIT] += 1;
        } else if t == "return" && next == "Err" {
            counts[RETURN_ERR] += 1;
        } else if t == "unsafe" && next == "{" {
            counts[UNSAFE] += 1;
        } else if t == "allow" && prev == "[" {
            counts[LINT] += 1;
        } else if t == "_" && next == "=>" {
            counts[WILDCARD] += 1;
        } else if t == "[" && value(prev) {
            counts[INDEX] += 1;
            if (strings.contains(prev) || matches!(prev, "str" | "text" | "s" | "string"))
                && body[i + 1..]
                    .iter()
                    .take(16)
                    .take_while(|&&s| s != "]")
                    .any(|&s| matches!(s, ".." | "..="))
            {
                counts[STRING_SLICE] += 1;
            }
        } else if matches!(t, "==" | "!=")
            && (float(prev) || float(next) || floats.contains(prev) || floats.contains(next))
        {
            counts[FLOAT_EQ] += 1;
        }
        if matches!(t, "if" | "=>" | "&&" | "||") {
            branches += 1;
        }
        if next == "!" {
            macros(t, loops > 0, &mut counts);
        }
        if t == "env"
            && next == "::"
            && matches!(
                arg,
                "var" | "var_os" | "vars" | "vars_os" | "args" | "args_os"
            )
        {
            counts[ENV] += 1;
        }
        if t == "fs" && next == "::" && arg == "write" {
            counts[FS_WRITE] += 1;
        }
        if string_literal(t) && ((matches!(next, "," | "|") && string_literal(arg)) || next == "=>")
        {
            allowlist = true;
        }
        header |=
            t.contains("MAGIC") || t.starts_with("b\"") || (t.starts_with("br") && t.contains('"'));
        length |= matches!(
            t,
            "len" | "get" | "starts_with" | "strip_prefix" | "read_exact"
        );
        let arena = t == "new_in"
            || f.allocs.contains(t)
            || (prev == "."
                && prev2 == "self"
                && (fields.is_some_and(|s| s.allocs.contains(t))
                    || matches!(t, "bump" | "frame" | "arena" | "alloc" | "allocator")));
        if arena {
            counts[ARENA] += 1;
            counts[ALLOC_LOOP] += u32::from(loops > 0);
            counts[ALLOC_PARSE] += u32::from(helper);
        }

        if next != "(" {
            continue;
        }
        if prev == "." {
            method(t, arg, loops, f.test, &mut counts);
            if t == "ok" && arg == ")" && token(body, i + 3) == "?" {
                counts[OK_TRY] += 1;
            }
        }
        if loops > 0
            && matches!(t, "new" | "with_capacity")
            && prev == "::"
            && matches!(prev2, "Vec" | "String" | "HashMap" | "Box" | "Arc" | "Rc")
        {
            counts[HEAP_LOOP] += 1;
        }
        if t == f.name.as_str() {
            counts[RECURSION] += 1;
        }
        let lock_receiver = token(body, i.wrapping_sub(2));
        let acquire = matches!(t, "lock" | "try_lock" | "read_lock" | "write_lock")
            || (matches!(t, "read" | "write" | "try_read" | "try_write")
                && (f.locks.contains(lock_receiver)
                    || lock_receiver.contains("lock")
                    || fields.is_some_and(|s| s.locks.contains(lock_receiver))));
        if acquire {
            counts[LOCK] += 1;
            counts[LOCK_LOOP] += u32::from(loops > 0);
            acquiring = binding.is_some();
        } else if t == "drop" && token(body, i + 3) == ")" {
            if let Some(pos) = held.iter().rposition(|&(name, _)| name == arg) {
                held.remove(pos);
            }
        } else if !held.is_empty()
            && value(t)
            && !matches!(t, "if" | "while" | "match" | "unwrap" | "expect")
        {
            counts[LOCK_CALL] += 1;
        }
    }
    counts[DEEP] = u32::try_from(peak.saturating_sub(3)).unwrap_or(u32::MAX);
    counts[FANOUT] = branches.saturating_sub(6);
    counts[MAGIC_LEN] = u32::from(header && !length);
    counts[ALLOWLIST] = u32::from(allowlist);
    field_counts(f, fields, &mut counts);
    counts
}

#[cfg(test)]
mod tests {
    use super::{LOCK, LOCK_TRY, LOCK_WAIT, MOTIF_DIM, SKETCH_DIM, embed, score_f32, sketch};

    #[test]
    fn scores_round_to_nearest_even_at_precision_boundaries() {
        for value in [
            0.0,
            -0.0,
            f32::from_bits(1),
            f32::MIN_POSITIVE,
            -1.0,
            f32::MAX,
            f32::INFINITY,
        ] {
            assert_eq!(score_f32(f64::from(value)).to_bits(), value.to_bits());
        }
        let half_step = f64::from(f32::EPSILON) / 2.0;
        assert_eq!(score_f32(1.0 + half_step), 1.0);
        assert_eq!(score_f32(1.0 + 3.0 * half_step), 1.0 + 2.0 * f32::EPSILON);
        assert_eq!(score_f32(f64::from(f32::from_bits(3)) / 2.0).to_bits(), 2);
        assert_eq!(score_f32(-f64::MAX), f32::NEG_INFINITY);
        assert!(score_f32(f64::NAN).is_nan());
    }

    #[test]
    fn finite_embeddings() {
        let zero = sketch(&[0, 1_u64 << 63], &[]);
        assert_eq!(zero, [0.0; SKETCH_DIM]);
        for bad in [f32::NAN, f32::INFINITY, f32::NEG_INFINITY] {
            let vector = embed(&[0; MOTIF_DIM], &[bad; SKETCH_DIM]);
            assert!(vector.iter().all(|v| v.is_finite()));
        }
        for magnitude in [0.0, f32::from_bits(1), f32::MAX] {
            let mut input = zero;
            input[3] = magnitude;
            let vector = embed(&[0; MOTIF_DIM], &input);
            assert_eq!(vector.iter().map(|v| v * v).sum::<f32>(), 1.0);
            if magnitude > 0.0 {
                assert_eq!(vector[MOTIF_DIM + 3], 1.0);
            }
        }
    }

    #[test]
    fn guard_lifetime_starts_after_acquisition_and_ends_at_named_drop() {
        let parsed = crate::syntax::parse(
            "a",
            "src/lib.rs",
            "async fn work() {
                let guard = mutex.lock().await?;
                drop(other);
                run().await?;
                { drop(guard); }
                let _ = mutex.try_lock()?;
                finish().await?;
            }",
        );
        let counts = &parsed.functions[0].counts;
        assert_eq!(counts[LOCK], 2);
        assert_eq!(counts[LOCK_TRY], 1);
        assert_eq!(counts[LOCK_WAIT], 1);
    }
}
