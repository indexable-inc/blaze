//! Pure sans-IO tab-separated cache codec for persisting [`CliSpec`] keyed by `(mtime, len)`.

use core::fmt::Write as _;

use blaze_own::cap::String;
use blaze_own::{Alloc, DropWith, FixedString, LinearGuard};

use crate::{CliSpec, FlagSpec, SpecSource, SubcommandSpec};

// Four fixed bytes plus at most 39 and 20 decimal digits.
fn cache_header(bin_mtime: u128, bin_len: u64) -> Option<FixedString<63>> {
    let mut header = FixedString::new();
    match write!(header, "v2\t{bin_mtime}\t{bin_len}") {
        Ok(()) => Some(header),
        Err(_) => None,
    }
}

/// Encode `spec` with binary stamp `(bin_mtime, bin_len)` into `alloc`.
pub fn encode_cache_in<'a>(
    spec: &CliSpec<'_>,
    bin_mtime: u128,
    bin_len: u64,
    alloc: Alloc<'a>,
) -> LinearGuard<String, impl FnOnce(String) + 'a> {
    let mut out = LinearGuard::new(String::new(), move |s| s.drop_with(alloc));
    with alloc = alloc {
        // Never publish a partial header as a valid cache record.
        let Some(header) = cache_header(bin_mtime, bin_len) else { return out };
        out.push_str(header.as_str());
        out.push('\n');
        for f in spec.flags.iter() {
            out.push_str("F\t");
            if let Some(l) = f.long.as_ref() {
                push_sanitized(&mut out, l.as_str());
            }
            out.push('\t');
            if let Some(s) = f.short.as_ref() {
                push_sanitized(&mut out, s.as_str());
            }
            out.push('\t');
            if let Some(h) = f.value_hint.as_ref() {
                push_sanitized(&mut out, h.as_str());
            }
            out.push('\t');
            push_sanitized(&mut out, f.description.as_str());
            out.push('\n');
        }
        for s in spec.subcommands.iter() {
            out.push_str("S\t");
            push_sanitized(&mut out, s.name.as_str());
            out.push('\t');
            push_sanitized(&mut out, s.description.as_str());
            out.push('\n');
        }
        out.push_str("E\n");
    }
    out
}

/// Decode a cached spec only if its header matches `(bin_mtime, bin_len)`.
pub fn decode_cache_in<'a>(
    cmd: &str,
    raw: &str,
    bin_mtime: u128,
    bin_len: u64,
    alloc: Alloc<'a>,
) -> Option<CliSpec<'a>> {
    // A cut between complete rows must also invalidate the cache.
    let mut lines = raw.strip_suffix("\nE\n")?.split('\n');
    let header = lines.next()?;
    if header != cache_header(bin_mtime, bin_len)?.as_str() {
        return None;
    }
    let mut spec = CliSpec::empty_in(cmd, SpecSource::Help, alloc);
    with alloc = alloc {
        for line in lines {
            // Only separators may contain control characters.
            if line.chars().any(|ch| ch.is_control() && ch != '\t') {
                return None;
            }
            let mut parts = line.split('\t');
            match parts.next() {
                Some("F") => {
                    let long = parts.next()?;
                    let short = parts.next()?;
                    let hint = parts.next()?;
                    let desc = parts.next()?;
                    if parts.next().is_some() || (long.is_empty() && short.is_empty())
                        // Fish old-style long flags use a single dash.
                        || (!long.is_empty() && (!long.starts_with('-') || long.starts_with("---")
                            || !crate::literal_name(long.trim_start_matches('-'))))
                        || (!short.is_empty() && !crate::help_parser::is_valid_short_flag(short))
                    {
                        return None;
                    }
                    spec.flags.push(FlagSpec {
                        long: (!long.is_empty()).then(|| String::from_str(long)),
                        short: (!short.is_empty()).then(|| String::from_str(short)),
                        value_hint: (!hint.is_empty()).then(|| String::from_str(hint)),
                        description: String::from_str(desc),
                    });
                }
                Some("S") => {
                    let name = parts.next()?;
                    let desc = parts.next()?;
                    if parts.next().is_some() || name.starts_with('-') || !crate::literal_name(name) {
                        return None;
                    }
                    spec.subcommands.push(SubcommandSpec {
                        name: String::from_str(name),
                        description: String::from_str(desc),
                    });
                }
                Some(_) | None => return None,
            }
        }
    }
    Some(spec)
}

fn push_sanitized(out: &mut String, s: &str) using alloc: Alloc<'_> {
    for ch in s.chars() {
        if ch.is_control() {
            out.push(' ');
        } else {
            out.push(ch);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{decode_cache_in, encode_cache_in};
    use crate::manual::manual_spec_in;
    use crate::test_support::must_some;

    #[test]
    fn cache_round_trips_no_std() {
        let alloc = blaze_own::testing::heap().alloc();
        let spec = must_some(manual_spec_in("claude", None, alloc));
        let encoded = encode_cache_in(&spec, 42, 999, alloc);
        let decoded = must_some(decode_cache_in("claude", encoded.as_str(), 42, 999, alloc));
        assert_eq!(decoded.flags.len(), spec.flags.len());
        assert_eq!(decoded.subcommands.len(), spec.subcommands.len());
        assert!(decode_cache_in("claude", encoded.as_str(), 43, 999, alloc).is_none());
    }

    #[test]
    fn cache_requires_complete_rows_and_end_record() {
        let alloc = blaze_own::testing::heap().alloc();
        let raw = "v2\t0\t0\nF\t--first\t\t\t\nS\tshow\tShow it\nE\n";
        assert!(decode_cache_in("tool", raw, 0, 0, alloc).is_some());
        for cut in 0..raw.len() {
            assert!(decode_cache_in("tool", &raw[..cut], 0, 0, alloc).is_none());
        }
        for invalid in [
            "v1\t0\t0\n",
            "v2\t0\t0\nF\t--first\t\t\nE\n",
            "v2\t0\t0\nF\t--first\t\t\t\textra\nE\n",
            "v2\t0\t0\nS\tshow\nE\n",
            "v2\t0\t0\nS\tshow\t\textra\nE\n",
            "v2\t0\t0\nS\tshow\tShow it\r\nE\n",
            "v2\t0\t0\nS\tshow\t\x1b[2J\nE\n",
            "v2\t0\t0\nS\tshow\u{85}\tdesc\nE\n",
            "v2\t0\t0\nF\t\t\t\tmissing name\nE\n",
            "v2\t0\t0\nS\t\tmissing name\nE\n",
            "v2\t0\t0\nX\tshow\t\nE\n",
        ] {
            assert!(decode_cache_in("tool", invalid, 0, 0, alloc).is_none());
        }
    }

    #[test]
    fn cache_rejects_misclassified_names() {
        let alloc = blaze_own::testing::heap().alloc();
        for raw in [
            "v2\t0\t0\nF\tword\t\t\t\nE\n",
            "v2\t0\t0\nF\t--\t\t\t\nE\n",
            "v2\t0\t0\nF\t---bad\t\t\t\nE\n",
            "v2\t0\t0\nF\t\t--long\t\t\nE\n",
            "v2\t0\t0\nS\t--flag\t\nE\n",
        ] {
            assert!(decode_cache_in("tool", raw, 0, 0, alloc).is_none());
        }
        let old = "v2\t0\t0\nF\t-legacy\t-?\t\t\nE\n";
        assert!(decode_cache_in("tool", old, 0, 0, alloc).is_some());
        let rg = must_some(manual_spec_in("rg", None, alloc));
        let encoded = encode_cache_in(&rg, 0, 0, alloc);
        let decoded = must_some(decode_cache_in("rg", encoded.as_str(), 0, 0, alloc));
        assert!(decoded.flags.iter().any(|flag| flag.short.as_deref() == Some("-.")));
    }

    #[test]
    fn merge_keeps_first_match_after_learning_a_short_name() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut base = must_some(decode_cache_in(
            "tool",
            "v2\t0\t0\nF\t--first\t\t\t\nF\t--second\t-x\t\tsecond\nS\tshow\t\nE\n",
            0, 0, alloc,
        ));
        {
            let incoming = must_some(decode_cache_in(
                "tool",
                "v2\t0\t0\nF\t--first\t-x\t\t\nF\t\t-x\t<arg>\tfirst\nS\tshow\tShow it\nE\n",
                0, 0, alloc,
            ));
            base.merge_from(&incoming, alloc);
        }
        assert_eq!(base.flags.len(), 2);
        assert_eq!(base.flags[0].value_hint.as_deref(), Some("<arg>"));
        assert_eq!(base.flags[0].description.as_str(), "first");
        assert_eq!(base.flags[1].description.as_str(), "second");
        assert_eq!(base.subcommands.len(), 1);
        assert_eq!(base.subcommands[0].description.as_str(), "Show it");
    }
}
