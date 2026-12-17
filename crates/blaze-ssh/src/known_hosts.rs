//! Sans-IO OpenSSH `known_hosts` parser extracting unhashed hostnames & `[host]:port` entries.

use blaze_own::{Alloc, AllocFailure};
use blaze_own::cap::BTreeSet;

use crate::config::parse_port;
use crate::{Guarded, List, MAX_LINE_BYTES, Text};

const MAX_FILE_BYTES: usize = 8 * 1024 * 1024;
const MAX_LINES: usize = 65_536;
const MAX_SUGGESTIONS: usize = 65_536;

/// One concrete host entry parsed from `~/.ssh/known_hosts`.
#[derive(Debug, PartialEq, Eq)]
pub struct KnownHost<'a> {
    pub host: Text<'a>,
    pub port: Option<u16>,
}

/// Extract up to `limit` distinct suggestions in file order. Key checks are structural only.
/// Reject files over 8 MiB and inspect at most 65,536 lines for up to 65,536 suggestions.
/// If allocation fails, return an empty list so suggestions are never partial.
/// Never use this list to authenticate peers or determine revocation.
pub fn parse_known_hosts<'a>(text: &str, limit: usize, alloc: Alloc<'a>) -> List<'a, KnownHost<'a>> {
    with alloc = alloc {
        match collect_hosts(text, limit) {
            Ok(hosts) => hosts,
            Err(_) => List::new(),
        }
    }
}

fn collect_hosts<'a>(text: &str, limit: usize) -> Result<List<'a, KnownHost<'a>>, AllocFailure>
using alloc: Alloc<'a> {
    let mut out = List::new();
    if text.len() > MAX_FILE_BYTES {
        return Ok(out);
    }
    let limit = limit.min(MAX_SUGGESTIONS);
    let mut seen = Guarded::guard(BTreeSet::new());
    let mut key = List::new();
    for raw_line in text.lines().take(MAX_LINES) {
        if out.len() >= limit {
            break;
        }
        if raw_line.len() > MAX_LINE_BYTES || raw_line.bytes().any(|b| b.is_ascii_control() && b != b'\t') {
            continue;
        }
        let mut fields = raw_line.split_ascii_whitespace();
        let Some(hosts) = fields.next() else { continue };
        // Never retain a literal subset of a malformed or conditional host list.
        if hosts.split(',').any(|part| endpoint(part).is_none()) {
            continue;
        }
        let (Some(algorithm), Some(encoded)) = (fields.next(), fields.next()) else { continue };
        if !decode_key(encoded, &mut key)? || !matches_key(algorithm, key.as_slice()) {
            continue;
        }
        for part in hosts.split(',') {
            if out.len() >= limit {
                break;
            }
            let Some((host, port)) = endpoint(part) else { continue };
            let added = seen.data_mut().try_insert((host, port)).map_err(|refused| refused.why)?;
            if added {
                let host = Text::try_from_str(host)?;
                out.try_push(KnownHost { host, port })?;
            }
        }
    }
    Ok(out)
}

#[blaze::pure]
fn endpoint(part: &str) -> Option<(&str, Option<u16>)> {
    let (host, port) = if let Some(rest) = part.strip_prefix('[') {
        let (host, port) = rest.split_once("]:")?;
        (host, Some(parse_port(port)?))
    } else {
        (part, None)
    };
    if host.is_empty() || host.len() > 255 {
        return None;
    }
    if host.contains(':') {
        if !crate::config::valid_ipv6(host) {
            return None;
        }
    } else if host.strip_suffix('.').unwrap_or(host).split('.').any(|label| {
        label.is_empty() || label.len() > 63 || label.starts_with('-') || label.ends_with('-')
            || !label.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_'))
    }) {
        return None;
    }
    Some((host, port))
}

// Reuse a single line-bounded scratch buffer. Require canonical padding and unused bits.
fn decode_key(encoded: &str, key: &mut List<'_, u8>) -> Result<bool, AllocFailure> {
    key.data_mut().truncate(0);
    if encoded.len() > MAX_LINE_BYTES || encoded.len() % 4 != 0 {
        return Ok(false);
    }
    let body = encoded.trim_end_matches('=');
    if encoded.len().saturating_sub(body.len()) > 2 {
        return Ok(false);
    }
    let mut bits = 0_u8;
    let mut carry = 0_u8;
    for byte in body.bytes() {
        let value = match byte {
            b'A'..=b'Z' => byte.saturating_sub(b'A'),
            b'a'..=b'z' => byte.saturating_sub(b'a').saturating_add(26),
            b'0'..=b'9' => byte.saturating_sub(b'0').saturating_add(52),
            b'+' => 62,
            b'/' => 63,
            _ => return Ok(false),
        };
        if bits == 0 {
            carry = value.saturating_mul(4);
            bits = 6;
        } else {
            bits = bits.saturating_sub(2);
            let Some(high) = value.checked_shr(u32::from(bits)) else { return Ok(false) };
            key.try_push(carry | high)?;
            // Keep only the low bits left over from the emitted octet.
            carry = if bits == 0 {
                0
            } else {
                let shift = 8_u32.saturating_sub(u32::from(bits));
                let Some(low) = value.checked_shl(shift) else { return Ok(false) };
                low
            };
        }
    }
    Ok(carry == 0)
}

fn key_field<'a>(key: &mut &'a [u8]) -> Option<&'a [u8]> {
    let bytes = *key;
    let &[a, b, c, d, ref rest @ ..] = bytes else { return None };
    let Ok(len) = usize::try_from(u32::from_be_bytes([a, b, c, d])) else { return None };
    let field = rest.get(..len)?;
    *key = rest.get(len..)?;
    Some(field)
}

#[blaze::pure]
fn matches_key(algorithm: &str, mut key: &[u8]) -> bool {
    if key_field(&mut key) != Some(algorithm.as_bytes()) {
        return false;
    }
    let valid = match algorithm {
        "ssh-ed25519" => key_field(&mut key).is_some_and(|field| field.len() == 32),
        "ssh-rsa" => (0..2).all(|_| {
            key_field(&mut key).is_some_and(|field| match field {
                [0, second, ..] => *second >= 128,
                [1..=127, ..] => true,
                _ => false,
            })
        }),
        name => {
            let Some(curve) = name.strip_prefix("ecdsa-sha2-") else { return false };
            let size = match curve {
                "nistp256" => 65,
                "nistp384" => 97,
                "nistp521" => 133,
                _ => return false,
            };
            key_field(&mut key) == Some(curve.as_bytes())
                && key_field(&mut key).is_some_and(|point| point.len() == size && point.first() == Some(&4))
        }
    };
    valid && key.is_empty()
}

#[test]
fn known_hosts_requires_concrete_complete_endpoint_lists() {
    assert_eq!(endpoint("[fe80::1%en0]:2222"), Some(("fe80::1%en0", Some(2222))));
    let raw = "\
good,*.example ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA
other,[bad]:0 ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA
host:22 ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA
a..b ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA
[::1]:2222 ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA
";
    let hosts = parse_known_hosts(raw, 8, blaze_own::testing::heap().alloc());
    assert_eq!(hosts.len(), 1);
    assert_eq!(hosts.as_slice().first().map(|h| (h.host.as_str(), h.port)), Some(("::1", Some(2222))));
}

#[test]
fn known_hosts_counts_blank_lines_against_scan_limit() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut raw = blaze_own::FixedString::<{ MAX_LINES + 128 }>::new();
    for _ in 0..MAX_LINES {
        assert!(raw.try_push('\n').is_ok());
    }
    assert!(raw.try_push_str(
        "host ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
    ).is_ok());
    assert!(parse_known_hosts(raw.as_str(), usize::MAX, alloc).is_empty());
    let Some(at_limit) = raw.as_str().strip_prefix('\n') else { panic!("fixture") };
    assert_eq!(parse_known_hosts(at_limit, usize::MAX, alloc).len(), 1);
}
