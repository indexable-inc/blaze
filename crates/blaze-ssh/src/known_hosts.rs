//! Sans-IO OpenSSH `known_hosts` parser extracting unhashed hostnames & `[host]:port` entries.

use blaze_own::Alloc;
use blaze_own::cap::BTreeSet;

use crate::config::parse_port;
use crate::{Guarded, List, Text};

/// One concrete host entry parsed from `~/.ssh/known_hosts`.
#[derive(Debug, PartialEq, Eq)]
pub struct KnownHost<'a> {
    pub host: Text<'a>,
    pub port: Option<u16>,
}

/// Extract up to `limit` distinct suggestions in file order. Key checks are structural only.
/// Never use this list to authenticate peers or determine revocation.
pub fn parse_known_hosts<'a>(text: &str, limit: usize, alloc: Alloc<'a>) -> List<'a, KnownHost<'a>> {
    let mut out = with alloc = alloc { List::new() };
    let mut seen = with alloc = alloc { Guarded::guard(BTreeSet::new()) };
    let mut key = with alloc = alloc { List::new() };
    for raw_line in text.lines() {
        if out.len() >= limit {
            break;
        }
        if raw_line.len() > 64 * 1024 || raw_line.bytes().any(|b| b.is_ascii_control() && b != b'\t') {
            continue;
        }
        let mut fields = raw_line.split_ascii_whitespace();
        let Some(hosts) = fields.next() else { continue };
        if hosts.starts_with('#') || hosts.starts_with('@') || hosts.contains('|') || hosts.contains('!') {
            continue;
        }
        let (Some(algorithm), Some(encoded)) = (fields.next(), fields.next()) else { continue };
        if !decode_key(encoded, &mut key) || !matches_key(algorithm, &key) {
            continue;
        }
        for part in hosts.split(',') {
            if out.len() >= limit {
                break;
            }
            let Some((host, port)) = endpoint(part) else { continue };
            let added = with alloc = alloc { seen.data_mut().insert((host, port)) };
            if added {
                let host = with alloc = alloc { Text::from_str(host) };
                out.push(KnownHost { host, port });
            }
        }
    }
    out
}

#[blaze::pure]
fn endpoint(part: &str) -> Option<(&str, Option<u16>)> {
    let (host, port) = if let Some(rest) = part.strip_prefix('[') {
        let (host, port) = rest.split_once("]:")?;
        (host, Some(parse_port(port)?))
    } else {
        (part, None)
    };
    if host.is_empty() || host.len() > 255 || host.starts_with('-')
        || !host.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'.' | b'_' | b':'))
    {
        return None;
    }
    Some((host, port))
}

// Reuse a single line-bounded scratch buffer. Require canonical padding and unused bits.
fn decode_key(encoded: &str, key: &mut List<'_, u8>) -> bool {
    key.data_mut().truncate(0);
    if encoded.len() % 4 != 0 {
        return false;
    }
    let body = encoded.trim_end_matches('=');
    if encoded.len() - body.len() > 2 {
        return false;
    }
    let mut bits = 0_u8;
    let mut carry = 0_u8;
    for byte in body.bytes() {
        let value = match byte {
            b'A'..=b'Z' => byte - b'A',
            b'a'..=b'z' => byte - b'a' + 26,
            b'0'..=b'9' => byte - b'0' + 52,
            b'+' => 62,
            b'/' => 63,
            _ => return false,
        };
        if bits == 0 {
            carry = value << 2;
            bits = 6;
        } else {
            bits -= 2;
            key.push(carry | (value >> bits));
            carry = if bits == 0 { 0 } else { value << (8 - bits) };
        }
    }
    carry == 0
}

fn key_field<'a>(key: &mut &'a [u8]) -> Option<&'a [u8]> {
    let bytes = *key;
    let (&[a, b, c, d], rest) = bytes.split_at_checked(4)? else { return None };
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
