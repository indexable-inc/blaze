//! SCRAM-SHA-256 (RFC 5802, RFC 7677), the client's side, with the HMAC-SHA-256 (RFC 2104)
//! and PBKDF2 (RFC 8018) it is made of, over `blaze_sha256`.
//!
//! No channel binding: the GS2 header is `n,,` ("the client does not support it"), which is
//! true here, as this connection has no TLS. The user name in the client-first-message is the
//! one given; Postgres ignores it and takes the startup message's, so the connection sends it
//! empty as libpq does.

#![blaze::sans_io]

use alloc::vec::Vec;
use core::alloc::Allocator;

use blaze_base64::STANDARD;
use blaze_sha256::{Sha256, digest};

use crate::error::AuthError;
use crate::proto::{DECIMAL, INT32_BYTES, STARTUP_MESSAGE_MOST};

/// A cleartext PasswordMessage counts its length and terminating NUL.
pub(crate) const PASSWORD_MOST: usize = STARTUP_MESSAGE_MOST - INT32_BYTES - 1;

// SASLInitialResponse includes the mechanism C-string and a response length.
const FIRST_MOST: usize = STARTUP_MESSAGE_MOST - 2 * INT32_BYTES - b"SCRAM-SHA-256\0".len();
// AuthenticationSASLContinue and AuthenticationSASLFinal include a method code.
const SERVER_MOST: usize = STARTUP_MESSAGE_MOST - 2 * INT32_BYTES;

/// The most PBKDF2 iterations a server may ask for. Postgres asks 4096 by default
/// (`scram_iterations`); each is two SHA-256 compressions, so this bounds the work a server
/// can make the client do before it proves anything.
pub const ITERATIONS_MOST: u32 = 1 << 20;

/// The longest salt read, in bytes. Postgres's are 16.
pub const SALT_MOST: usize = 128;

/// SHA-256's block: HMAC pads its key to one (RFC 2104).
const BLOCK: usize = 64;

/// SHA-256's digest: a MAC, a salted password, a signature.
const DIGEST_BYTES: usize = 32;

/// HMAC's inner pad byte (RFC 2104).
const IPAD: u8 = 0x36;

/// HMAC's outer pad byte (RFC 2104).
const OPAD: u8 = 0x5c;

/// The first printable ASCII byte, the space: a password of printable ASCII is one SASLprep
/// leaves as it is.
const PRINTABLE_FIRST: u8 = 0x20;

/// The last printable ASCII byte, `~`, for the password and the nonce.
const PRINTABLE_LAST: u8 = 0x7e;

/// The first byte a nonce may hold: printable ASCII but the space (RFC 5802's `printable`
/// also leaves out `,`, which ends the attribute before this is checked).
const NONCE_FIRST: u8 = 0x21;

/// The most digits an iteration count is read with: `u32::MAX` has 10, and
/// [`ITERATIONS_MOST`] fewer, so a longer count is refused before it is summed.
const COUNT_DIGITS_MOST: usize = 10;

/// HMAC-SHA-256 with its key's inner and outer pads hashed once, so each MAC is the message's
/// blocks plus two.
#[derive(Clone)]
pub struct Hmac {
    inner: Sha256,
    outer: Sha256,
}

impl Hmac {
    pub fn new(key: &[u8]) -> Hmac {
        let mut block = [0u8; BLOCK];
        let hashed;
        let key = if key.len() > block.len() {
            hashed = digest(key);
            hashed.as_slice()
        } else {
            key
        };
        for (slot, byte) in block.iter_mut().zip(key) {
            *slot = *byte;
        }
        let mut inner_pad = [0u8; BLOCK];
        let mut outer_pad = [0u8; BLOCK];
        for ((byte, inner), outer) in block.iter().zip(&mut inner_pad).zip(&mut outer_pad) {
            *inner = byte ^ IPAD;
            *outer = byte ^ OPAD;
        }
        let mut inner = Sha256::new();
        inner.update(&inner_pad);
        let mut outer = Sha256::new();
        outer.update(&outer_pad);
        Hmac { inner, outer }
    }

    /// The MAC of `parts` joined.
    pub fn mac(&self, parts: &[&[u8]]) -> [u8; 32] {
        let mut inner = self.inner.clone();
        for part in parts {
            inner.update(part);
        }
        let inner = inner.finish();
        let mut outer = self.outer.clone();
        outer.update(&inner);
        outer.finish()
    }
}

/// HMAC-SHA-256 of `data` under `key`.
pub fn hmac(key: &[u8], data: &[u8]) -> [u8; 32] {
    Hmac::new(key).mac(&[data])
}

/// PBKDF2-HMAC-SHA-256's first 32-byte block of `password` and `salt` over `iterations`
/// (at least 1; 0 is taken as 1): SCRAM's `Hi`, the salted password.
pub fn pbkdf2(password: &[u8], salt: &[u8], iterations: u32) -> [u8; 32] {
    let mac = Hmac::new(password);
    let mut u = mac.mac(&[salt, &1u32.to_be_bytes()]);
    let mut out = u;
    for _ in 1..iterations {
        u = mac.mac(&[&u]);
        for (o, b) in out.iter_mut().zip(&u) {
            *o ^= b;
        }
    }
    out
}

/// Whether `password` is printable ASCII, the passwords SASLprep leaves as they are: the byte
/// that is not, if one is not.
#[blaze::pure]
#[blaze::noalloc]
#[blaze::nonblocking]
pub fn unprintable(password: &[u8]) -> Option<usize> {
    password.iter().position(|b| !(PRINTABLE_FIRST..=PRINTABLE_LAST).contains(b))
}

fn check_nonce(nonce: &[u8]) -> Result<(), AuthError> {
    if nonce.is_empty()
        || nonce.len() > FIRST_MOST - b"n,,n=,r=".len()
        || nonce.iter().any(|b| *b == b',' || !(NONCE_FIRST..=PRINTABLE_LAST).contains(b))
    {
        return Err(AuthError::ClientFirst { what: "has an invalid nonce" });
    }
    Ok(())
}

fn check_user(user: &[u8]) -> Result<(), AuthError> {
    if user.contains(&0) || core::str::from_utf8(user).is_err() {
        return Err(AuthError::ClientFirst { what: "requires a NUL-free UTF-8 username" });
    }
    Ok(())
}

/// Writes the client-first-message, `n,,n=<user>,r=<nonce>`, with `=` and `,` in the user
/// escaped (`=3D`, `=2C`). Its bare part (after `n,,`) is what [`client_final`] takes.
#[blaze::pure]
#[blaze::nonblocking]
pub fn client_first<A: Allocator>(
    user: &[u8],
    nonce: &[u8],
    out: &mut Vec<u8, A>,
) -> Result<(), AuthError> {
    let head = b"n,,n=";
    let separator = b",r=";
    check_nonce(nonce)?;
    let too_long = AuthError::ClientFirst { what: "exceeds the startup packet limit" };
    if user.len() > FIRST_MOST {
        return Err(too_long);
    }
    check_user(user)?;
    let escapes = user.iter().filter(|&&b| b == b'=' || b == b',').count();
    let additional = (head.len() + separator.len())
        .saturating_add(user.len())
        .saturating_add(escapes.saturating_mul(2))
        .saturating_add(nonce.len());
    if additional > FIRST_MOST {
        return Err(too_long);
    }
    out.try_reserve(additional).map_err(|_| AuthError::OutputCapacity { additional })?;
    out.extend_from_slice(head);
    for &byte in user {
        match byte {
            b'=' => out.extend_from_slice(b"=3D"),
            b',' => out.extend_from_slice(b"=2C"),
            byte => out.push(byte),
        }
    }
    out.extend_from_slice(separator);
    out.extend_from_slice(nonce);
    Ok(())
}

/// What the server-first-message says.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ServerFirst<'a> {
    /// The whole nonce: the client's, then the server's.
    pub nonce: &'a [u8],
    pub salt: [u8; SALT_MOST],
    pub salt_len: usize,
    pub iterations: u32,
}

/// Reads `r=<nonce>,s=<salt>,i=<iterations>`. A mandatory extension (`m=`) or any attribute
/// after the count is refused: none is spoken here, and none is ignored.
#[blaze::pure]
#[blaze::noalloc]
#[blaze::nonblocking]
pub fn server_first<'a>(
    message: &'a [u8],
    client_nonce: &[u8],
) -> Result<ServerFirst<'a>, AuthError> {
    check_nonce(client_nonce)?;
    if message.len() > SERVER_MOST {
        return Err(AuthError::ServerFirst { what: "exceeds the startup packet limit" });
    }
    let mut attributes = message.split(|&b| b == b',');
    let mut attribute = |name: u8, what: &'static str| -> Result<&'a [u8], AuthError> {
        match attributes.next() {
            Some([got, b'=', value @ ..]) if *got == name => Ok(value),
            Some(_) | None => Err(AuthError::ServerFirst { what }),
        }
    };
    let nonce = attribute(b'r', "does not start with its nonce (r=)")?;
    let salt_b64 = attribute(b's', "has no salt (s=) after its nonce")?;
    let count = attribute(b'i', "has no iteration count (i=) after its salt")?;
    if attributes.next().is_some() {
        return Err(AuthError::ServerFirst { what: "has an attribute after its iteration count" });
    }
    if nonce.len() <= client_nonce.len() || !nonce.starts_with(client_nonce) {
        return Err(AuthError::Nonce);
    }
    if nonce.iter().any(|b| !(NONCE_FIRST..=PRINTABLE_LAST).contains(b)) {
        return Err(AuthError::ServerFirst { what: "has a nonce that is not printable ASCII" });
    }
    let mut salt = [0u8; SALT_MOST];
    let salt_len = match STANDARD.decode_into(salt_b64, &mut salt) {
        Ok(len) if len > 0 => len,
        Ok(_) => return Err(AuthError::ServerFirst { what: "has an empty salt" }),
        Err(_) => {
            return Err(AuthError::ServerFirst {
                what: "has a salt that is not base64 of at most 128 bytes",
            });
        }
    };
    if count.is_empty() || count.len() > COUNT_DIGITS_MOST || !count.iter().all(u8::is_ascii_digit)
    {
        return Err(AuthError::ServerFirst { what: "has an iteration count that is not a number" });
    }
    if count.len() > 1 && count.first() == Some(&b'0') {
        return Err(AuthError::ServerFirst { what: "has an iteration count with a leading zero" });
    }
    let iterations = count.iter().fold(0u64, |n, d| n * DECIMAL + u64::from(d - b'0'));
    if iterations == 0 || iterations > u64::from(ITERATIONS_MOST) {
        return Err(AuthError::Iterations { iterations });
    }
    // At most `ITERATIONS_MOST`, checked above, so this refuses nothing more.
    let Ok(iterations) = u32::try_from(iterations) else {
        return Err(AuthError::Iterations { iterations });
    };
    Ok(ServerFirst { nonce, salt, salt_len, iterations })
}

/// Writes the client-final-message, `c=biws,r=<nonce>,p=<proof>`, for a printable ASCII
/// password, the client-first-message-bare, the server-first-message as it came and
/// our nonce. Returns the server signature the server-final-message must carry.
pub fn client_final<A: Allocator>(
    password: &[u8],
    client_first_bare: &[u8],
    server_first_message: &[u8],
    client_nonce: &[u8],
    out: &mut Vec<u8, A>,
) -> Result<[u8; 32], AuthError> {
    let first = server_first(server_first_message, client_nonce)?;
    if password.len() > PASSWORD_MOST {
        return Err(AuthError::ClientFinal { what: "uses an oversized password" });
    }
    if let Some(at) = unprintable(password) {
        return Err(AuthError::PasswordNotPrintable { at });
    }
    if client_first_bare.len() > FIRST_MOST - b"n,,".len() {
        return Err(AuthError::ClientFirst { what: "exceeds the startup packet limit" });
    }
    let user = client_first_bare
        .strip_prefix(b"n=")
        .and_then(|tail| tail.strip_suffix(client_nonce))
        .and_then(|tail| tail.strip_suffix(b",r="))
        .ok_or(AuthError::ClientFirst { what: "does not match the client nonce" })?;
    check_user(user)?;
    if user.contains(&b',')
        || user.split(|&b| b == b'=').skip(1).any(|part| {
            !part.starts_with(b"2C") && !part.starts_with(b"3D")
        })
    {
        return Err(AuthError::ClientFirst { what: "has an incorrectly escaped username" });
    }
    // Check the reply budget before expensive password derivation.
    let head = b"c=biws,r=";
    let separator = b",p=";
    let mut proof_text = [0u8; 44];
    let additional = head.len() + separator.len() + proof_text.len() + first.nonce.len();
    if additional > STARTUP_MESSAGE_MOST - INT32_BYTES {
        return Err(AuthError::ClientFinal { what: "exceeds the startup packet limit" });
    }
    out.try_reserve(additional).map_err(|_| AuthError::OutputCapacity { additional })?;
    let salt = first.salt.get(..first.salt_len).ok_or(AuthError::ServerFirst {
        what: "has a salt longer than the decoded salt buffer",
    })?;
    let salted = pbkdf2(password, salt, first.iterations);
    let salted_mac = Hmac::new(&salted);
    let client_key = salted_mac.mac(&[b"Client Key"]);
    let stored_key = digest(&client_key);
    let server_key = salted_mac.mac(&[b"Server Key"]);

    // `biws` is base64 of the GS2 header `n,,`.
    let auth_message: [&[u8]; 6] =
        [client_first_bare, b",", server_first_message, b",", head, first.nonce];
    let client_signature = Hmac::new(&stored_key).mac(&auth_message);
    let server_signature = Hmac::new(&server_key).mac(&auth_message);
    let mut proof = client_key;
    for (p, s) in proof.iter_mut().zip(&client_signature) {
        *p ^= s;
    }
    // A padded 32-byte proof occupies exactly 44 base64 symbols.
    if !matches!(STANDARD.encode_into(&proof, &mut proof_text), Ok(44)) {
        return Err(AuthError::ClientFinal { what: "could not encode its proof" });
    }
    out.extend_from_slice(head);
    out.extend_from_slice(first.nonce);
    out.extend_from_slice(separator);
    out.extend_from_slice(&proof_text);
    Ok(server_signature)
}

/// Checks the server-final-message, `v=<signature>`, against the signature [`client_final`]
/// returned.
#[blaze::pure]
#[blaze::noalloc]
#[blaze::nonblocking]
pub fn server_final(message: &[u8], expected: &[u8; 32]) -> Result<(), AuthError> {
    if message.len() > SERVER_MOST {
        return Err(AuthError::ServerFinal { what: "exceeds the startup packet limit" });
    }
    let signature = match message {
        [b'e', b'=', reason @ ..] => {
            if reason.is_empty() || reason.contains(&0) || reason.contains(&b',')
                || core::str::from_utf8(reason).is_err()
            {
                return Err(AuthError::ServerFinal { what: "has an invalid error attribute" });
            }
            return Err(AuthError::ServerRefused);
        }
        [b'v', b'=', signature @ ..] => signature,
        _ => return Err(AuthError::ServerFinal { what: "has no verifier (v=)" }),
    };
    // Extensions after the verifier are refused like the server-first-message's.
    if signature.contains(&b',') {
        return Err(AuthError::ServerFinal { what: "has an attribute after its verifier" });
    }
    let mut got = [0u8; DIGEST_BYTES];
    match STANDARD.decode_into(signature, &mut got) {
        Ok(DIGEST_BYTES) => {}
        Ok(_) | Err(_) => {
            return Err(AuthError::ServerFinal {
                what: "has a verifier that is not base64 of 32 bytes",
            });
        }
    }
    // Compared without an early exit, though the signature is not a secret the client holds.
    let differ = got.iter().zip(expected).fold(0u8, |acc, (a, b)| acc | (a ^ b));
    if differ != 0 {
        return Err(AuthError::Signature);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn first_rejects_bad_names_nonces_and_escape_expansion_before_writing() {
        let mut out = b"prefix".to_vec();
        for user in [b"a\0b".as_slice(), b"\xff", &[b','; FIRST_MOST / 2]] {
            assert!(matches!(client_first(user, b"n", &mut out), Err(AuthError::ClientFirst { .. })));
        }
        for nonce in [b"".as_slice(), b"a,b", b" ", b"\0", b"\xff"] {
            assert!(matches!(client_first(b"", nonce, &mut out), Err(AuthError::ClientFirst { .. })));
        }
        assert_eq!(out, b"prefix");
        let nonce = [b'a'; FIRST_MOST - b"n,,n=,r=".len()];
        assert_eq!(client_first(b"", &nonce, &mut out), Ok(()));
        assert_eq!(out.len(), b"prefix".len() + FIRST_MOST);
    }

    #[test]
    fn final_checks_the_transcript_and_reply_budget_before_derivation() {
        let mut out = Vec::new();
        let server = b"r=ab,s=YQ==,i=1";
        for bare in [b"n=,r=x".as_slice(), b"n=un,escaped,r=a", b"n==,r=a", b"n=\0,r=a"] {
            assert!(matches!(
                client_final(b"p", bare, server, b"a", &mut out),
                Err(AuthError::ClientFirst { .. })
            ));
        }
        assert_eq!(
            client_final(b"p\0", b"n=,r=a", server, b"a", &mut out),
            Err(AuthError::PasswordNotPrintable { at: 1 })
        );
        let mut large = b"r=".to_vec();
        large.resize(SERVER_MOST - 20, b'a');
        large.extend_from_slice(b",s=YQ==,i=1");
        assert!(matches!(
            client_final(b"p", b"n=,r=a", &large, b"a", &mut out),
            Err(AuthError::ClientFinal { .. })
        ));
        assert!(out.is_empty());
    }

    #[test]
    fn malformed_server_errors_are_distinct_from_proof_refusal() {
        for message in [b"e=".as_slice(), b"e=bad\0", b"e=\xff", b"e=bad,v=extra"] {
            assert!(matches!(server_final(message, &[0; 32]), Err(AuthError::ServerFinal { .. })));
        }
    }
}
