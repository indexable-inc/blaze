//! Borrowed link validation for site links and HTTP remotes.

use core::fmt;

/// A local reference or an explicit HTTP(S), mailto or tel link.
/// This checks the site link policy only. HTML output still needs escaping.
/// Formatting omits web credentials, queries and fragments. Use `as_str` for transport.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Url<'a>(&'a str);

/// Why a link was rejected before browser normalization.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UrlError {
    NetworkPath,
    EdgeWhitespace,
    Control,
    Backslash,
    EncodedControlOrBackslash,
    HtmlReference,
    Scheme,
    Authority,
}

impl fmt::Display for UrlError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::NetworkPath => "link starts with two slashes",
            Self::EdgeWhitespace => "link contains disallowed whitespace",
            Self::Control => "link contains a control character",
            Self::Backslash => "link contains a backslash",
            Self::EncodedControlOrBackslash => "link contains an encoded control or backslash",
            Self::HtmlReference => "link contains an HTML character reference",
            Self::Scheme => "link scheme is unsupported",
            Self::Authority => "invalid link authority",
        })
    }
}

impl core::error::Error for UrlError {}

// All delimiters are ASCII, so each cut is also a UTF-8 boundary.
#[blaze::pure]
fn split_byte(text: &str, delimiter: u8) -> Option<(&str, &str)> {
    let mut bytes = text.as_bytes();
    while let [byte, tail @ ..] = bytes {
        if *byte == delimiter {
            let offset = text.len() - bytes.len();
            return Some((text.get(..offset)?, text.get(offset + 1..)?));
        }
        bytes = tail;
    }
    None
}

/// Keep the distinction between an absent separator and an empty final field.
#[blaze::pure]
fn field(text: &str, delimiter: u8) -> (&str, Option<&str>) {
    match split_byte(text, delimiter) {
        Some((head, tail)) => (head, Some(tail)),
        None => (text, None),
    }
}

/// A web authority ends at the first path, query or fragment delimiter.
#[blaze::pure]
fn authority(web: &str) -> Option<&str> {
    let mut bytes = web.as_bytes();
    while let [byte, tail @ ..] = bytes {
        if matches!(*byte, b'/' | b'?' | b'#') {
            return web.get(..web.len() - bytes.len());
        }
        bytes = tail;
    }
    Some(web)
}

// Decode one scalar from a valid str without going through the generic
// Iterator::next bound in core's UTF-8 decoder.
#[blaze::pure]
fn first_scalar(text: &str) -> Option<(char, &str)> {
    let [lead, bytes @ ..] = text.as_bytes() else { return None };
    let mut tail = bytes;
    let width = lead.leading_ones();
    if width == 0 {
        return Some((char::from(*lead), text.get(1..)?));
    }
    let mut value = u32::from(*lead & (0x7f >> width));
    let mut remaining = width - 1;
    while remaining != 0 {
        let [byte, rest @ ..] = tail else { return None };
        value = (value << 6) | u32::from(*byte & 0x3f);
        remaining -= 1;
        tail = rest;
    }
    Some((char::from_u32(value)?, text.get(text.len() - tail.len()..)?))
}

#[blaze::pure]
fn decimal(text: &str) -> Option<u16> {
    let mut bytes = text.as_bytes();
    if bytes.is_empty() {
        return None;
    }
    let mut value = 0u16;
    while let [digit, rest @ ..] = bytes {
        if !digit.is_ascii_digit() {
            return None;
        }
        value = value.checked_mul(10)?.checked_add(u16::from(*digit - b'0'))?;
        bytes = rest;
    }
    Some(value)
}

#[blaze::pure]
fn valid_ipv4(mut address: &str) -> bool {
    let mut octets = 0;
    loop {
        let (part, next) = field(address, b'.');
        if matches!(part.as_bytes(), [b'0', _, ..]) || !matches!(decimal(part), Some(0..=255)) {
            return false;
        }
        octets += 1;
        let Some(tail) = next else { return octets == 4 };
        if octets == 4 {
            return false;
        }
        address = tail;
    }
}

#[blaze::pure]
fn valid_ipv6(mut address: &str) -> bool {
    // A single :: must replace at least one group. A trailing IPv4 uses two.
    let mut compressed = matches!(address.as_bytes(), [b':', b':', ..]);
    if compressed {
        let Some(rest) = address.get(2..) else { return false };
        address = rest;
    }
    let mut groups = 0;
    while !address.is_empty() {
        let (part, next) = field(address, b':');
        if next.is_none() && split_byte(part, b'.').is_some() {
            if !valid_ipv4(part) {
                return false;
            }
            groups += 2;
            break;
        }
        if part.is_empty() || part.len() > 4 || groups == 8 {
            return false;
        }
        let mut digits = part.as_bytes();
        while let [digit, rest @ ..] = digits {
            if !digit.is_ascii_hexdigit() {
                return false;
            }
            digits = rest;
        }
        groups += 1;
        let Some(tail) = next else { break };
        if matches!(tail.as_bytes(), [b':', ..]) {
            if compressed {
                return false;
            }
            compressed = true;
            let Some(rest) = tail.get(1..) else { return false };
            address = rest;
        } else if tail.is_empty() {
            return false;
        } else {
            address = tail;
        }
    }
    if compressed { groups < 8 } else { groups == 8 }
}

#[blaze::pure]
fn valid_host(host: &str) -> bool {
    let name = if matches!(host.as_bytes(), [.., b'.']) {
        let Some(name) = host.get(..host.len() - 1) else { return false };
        name
    } else {
        host
    };
    if name.is_empty() || name.len() > 253 {
        return false;
    }
    let mut rest = name;
    let mut numeric = true;
    let mut dotted = false;
    let mut label_len = 0;
    let mut hyphen = false;
    while !rest.is_empty() {
        let Some((ch, tail)) = first_scalar(rest) else { return false };
        if ch == '.' {
            if label_len == 0 || hyphen {
                return false;
            }
            dotted = true;
            label_len = 0;
        } else {
            hyphen = ch == '-';
            if (hyphen && label_len == 0) || !(hyphen || ch == '_' || ch.is_alphanumeric()) {
                return false;
            }
            numeric &= ch.is_ascii_digit();
            label_len += ch.len_utf8();
            if label_len > 63 {
                return false;
            }
        }
        rest = tail;
    }
    !hyphen && label_len != 0 && (!numeric || !dotted || valid_ipv4(name))
}

#[blaze::pure]
fn validate_authority(raw: &str) -> Result<(), UrlError> {
    use UrlError::Authority;

    // bgit consumes the original userinfo. Reject ambiguous separators instead
    // of letting different parsers pick different hosts.
    let address = match split_byte(raw, b'@') {
        Some((user, address)) => {
            if user.is_empty() || matches!(user.as_bytes(), [b':'])
                || split_byte(user, b'[').is_some() || split_byte(user, b']').is_some()
            {
                return Err(Authority);
            }
            address
        }
        None => raw,
    };
    let port = if matches!(address.as_bytes(), [b'[', ..]) {
        let (ip, suffix) = split_byte(address.get(1..).ok_or(Authority)?, b']').ok_or(Authority)?;
        if !valid_ipv6(ip) {
            return Err(Authority);
        }
        match suffix.as_bytes() {
            [] => None,
            [b':', ..] => Some(suffix.get(1..).ok_or(Authority)?),
            [_, ..] => return Err(Authority),
        }
    } else {
        let (host, port) = field(address, b':');
        if !valid_host(host) {
            return Err(Authority);
        }
        port
    };
    if let Some(port) = port {
        if !matches!(decimal(port), Some(1..=u16::MAX)) {
            return Err(Authority);
        }
    }
    Ok(())
}

#[blaze::pure]
fn html_reference(mut tail: &[u8]) -> bool {
    if matches!(tail, [b'#', ..]) {
        return true;
    }
    let mut named = false;
    while let [byte, rest @ ..] = tail {
        if !byte.is_ascii_alphanumeric() {
            return named && *byte == b';';
        }
        named = true;
        tail = rest;
    }
    false
}

#[blaze::pure]
fn scheme_is(scheme: &str, mut lowercase: &[u8]) -> bool {
    let mut bytes = scheme.as_bytes();
    while let ([a, rest @ ..], [b, tail @ ..]) = (bytes, lowercase) {
        if a.to_ascii_lowercase() != *b {
            return false;
        }
        bytes = rest;
        lowercase = tail;
    }
    bytes.is_empty() && lowercase.is_empty()
}

impl<'a> Url<'a> {
    /// Apply the full blaze-site href policy, preserving the original spelling.
    /// A colon after a slash, query marker or fragment marker is ordinary data.
    #[blaze::pure]
    pub fn parse(input: &'a str) -> Result<Self, UrlError> {
        if matches!(input.as_bytes(), [b'/', b'/', ..]) {
            return Err(UrlError::NetworkPath);
        }
        // Preserve diagnostic priority even when several violations occur.
        let mut rest = input;
        let mut control = false;
        let mut backslash = false;
        let mut encoded = false;
        let mut reference = false;
        let mut after_colon = false;
        let mut component_space = false;
        while !rest.is_empty() {
            let (ch, tail) = first_scalar(rest).ok_or(UrlError::Control)?;
            if ch.is_whitespace() {
                if rest.len() == input.len() || tail.is_empty() {
                    return Err(UrlError::EdgeWhitespace);
                }
                component_space |= after_colon;
            }
            after_colon |= ch == ':';
            control |= ch.is_control();
            backslash |= ch == '\\';
            if ch == '%' {
                encoded |= matches!(
                    tail.as_bytes(),
                    [b'0' | b'1', b'0'..=b'9' | b'a'..=b'f' | b'A'..=b'F', ..]
                        | [b'7', b'f' | b'F', ..]
                        | [b'5', b'c' | b'C', ..]
                );
            }
            if ch == '&' && html_reference(tail.as_bytes()) {
                reference = true;
            }
            rest = tail;
        }
        if control {
            return Err(UrlError::Control);
        }
        if backslash {
            return Err(UrlError::Backslash);
        }
        if encoded {
            return Err(UrlError::EncodedControlOrBackslash);
        }
        if reference {
            return Err(UrlError::HtmlReference);
        }
        let Some((scheme, rest)) = split_byte(input, b':') else {
            return Ok(Self(input));
        };
        if authority(scheme).ok_or(UrlError::Scheme)?.len() != scheme.len() {
            return Ok(Self(input));
        }
        // Local site references historically permit spaces ("notes here").
        if component_space {
            return Err(UrlError::EdgeWhitespace);
        }
        let network = matches!(rest.as_bytes(), [b'/', b'/', ..]);
        if scheme_is(scheme, b"http") || scheme_is(scheme, b"https") {
            if !network {
                return Err(UrlError::Authority);
            }
            let web = rest.get(2..).ok_or(UrlError::Authority)?;
            validate_authority(authority(web).ok_or(UrlError::Authority)?)?;
        } else if !scheme_is(scheme, b"mailto") && !scheme_is(scheme, b"tel") {
            return Err(UrlError::Scheme);
        } else if network {
            return Err(UrlError::NetworkPath);
        } else if let Some((user, _)) = split_byte(authority(rest).ok_or(UrlError::Authority)?, b'@') {
            // An opaque mail address or telephone number has no password field.
            if split_byte(user, b':').is_some() {
                return Err(UrlError::Authority);
            }
        }
        Ok(Self(input))
    }

    #[blaze::pure]
    pub const fn as_str(&self) -> &'a str {
        self.0
    }
}

impl AsRef<str> for Url<'_> {
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl<'a> TryFrom<&'a str> for Url<'a> {
    type Error = UrlError;

    #[blaze::pure]
    fn try_from(input: &'a str) -> Result<Self, Self::Error> {
        Self::parse(input)
    }
}

impl fmt::Display for Url<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let public = self.0.split_once(['?', '#']).map_or(self.0, |(head, _)| head);
        if let Some((scheme, web)) = public.split_once("://") {
            let http = scheme.eq_ignore_ascii_case("http") || scheme.eq_ignore_ascii_case("https");
            if http && split_byte(authority(web).ok_or(fmt::Error)?, b'@').is_some() {
                if let Some((_, tail)) = web.split_once('@') {
                    return write!(f, "{scheme}://{tail}");
                }
            }
        }
        f.write_str(public)
    }
}

impl fmt::Debug for Url<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

#[cfg(test)]
mod tests {
    use super::{Url, UrlError};

    #[test]
    fn try_from_validates_and_as_ref_preserves_the_full_link() -> Result<(), UrlError> {
        let raw = "https://host/path?q=1#section";
        let url = Url::try_from(raw)?;
        assert_eq!(url.as_ref(), raw);
        assert_eq!(Url::try_from("//host"), Err(UrlError::NetworkPath));
        Ok(())
    }

    #[test]
    fn numeric_authorities_distinguish_ports_octets_and_groups() {
        for host in [
            "127.0.0.1.:00001", "[::]", "[1:2:3:4:5:6:7::]", "[1:2:3:4:5:6:7:8]",
            "[1:2:3:4:5:6:192.0.2.1]", "[::192.0.2.1]:00065535",
        ] {
            assert!(Url::parse(&format!("https://{host}")).is_ok(), "{host}");
        }
        for host in [
            "01.2.3.4", "1.2.3", "1.2.3.4.5", "[:::]", "[1::2::3]", "[1:2:3:4:5:6:7]",
            "[1:2:3:4:5:6:7:8::]", "[1:2:3:4:5:6::192.0.2.1]", "[::192.00.2.1]",
            "[192.0.2.1::]", "[::00000]", "[::1:]",
        ] {
            assert_eq!(Url::parse(&format!("https://{host}")), Err(UrlError::Authority), "{host}");
        }
    }

    #[test]
    fn unicode_and_error_precedence() {
        for raw in ["https://é.例.𐐀/", "notes\u{2003}here", "a/b:c d", "a&b=1;c"] {
            assert_eq!(Url::parse(raw), Ok(Url(raw)));
        }
        for (raw, error) in [
            ("//host ", UrlError::NetworkPath),
            ("\0a\u{2003}", UrlError::EdgeWhitespace),
            ("a\\\u{85}b", UrlError::Control),
            ("a%5c\\b", UrlError::Backslash),
            ("&amp;%7f", UrlError::EncodedControlOrBackslash),
            ("a&&colon;b", UrlError::HtmlReference),
            ("mailto:x\u{a0}y", UrlError::EdgeWhitespace),
            ("http://a.💡", UrlError::Authority),
        ] {
            assert_eq!(Url::parse(raw), Err(error), "{raw:?}");
        }
    }

    #[test]
    fn web_credentials_are_transport_only() -> Result<(), UrlError> {
        for userinfo in ["user:secret", ":secret", "user:", "token", "u%40x:p%40ss"] {
            let raw = format!("HTTPS://{userinfo}@[::1]:443/a@b?token=secret#private");
            let url = Url::parse(&raw)?;
            assert_eq!(url.as_str(), raw.as_str());
            assert_eq!(format!("{url}"), "HTTPS://[::1]:443/a@b");
            assert_eq!(format!("{url:#?}"), "HTTPS://[::1]:443/a@b");
        }
        for suffix in ["?q=@evil", "#@evil", "?a=1#@evil"] {
            let raw = format!("https://host{suffix}");
            assert_eq!(format!("{}", Url::parse(&raw)?), "https://host");
        }
        Ok(())
    }

    #[test]
    fn opaque_and_local_diagnostics_omit_sensitive_suffixes() -> Result<(), UrlError> {
        for (raw, shown) in [
            ("mailto:a@b?body=secret", "mailto:a@b"),
            ("/path@host?key=secret", "/path@host"),
            ("#secret", ""),
            ("http://host/path@name#secret", "http://host/path@name"),
        ] {
            let url = Url::parse(raw)?;
            assert_eq!(format!("{url}"), shown);
            assert_eq!(format!("{url:?}"), shown);
        }
        assert!(Url::parse("mailto:user:secret@host").is_err());
        Ok(())
    }

    #[test]
    fn web_authority_requires_one_host_and_a_valid_optional_port() {
        for authority in [
            "host:1", "host:65535", "127.0.0.1", "[::1]", "[2001:db8::1]:80",
            "[::ffff:192.0.2.1]:443", "example.org.",
        ] {
            assert!(Url::parse(&format!("http://{authority}/path")).is_ok(), "{authority}");
        }
        for authority in [
            "@host", ":@host", "user@", "a@b@c", "a@@host", "[::1]@host", ":80", ".", ".host", "a..b",
            "-host", "host-", "host%2fother", "host%40other", "999.0.0.1",
            "[]", "[::1", "::1]", "::1", "[gg::1]", "[::1]]", "[::1]x", "[::1]:", "[::1]:0",
            "[::1]:65536", "host:", "host:0", "host:+1", "host:-1", "host:1:2", "host:12a",
            "host:65536", "host:18446744073709551616",
        ] {
            assert!(Url::parse(&format!("https://{authority}?q=@host")).is_err(), "{authority}");
        }
    }

    #[test]
    fn explicit_links_reject_component_injection() {
        for bad in [" ", "\r", "\n", "\t", "\0", "%0D", "%0a", "%00", "\\"] {
            for raw in [
                format!("ht{bad}tp://host"), format!("http://u{bad}ser@host"),
                format!("http://ho{bad}st"), format!("http://host/a{bad}b"),
                format!("http://host?q=a{bad}b"), format!("http://host#a{bad}b"),
            ] {
                assert!(Url::parse(&raw).is_err(), "{raw:?}");
            }
        }
        for raw in ["1http://host", "h_ttp://host", ":x", "mailto://user:secret@host", "tel://host"] {
            assert!(Url::parse(raw).is_err(), "{raw:?}");
        }
    }
}
