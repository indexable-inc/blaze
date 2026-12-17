//! Borrowed link validation for site links and HTTP remotes.

use core::fmt;

/// A local reference or an explicit HTTP(S), mailto or tel link.
/// This checks the site link policy only. HTML output still needs escaping.
/// Formatting omits web credentials, queries and fragments. Use `as_str` for transport.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct SafeUrl<'a>(&'a str);

/// Why a link was rejected before browser normalization.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SafeUrlError {
    NetworkPath,
    EdgeWhitespace,
    Control,
    Backslash,
    EncodedControlOrBackslash,
    HtmlReference,
    Scheme,
    Authority,
}

impl fmt::Display for SafeUrlError {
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

impl core::error::Error for SafeUrlError {}

/// A web authority ends at the first path, query or fragment delimiter.
#[blaze::pure]
fn authority(web: &str) -> &str {
    web.split_once(['/', '?', '#']).map_or(web, |(head, _)| head)
}

#[blaze::pure]
fn validate_authority(raw: &str) -> Result<(), SafeUrlError> {
    use SafeUrlError::Authority;

    // bgit consumes the original userinfo. Reject ambiguous separators instead
    // of letting different parsers pick different hosts.
    let address = match raw.split_once('@') {
        Some((user, _)) if user.is_empty() || user == ":" || user.contains(['[', ']']) => return Err(Authority),
        Some((_, address)) => address,
        None => raw,
    };
    let port = if let Some(literal) = address.strip_prefix('[') {
        let (ip, suffix) = literal.split_once(']').ok_or(Authority)?;
        if ip.parse::<core::net::Ipv6Addr>().is_err() {
            return Err(Authority);
        }
        if suffix.is_empty() {
            None
        } else {
            Some(suffix.strip_prefix(':').ok_or(Authority)?)
        }
    } else {
        let (host, port) = address.split_once(':').map_or((address, None), |(h, p)| (h, Some(p)));
        let name = host.strip_suffix('.').unwrap_or(host);
        if name.contains('.') && name.bytes().all(|b| b.is_ascii_digit() || b == b'.') {
            if name.parse::<core::net::Ipv4Addr>().is_err() {
                return Err(Authority);
            }
        } else if name.len() > 253
            || name.split('.').any(|label| {
                label.is_empty() || label.len() > 63 || label.starts_with('-') || label.ends_with('-')
                    || !label.chars().all(|c| c.is_alphanumeric() || matches!(c, '-' | '_'))
            })
        {
            return Err(Authority);
        }
        port
    };
    if let Some(port) = port {
        if !port.bytes().all(|b| b.is_ascii_digit()) || !matches!(port.parse::<u16>(), Ok(1..=u16::MAX)) {
            return Err(Authority);
        }
    }
    Ok(())
}

impl<'a> SafeUrl<'a> {
    /// Apply the full blaze-site href policy, preserving the original spelling.
    /// A colon after a slash, query marker or fragment marker is ordinary data.
    #[blaze::pure]
    pub fn parse(input: &'a str) -> Result<Self, SafeUrlError> {
        if input.starts_with("//") {
            return Err(SafeUrlError::NetworkPath);
        }
        if input.trim() != input {
            return Err(SafeUrlError::EdgeWhitespace);
        }
        if input.chars().any(char::is_control) {
            return Err(SafeUrlError::Control);
        }
        if input.contains('\\') {
            return Err(SafeUrlError::Backslash);
        }
        if input.as_bytes().windows(3).any(|bytes| {
            matches!(
                bytes,
                [b'%', b'0' | b'1', b'0'..=b'9' | b'a'..=b'f' | b'A'..=b'F']
                    | [b'%', b'7', b'f' | b'F']
                    | [b'%', b'5', b'c' | b'C']
            )
        }) {
            return Err(SafeUrlError::EncodedControlOrBackslash);
        }
        for tail in input.split('&').skip(1) {
            if tail.starts_with('#')
                || tail.split_once(';').is_some_and(|(name, _)| {
                    !name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric())
                })
            {
                return Err(SafeUrlError::HtmlReference);
            }
        }
        let Some((scheme, rest)) = input.split_once(':') else {
            return Ok(Self(input));
        };
        if scheme.contains(['/', '?', '#']) {
            return Ok(Self(input));
        }
        // Local site references historically permit spaces ("notes here").
        if rest.chars().any(char::is_whitespace) {
            return Err(SafeUrlError::EdgeWhitespace);
        }
        if scheme.eq_ignore_ascii_case("http") || scheme.eq_ignore_ascii_case("https") {
            let web = rest.strip_prefix("//").ok_or(SafeUrlError::Authority)?;
            validate_authority(authority(web))?;
        } else if !scheme.eq_ignore_ascii_case("mailto") && !scheme.eq_ignore_ascii_case("tel") {
            return Err(SafeUrlError::Scheme);
        } else if rest.starts_with("//") {
            return Err(SafeUrlError::NetworkPath);
        } else if let Some((user, _)) = authority(rest).split_once('@') {
            // An opaque mail address or telephone number has no password field.
            if user.contains(':') {
                return Err(SafeUrlError::Authority);
            }
        }
        Ok(Self(input))
    }

    #[blaze::pure]
    pub const fn as_str(&self) -> &'a str {
        self.0
    }
}

impl fmt::Display for SafeUrl<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let public = self.0.split_once(['?', '#']).map_or(self.0, |(head, _)| head);
        if let Some((scheme, web)) = public.split_once("://") {
            let http = scheme.eq_ignore_ascii_case("http") || scheme.eq_ignore_ascii_case("https");
            if http && authority(web).contains('@') {
                if let Some((_, tail)) = web.split_once('@') {
                    return write!(f, "{scheme}://{tail}");
                }
            }
        }
        f.write_str(public)
    }
}

impl fmt::Debug for SafeUrl<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

#[cfg(test)]
mod tests {
    use super::SafeUrl;

    #[test]
    fn web_credentials_are_transport_only() {
        for userinfo in ["user:secret", ":secret", "user:", "token", "u%40x:p%40ss"] {
            let raw = format!("HTTPS://{userinfo}@[::1]:443/a@b?token=secret#private");
            let url = SafeUrl::parse(&raw).expect("valid HTTP credentials");
            assert_eq!(url.as_str(), raw.as_str());
            assert_eq!(format!("{url}"), "HTTPS://[::1]:443/a@b");
            assert_eq!(format!("{url:#?}"), "HTTPS://[::1]:443/a@b");
        }
        for suffix in ["?q=@evil", "#@evil", "?a=1#@evil"] {
            let raw = format!("https://host{suffix}");
            assert_eq!(format!("{}", SafeUrl::parse(&raw).expect("query or fragment")), "https://host");
        }
    }

    #[test]
    fn opaque_and_local_diagnostics_omit_sensitive_suffixes() {
        for (raw, shown) in [
            ("mailto:a@b?body=secret", "mailto:a@b"),
            ("/path@host?key=secret", "/path@host"),
            ("#secret", ""),
            ("http://host/path@name#secret", "http://host/path@name"),
        ] {
            let url = SafeUrl::parse(raw).expect("valid link");
            assert_eq!(format!("{url}"), shown);
            assert_eq!(format!("{url:?}"), shown);
        }
        assert!(SafeUrl::parse("mailto:user:secret@host").is_err());
    }

    #[test]
    fn web_authority_requires_one_host_and_a_valid_optional_port() {
        for authority in [
            "host:1", "host:65535", "127.0.0.1", "[::1]", "[2001:db8::1]:80",
            "[::ffff:192.0.2.1]:443", "example.org.",
        ] {
            assert!(SafeUrl::parse(&format!("http://{authority}/path")).is_ok(), "{authority}");
        }
        for authority in [
            "@host", ":@host", "user@", "a@b@c", "a@@host", "[::1]@host", ":80", ".", ".host", "a..b",
            "-host", "host-", "host%2fother", "host%40other", "999.0.0.1",
            "[]", "[::1", "::1]", "::1", "[gg::1]", "[::1]]", "[::1]x", "[::1]:", "[::1]:0",
            "[::1]:65536", "host:", "host:0", "host:+1", "host:-1", "host:1:2", "host:12a",
            "host:65536", "host:18446744073709551616",
        ] {
            assert!(SafeUrl::parse(&format!("https://{authority}?q=@host")).is_err(), "{authority}");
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
                assert!(SafeUrl::parse(&raw).is_err(), "{raw:?}");
            }
        }
        for raw in ["1http://host", "h_ttp://host", ":x", "mailto://user:secret@host", "tel://host"] {
            assert!(SafeUrl::parse(raw).is_err(), "{raw:?}");
        }
    }
}
