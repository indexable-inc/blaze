//! Borrowed link validation matching `blaze-site/src/href.rs`.

use core::fmt;

/// A local reference or an explicit HTTP(S), mailto or tel link.
/// This checks the site link policy only. HTML output still needs escaping.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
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
            Self::EdgeWhitespace => "link has leading or trailing whitespace",
            Self::Control => "link contains a control character",
            Self::Backslash => "link contains a backslash",
            Self::EncodedControlOrBackslash => "link contains an encoded control or backslash",
            Self::HtmlReference => "link contains an HTML character reference",
            Self::Scheme => "link scheme is unsupported",
            Self::Authority => "web link needs a nonempty authority without whitespace",
        })
    }
}

impl core::error::Error for SafeUrlError {}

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
        if scheme.eq_ignore_ascii_case("http") || scheme.eq_ignore_ascii_case("https") {
            let web = rest.strip_prefix("//").ok_or(SafeUrlError::Authority)?;
            let authority = web.split(['/', '?', '#']).next().ok_or(SafeUrlError::Authority)?;
            if authority.is_empty() || authority.chars().any(char::is_whitespace) {
                return Err(SafeUrlError::Authority);
            }
        } else if !scheme.eq_ignore_ascii_case("mailto") && !scheme.eq_ignore_ascii_case("tel") {
            return Err(SafeUrlError::Scheme);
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
        f.write_str(self.0)
    }
}
