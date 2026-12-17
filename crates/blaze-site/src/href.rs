//! Dependency-free link policy for site rendering and navigation.

/// Accept local references and explicit web, email and phone links. Reject ambiguous
/// whitespace, controls and backslashes before a browser can normalize them.
pub(crate) fn safe_href(href: &str) -> &str {
    if href.starts_with("//") || href.trim() != href
        || href.chars().any(|ch| ch.is_control() || ch == '\\')
        || href.as_bytes().windows(3).any(|s| matches!(s,
            [b'%', b'0' | b'1', b'0'..=b'9' | b'a'..=b'f' | b'A'..=b'F']
            | [b'%', b'7', b'f' | b'F'] | [b'%', b'5', b'c' | b'C']))
    {
        return "#";
    }
    // Input is a URL, not HTML. Preserve ordinary query separators but refuse
    // numeric references (even without a semicolon) and named entities.
    for tail in href.split('&').skip(1) {
        if tail.starts_with('#')
            || tail.split_once(';').is_some_and(|(name, _)| {
                !name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric())
            })
        {
            return "#";
        }
    }
    // Only a colon before the first path, query or fragment delimiter denotes a scheme.
    if let Some((scheme, rest)) = href.split_once(':') {
        if !scheme.contains(['/', '?', '#']) {
            if scheme.eq_ignore_ascii_case("http") || scheme.eq_ignore_ascii_case("https") {
                let Some(web) = rest.strip_prefix("//") else { return "#" };
                let authority = web.split(['/', '?', '#']).next().unwrap_or("");
                if authority.is_empty() || authority.chars().any(char::is_whitespace) {
                    return "#";
                }
            } else if !scheme.eq_ignore_ascii_case("mailto") && !scheme.eq_ignore_ascii_case("tel") {
                return "#";
            }
        }
    }
    href
}

#[cfg(test)]
#[test]
fn link_policy_preserves_local_references_and_explicit_web_links() {
    for url in ["#chapter:2", "?q=file:", "/docs/a:b", "../é", "notes here", "HTTPS://ix.dev",
                "mailto:team@example.org", "tel:+123", "/?a=1&b=2", "notes%20here"] {
        assert_eq!(safe_href(url), url);
    }
    for url in ["//host", "/\\host", "\\\\host", " /path", "a\0b", "JaVaScRiPt:x",
                "java\nscript:x", "\tdata:x", "VbScript:x", "data:x", "FiLe:///a",
                "a&colon;b", "a&#58b", "%00", "%0d", "%0A", "%5C", "http:///a", "https:a"] {
        assert_eq!(safe_href(url), "#");
    }
}
