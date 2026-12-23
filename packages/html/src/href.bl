//! One dependency-free policy for HTML, site navigation, generation and WASM search.

/// Accept local references and explicit web, email and phone links. Reject ambiguous
/// whitespace, controls and backslashes before a browser can normalize them.
/// Returns the original reference when accepted, or `#` otherwise.
#[must_use]
pub fn safe_href(href: &str) -> &str {
    if href.starts_with("//") || href.trim() != href
        || href.chars().any(|ch| ch.is_control() || ch == '\\')
    {
        return "#";
    }
    // Only a colon before the first path, query or fragment delimiter denotes a scheme.
    if let Some((scheme, _)) = href.split_once(':') {
        if !scheme.contains(['/', '?', '#'])
            && !["http", "https", "mailto", "tel"].iter().any(|s| scheme.eq_ignore_ascii_case(s))
        {
            return "#";
        }
    }
    href
}

#[cfg(test)]
#[test]
fn link_policy_preserves_local_references_and_explicit_web_links() {
    for url in ["#chapter:2", "?q=file:", "/docs/a:b", "../é", "notes here", "HTTPS://ix.dev",
                "mailto:team@example.org", "tel:+123"] {
        assert_eq!(safe_href(url), url);
    }
    for url in ["//host", "/\\host", "\\\\host", " /path", "a\0b", "JaVaScRiPt:x",
                "java\nscript:x", "\tdata:x", "VbScript:x", "data:x", "FiLe:///a"] {
        assert_eq!(safe_href(url), "#");
    }
}
