//! Site rendering substitutes a local fragment for rejected links.

#![expect(blaze::std_use, reason = "SafeUrl is a pure validator from Blaze's std::safety")]

use std::safety::SafeUrl;

pub(crate) fn safe_href(href: &str) -> &str {
    match SafeUrl::parse(href) {
        Ok(link) => link.as_str(),
        Err(_) => "#",
    }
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
