//! Shared by the site, static generator and WASM search renderer.

/// Check the scheme as parsed by browsers, retaining the original spelling for safe links.
pub(crate) fn safe_href(href: &str) -> &str {
    let trimmed = href.trim_start_matches(|ch: char| ch.is_ascii_control() || ch == ' ');
    for scheme in ["javascript:", "vbscript:", "data:"] {
        let mut bytes = trimmed.bytes().filter(|&b| !matches!(b, b'\t' | b'\n' | b'\r'));
        if scheme.bytes().all(|b| bytes.next().map(|c| c.to_ascii_lowercase()) == Some(b)) {
            return "#";
        }
    }
    href
}
