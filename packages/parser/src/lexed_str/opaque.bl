//! Raw regex boundaries shared by the token lexer and the outline scanner.

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Error {
    Unterminated,
    TooManyHashes,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Literal {
    pub(crate) len: usize,
    pub(crate) error: Option<Error>,
}

pub(crate) fn scan(bytes: &[u8]) -> Option<Literal> {
    if !bytes.starts_with(b"re") {
        return None;
    }
    let mut quote = 2;
    while bytes.get(quote) == Some(&b'#') {
        quote += 1;
    }
    if bytes.get(quote) != Some(&b'"') {
        return None;
    }
    let hashes = bytes.get(2..quote)?;
    let error = (hashes.len() > 255).then_some(Error::TooManyHashes);
    let mut at = quote + 1;
    // A failed comparison examines only hashes up to the next non-hash,
    // so even a long delimiter with many partial matches costs linear time.
    while let Some(offset) = crate::line_break::find_byte(bytes.get(at..)?, b'"') {
        at += offset + 1;
        if bytes.get(at..)?.starts_with(hashes) {
            return Some(Literal { len: at + hashes.len(), error });
        }
    }
    Some(Literal { len: bytes.len(), error: error.or(Some(Error::Unterminated)) })
}

#[cfg(test)]
mod tests {
    use super::{Error, Literal, scan};

    #[test]
    fn only_regex_prefixes_are_opaque() {
        assert_eq!(scan(br#"f"{x}""#), None);
        assert_eq!(scan(br#"r"{x}""#), None);
        for literal in [r#"re"{x}""#, r###"re##"x"#y"##"###] {
            assert_eq!(
                scan(format!("{literal} tail").as_bytes()),
                Some(Literal { len: literal.len(), error: None }),
            );
        }
    }

    #[test]
    fn missing_or_oversized_delimiters_are_diagnosed() {
        let partial = br##"re#"x""##;
        assert_eq!(
            scan(partial),
            Some(Literal { len: partial.len(), error: Some(Error::Unterminated) }),
        );
        let hashes = "#".repeat(256);
        let long = format!("re{hashes}\"x\"{hashes}");
        assert_eq!(
            scan(long.as_bytes()),
            Some(Literal { len: long.len(), error: Some(Error::TooManyHashes) }),
        );
    }
}
