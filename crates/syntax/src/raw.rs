//! Assemble UTF-8 in a preallocated string, then copy it into shared text.

use syntax_tree::{Text, TextRange, TextSize};

/// Why a direct edit cannot produce a new source file.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EditError {
    /// The deleted range lies outside the file or cuts a UTF-8 character.
    InvalidRange(TextRange),
    /// This edit starts before the previous edit ends.
    OutOfOrder(TextRange),
    /// The result exceeds the source offset or address space limit.
    TooLong,
}

/// Check the whole edit list before allocating or splicing any bytes.
pub(crate) fn spliced(source: &str, edits: &[(TextRange, &str)]) -> Result<Text, EditError> {
    let mut end = 0;
    let mut len = 0usize;
    for &(range, insert) in edits {
        let start = usize::from(range.start());
        if start < end {
            return Err(EditError::OutOfOrder(range));
        }
        if range.checked_slice(source).is_none() {
            return Err(EditError::InvalidRange(range));
        }
        len = len.checked_add(start - end).and_then(|n| n.checked_add(insert.len()))
            .ok_or(EditError::TooLong)?;
        end = usize::from(range.end());
    }
    let len = len.checked_add(source.len() - end).ok_or(EditError::TooLong)?;
    if TextSize::try_from(len).is_err() || isize::try_from(len).is_err() {
        return Err(EditError::TooLong);
    }
    let mut text = String::with_capacity(len);
    let mut rest = source;
    end = 0;
    for &(range, insert) in edits {
        let prefix = usize::from(range.start()) - end;
        text.push_str(rest.get(..prefix).ok_or(EditError::InvalidRange(range))?);
        text.push_str(insert);
        end = usize::from(range.end());
        rest = source.get(end..).ok_or(EditError::InvalidRange(range))?;
    }
    text.push_str(rest);
    Ok(Text::from(text))
}

#[cfg(test)]
mod tests {
    #[test]
    fn direct_edits_report_invalid_boundaries_and_order() {
        use crate::{EditError, Edition, SourceFile, TextRange, TextSize};
        let file = SourceFile::parse("é;", Edition::CURRENT);
        let split = TextRange::empty(TextSize::new(1));
        let edition = Edition::CURRENT;
        assert_eq!(file.reparse(split, "", edition).err(), Some(EditError::InvalidRange(split)));
        assert_eq!(file.reparse(split, "x", edition).err(), Some(EditError::InvalidRange(split)));
        let first = TextRange::up_to(TextSize::new(2));
        let edits = [(first, "x"), (first, "y")];
        assert_eq!(file.reparse_all(&edits, edition).err(), Some(EditError::OutOfOrder(first)));
    }

    /// The safe reference version (a `String` the edits are made in from the last) gives the
    /// same text.
    #[test]
    fn spliced_is_the_text_with_the_edits_made() {
        use syntax_tree::{TextRange, TextSize};
        let range = |from: u32, to: u32| TextRange::new(TextSize::new(from), TextSize::new(to));
        let source = "fn f() { let x = 1; }";
        let cases: [&[(TextRange, &str)]; 5] = [
            &[],
            &[(range(0, 0), "pub ")],
            &[(range(3, 4), "g"), (range(13, 14), "名"), (range(21, 21), "\n")],
            &[(range(0, 21), "")],
            &[(range(9, 9), "a"), (range(9, 12), "b"), (range(12, 12), "c")],
        ];
        for edits in cases {
            let mut expected = source.to_owned();
            for &(range, text) in edits.iter().rev() {
                expected.replace_range(usize::from(range.start())..usize::from(range.end()), text);
            }
            assert_eq!(super::spliced(source, edits).as_deref(), Ok(expected.as_str()));
        }
    }
}
