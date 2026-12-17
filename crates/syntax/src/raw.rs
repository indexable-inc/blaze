//! A text built straight into
//! its shared allocation. The safe way, a `String` and then `Arc::<str>::from`, copies the
//! whole file twice per edit and allocates twice; this copies it once.

use std::sync::Arc;

use syntax_tree::{Text, TextRange};

/// `parts` one after the other, written once into the shared text's allocation.
pub(crate) fn joined(parts: &[&str]) -> Text {
    joined_from(parts.iter().copied())
}

/// `source` with each of `edits` made, written once into the shared text's allocation: each
/// range of `source` replaced by its text. They are in order and none overlaps another.
pub(crate) fn spliced(source: &str, edits: &[(TextRange, &str)]) -> Text {
    let mut end = 0;
    for &(range, _) in edits {
        let (from, to) = (usize::from(range.start()), usize::from(range.end()));
        assert!(
            end <= from && to <= source.len(),
            "the edit of {range:?} is before the one ending at {end}, or past the text's {} bytes",
            source.len(),
        );
        end = to;
    }
    let ends = core::iter::once(0).chain(edits.iter().map(|(range, _)| usize::from(range.end())));
    let parts = ends.zip(edits.iter().map(Some).chain([None])).flat_map(|(from, edit)| {
        let to = edit.map_or(source.len(), |(range, _)| usize::from(range.start()));
        [&source[from..to], edit.map_or("", |&(_, text)| text)]
    });
    joined_from(parts)
}

/// [`joined`] of `parts`, which are walked twice: for the length, then to copy.
fn joined_from<'a>(parts: impl Iterator<Item = &'a str> + Clone) -> Text {
    // clone: an iterator of borrowed parts, walked once for the length
    let len = parts
        .clone()
        .try_fold(0usize, |len, part| len.checked_add(part.len()))
        .expect("joined text length exceeds usize");
    let mut bytes = Arc::<[u8]>::new_uninit_slice(len);
    let mut rest = Arc::get_mut(&mut bytes).expect("a new Arc has no other owner");
    for part in parts {
        let (out, tail) = rest.split_at_mut(part.len());
        out.write_copy_of_slice(part.as_bytes());
        rest = tail;
    }
    assert!(rest.is_empty(), "every byte of the text is written");
    // SAFETY: each split removes exactly the prefix written. Even a divergent
    // iterator clone cannot leave a gap. On unwind we drop only MaybeUninit bytes.
    let bytes = unsafe { bytes.assume_init() };
    // SAFETY: whole strings concatenate to UTF-8. The wide cast preserves provenance
    // and byte length, str and [u8] have identical size and alignment, and from_raw
    // reclaims the one strong count transferred by into_raw exactly once.
    let text: Arc<str> = unsafe { Arc::from_raw(Arc::into_raw(bytes) as *const str) };
    Text::from(text)
}

#[cfg(test)]
mod tests {
    /// The safe reference version (`concat`) gives the same text.
    #[test]
    fn joined_is_the_concatenation() {
        let long = "x".repeat(100_000);
        let cases: [&[&str]; 6] = [
            &[],
            &[""],
            &["a"],
            &["", "é", ""],
            &["fn f() {", " x ", "}\n", "名"],
            &[long.as_str(), "🦀", "y"],
        ];
        for parts in cases {
            assert_eq!(&*super::joined(parts), parts.concat());
        }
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
            assert_eq!(&*super::spliced(source, edits), expected);
        }
    }
}
