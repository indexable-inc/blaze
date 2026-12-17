use core::fmt;
use std::string::String;

use crate::{
    cursor::{SyntaxNode, SyntaxToken},
    TextRange, TextSize,
};

#[derive(Clone)]
pub struct SyntaxText {
    node: SyntaxNode,
    range: TextRange,
}

impl SyntaxText {
    pub(crate) fn new(node: SyntaxNode) -> SyntaxText {
        let range = node.text_range();
        SyntaxText { node, range }
    }

    pub fn len(&self) -> TextSize {
        self.range.len()
    }

    pub fn is_empty(&self) -> bool {
        self.range.is_empty()
    }

    // All nodes, including expanded lazy parts, index one contiguous source.
    fn as_str(&self) -> &str {
        let Some(text) = self.node
            .flat_tree()
            .and_then(|tree| self.range.checked_slice(tree.text()))
        else {
            panic!("syntax text must span a valid UTF-8 slice of its tree's source");
        };
        text
    }

    pub fn contains_char(&self, c: char) -> bool {
        self.as_str().contains(c)
    }

    pub fn find_char(&self, c: char) -> Option<TextSize> {
        match TextSize::try_from(self.as_str().find(c)?) {
            Ok(position) => Some(position),
            Err(_) => None,
        }
    }

    /// Returns None outside the text or inside a UTF-8 scalar.
    pub fn char_at(&self, offset: TextSize) -> Option<char> {
        self.as_str().get(usize::from(offset)..)?.chars().next()
    }

    /// Checks both relative byte offsets before constructing the absolute range.
    pub fn try_slice<R: private::SyntaxTextRange>(&self, range: R) -> Option<SyntaxText> {
        let (start, end) = range.bounds();
        let start = start.unwrap_or_default();
        let end = end.unwrap_or(self.len());
        let relative = TextRange::checked_new(start, end)?;
        if relative.end() > self.len() {
            return None;
        }
        let range = relative.checked_add(self.range.start())?;
        range.checked_slice(self.node.flat_tree()?.text())?;
        // clone: the slice holds its node, a count bump
        Some(SyntaxText { node: self.node.clone(), range })
    }

    pub fn try_fold_chunks<T, F, E>(&self, init: T, mut f: F) -> Result<T, E>
    where
        F: FnMut(T, &str) -> Result<T, E>,
    {
        self.tokens_with_ranges().try_fold(init, move |acc, (token, range)| {
            let Some(chunk) = range.checked_slice(token.text()) else {
                panic!("a text chunk must span a valid UTF-8 slice of its token");
            };
            f(acc, chunk)
        })
    }

    pub fn try_for_each_chunk<F: FnMut(&str) -> Result<(), E>, E>(
        &self,
        mut f: F,
    ) -> Result<(), E> {
        self.try_fold_chunks((), move |(), chunk| f(chunk))
    }

    pub fn for_each_chunk<F: FnMut(&str)>(&self, mut f: F) {
        enum Void {}
        match self.try_for_each_chunk(|chunk| Ok::<(), Void>(f(chunk))) {
            Ok(()) => (),
            Err(void) => match void {},
        }
    }

    fn tokens_with_ranges(&self) -> impl Iterator<Item = (SyntaxToken, TextRange)> {
        let text_range = self.range;
        self.node.descendants_with_tokens().filter_map(|element| element.into_token()).filter_map(
            move |token| {
                let token_range = token.text_range();
                let range = text_range.intersect(token_range)?;
                Some((token, range.checked_sub(token_range.start())?))
            },
        )
    }
}

impl fmt::Debug for SyntaxText {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

impl fmt::Display for SyntaxText {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        fmt::Display::fmt(self.as_str(), f)
    }
}

impl From<SyntaxText> for String {
    fn from(text: SyntaxText) -> String {
        String::from(text.as_str())
    }
}

impl PartialEq<str> for SyntaxText {
    fn eq(&self, rhs: &str) -> bool {
        self.as_str() == rhs
    }
}

impl PartialEq<SyntaxText> for str {
    fn eq(&self, rhs: &SyntaxText) -> bool {
        rhs == self
    }
}

impl PartialEq<&'_ str> for SyntaxText {
    fn eq(&self, rhs: &&str) -> bool {
        self == *rhs
    }
}

impl PartialEq<SyntaxText> for &'_ str {
    fn eq(&self, rhs: &SyntaxText) -> bool {
        rhs == self
    }
}

impl PartialEq for SyntaxText {
    fn eq(&self, other: &SyntaxText) -> bool {
        self.as_str() == other.as_str()
    }
}

impl Eq for SyntaxText {}

mod private {
    use core::ops;

    use crate::{TextRange, TextSize};

    pub trait SyntaxTextRange {
        fn bounds(self) -> (Option<TextSize>, Option<TextSize>);
    }

    impl SyntaxTextRange for TextRange {
        fn bounds(self) -> (Option<TextSize>, Option<TextSize>) {
            (Some(self.start()), Some(self.end()))
        }
    }

    impl SyntaxTextRange for ops::Range<TextSize> {
        fn bounds(self) -> (Option<TextSize>, Option<TextSize>) {
            (Some(self.start), Some(self.end))
        }
    }

    impl SyntaxTextRange for ops::RangeFrom<TextSize> {
        fn bounds(self) -> (Option<TextSize>, Option<TextSize>) {
            (Some(self.start), None)
        }
    }

    impl SyntaxTextRange for ops::RangeTo<TextSize> {
        fn bounds(self) -> (Option<TextSize>, Option<TextSize>) {
            (None, Some(self.end))
        }
    }

    impl SyntaxTextRange for ops::RangeFull {
        fn bounds(self) -> (Option<TextSize>, Option<TextSize>) {
            (None, None)
        }
    }
}

#[cfg(test)]
mod tests {
    use std::{string::ToString, sync::Arc};

    use crate::{FlatTreeBuilder, SyntaxKind};

    use super::*;

    fn build_tree(chunks: &[&str]) -> SyntaxNode {
        let mut builder = FlatTreeBuilder::new();
        builder.start_node(SyntaxKind(62));
        for &chunk in chunks.iter() {
            builder.token(SyntaxKind(92), chunk)
        }
        builder.finish_node();
        SyntaxNode::new_flat_root(Arc::new(builder.finish()))
    }

    #[test]
    fn byte_offsets_in_nested_utf8_slices() {
        let text = build_tree(&["xé", "🦀", "yz"]).text();
        let Some(inner) = text.try_slice(TextSize::from(1)..TextSize::from(8)) else {
            panic!("expected a slice across token boundaries");
        };
        assert_eq!(inner, "é🦀y");
        assert_eq!(inner.char_at(0.into()), Some('é'));
        assert_eq!(inner.char_at(1.into()), None);
        assert_eq!(inner.char_at(2.into()), Some('🦀'));
        assert_eq!(inner.char_at(5.into()), None);
        assert_eq!(inner.char_at(inner.len()), None);
        assert!(inner.try_slice(TextSize::from(1)..).is_none());
        assert!(inner.try_slice(..TextSize::from(3)).is_none());
        assert!(inner.try_slice(..TextSize::from(8)).is_none());
        assert!(inner.try_slice(..TextSize::from(u32::MAX)).is_none());
        assert!(inner.try_slice(TextSize::from(6)..TextSize::from(2)).is_none());
        let Some(crab) = inner.try_slice(TextSize::from(2)..TextSize::from(6)) else {
            panic!("expected the crab at bytes 2..6");
        };
        assert_eq!(crab, "🦀");
        assert_eq!(crab.char_at(0.into()), Some('🦀'));
        assert_eq!(crab.char_at(4.into()), None);
    }

    #[test]
    fn slices_of_a_sourced_subtree_keep_offsets_relative() {
        let source = "abé🦀z!";
        let range = TextRange::new(2.into(), 9.into());
        let mut builder = FlatTreeBuilder::sourced_range(source.into(), range);
        builder.start_node(SyntaxKind(62));
        for chunk in ["é", "🦀", "z"] {
            builder.token(SyntaxKind(92), chunk);
        }
        builder.finish_node();
        let text = SyntaxNode::new_flat_root(Arc::new(builder.finish())).text();
        let Some(inner) = text.try_slice(TextSize::new(2)..) else {
            panic!("expected a slice after the first character");
        };
        assert_eq!(inner.find_char('z'), Some(TextSize::new(4)));
        assert!(inner.try_slice(..TextSize::new(6)).is_none());
        for start in 0u8..=6 {
            for end in 0u8..=6 {
                let slice = inner.try_slice(TextSize::new(start.into())..TextSize::new(end.into()));
                let range = usize::from(start)..usize::from(end);
                let expected = "🦀z".get(range);
                assert_eq!(slice.as_ref().map(SyntaxText::as_str), expected);
                if let Some(slice) = slice {
                    let mut chunks = String::new();
                    slice.for_each_chunk(|s| chunks.push_str(s));
                    assert_eq!(Some(chunks.as_str()), expected);
                }
            }
        }
    }

    #[test]
    fn test_text_equality() {
        fn do_check(t1: &[&str], t2: &[&str]) {
            let t1 = build_tree(t1).text();
            let t2 = build_tree(t2).text();
            let expected = t1.to_string() == t2.to_string();
            let actual = t1 == t2;
            assert_eq!(expected, actual, "`{}` (SyntaxText) `{}` (SyntaxText)", t1, t2);
            let actual = t1 == &*t2.to_string();
            assert_eq!(expected, actual, "`{}` (SyntaxText) `{}` (&str)", t1, t2);
        }
        fn check(t1: &[&str], t2: &[&str]) {
            do_check(t1, t2);
            do_check(t2, t1)
        }

        check(&[""], &[""]);
        check(&["a"], &[""]);
        check(&["a"], &["a"]);
        check(&["abc"], &["def"]);
        check(&["hello", "world"], &["hello", "world"]);
        check(&["hellowo", "rld"], &["hell", "oworld"]);
        check(&["hel", "lowo", "rld"], &["helloworld"]);
        check(&["{", "abc", "}"], &["{", "123", "}"]);
        check(&["{", "abc", "}", "{"], &["{", "123", "}"]);
        check(&["{", "abc", "}"], &["{", "123", "}", "{"]);
        check(&["{", "abc", "}ab"], &["{", "abc", "}", "ab"]);
    }
}
