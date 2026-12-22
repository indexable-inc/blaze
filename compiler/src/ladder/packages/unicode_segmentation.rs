//! unicode-segmentation = "=1.14.0"
use unicode_segmentation::{GraphemeCursor, UnicodeSegmentation};
fn main() {
    for s in ["", "e\u{301}a\r\nb", "👩‍👩‍👧🇫🇷🇩🇪x", "각ᄀ", "The quick (\"brown\") fox can't jump 32.3 feet, right?", "日本語 テスト. Mr. Fox. Ok!", "क्षि"] {
        println!("{:?} {:?}", s.graphemes(true).collect::<Vec<_>>(), s.graphemes(true).rev().count());
        println!("{:?} {:?}", s.split_word_bounds().collect::<Vec<_>>(), s.unicode_words().rev().collect::<Vec<_>>());
        println!("{:?} {:?}", s.unicode_sentences().collect::<Vec<_>>(), s.grapheme_indices(false).last());
    }
    let s = "🇫🇷🇩🇪"; let mut c = GraphemeCursor::new(4, s.len(), true);
    println!("{:?} {:?}", c.is_boundary(s, 0), c.next_boundary(s, 0));
}
