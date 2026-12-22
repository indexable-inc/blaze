//! unicode-bidi = "=0.3.18"
use unicode_bidi::*;
fn main() {
    for s in ["abc אבג 123 def", "אבג (abc) [12.5%]", "\u{202e}abc\u{202c}d", "a\u{2067}אב1\u{2069}b\nשלום, hello!", "", "123 ١٢٣", "قال \"hi\" ثم-مضى"] {
        let b = BidiInfo::new(s, None);
        println!("{:?} {:?}", b.original_classes, b.levels.iter().map(|l| l.number()).collect::<Vec<_>>());
        for p in &b.paragraphs { println!("{:?} {} {:?} {:?}", p.range, p.level.number(), b.reorder_line(p, p.range.clone()), b.visual_runs(p, p.range.clone()).1); }
    }
    for c in ['a', 'א', 'ع', '1', '٣', '+', ',', '\n', '\u{300}', '(', '\u{2066}'] { print!("{:?} ", bidi_class(c)); }
    println!("{:?} {:?} {:?}", BidiInfo::new("abc", Some(Level::rtl())).paragraphs, BidiInfo::reorder_visual(&[Level::ltr(), Level::rtl(), Level::rtl()]), Level::new(200));
}
