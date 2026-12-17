const INSIDE_CODEPOINT: bool = "a€z".split_at_checked(2).is_none();

fn split(text: &str, at: usize) -> Option<(&str, &str)> {
    text.split_at_checked(at)
}

fn fields(text: &str) -> impl DoubleEndedIterator<Item = &str> {
    text.split(',')
}

fn main() {
    let mut parts = fields("a,b,c");
    assert_eq!(parts.next_back(), Some("c"));
    assert_eq!(parts.next(), Some("a"));
    let text = "a€z";
    assert!(INSIDE_CODEPOINT);
    assert!(split(text, 2).is_none());
    assert!(split(text, 3).is_none());
    assert!(split(text, usize::MAX).is_none());
    assert!(split("", 0).is_some());
    let Some((left, right)) = split(text, 4) else { panic!("valid split"); };
    assert_eq!(left, "a€");
    assert_eq!(right, "z");
    let (prefix, suffix) = text.split_at(1);
    assert_eq!(prefix, "a");
    assert_eq!(suffix, "€z");
    let Some((empty, all)) = split(text, 0) else { panic!("start"); };
    assert_eq!(empty, "");
    assert_eq!(all, text);
    let Some((full, tail)) = split(text, text.len()) else { panic!("end"); };
    assert_eq!(full, text);
    assert_eq!(tail, "");
}
