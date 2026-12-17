// Every early exit must use the same concrete iterator as the tail.
fn words(text: Option<&str>) -> Option<impl Iterator<Item = &str>> {
    let text = text?;
    if text.is_empty() { return None; }
    if text == "-" { return Option::None; }
    Some(text.split(','))
}

fn checked_words(text: &str) -> Result<impl Iterator<Item = &str>, u8> {
    if text.is_empty() { return Err(7); }
    Ok(text.split(','))
}

fn parts(text: &str, special: bool) -> impl Iterator<Item = &str> {
    if special {
        return if text.is_empty() { text.split(';') } else { text.split(':') };
    }
    return text.split(',')
}

fn main() {
    assert!(words(None).is_none());
    assert!(words(Some("")).is_none());
    assert!(words(Some("-")).is_none());
    assert_eq!(words(Some("a,b")).unwrap().count(), 2);
    assert_eq!(checked_words("").err(), Some(7u8));
    assert_eq!(checked_words("a,b,c").unwrap().count(), 3);
    assert_eq!(parts("", true).count(), 1);
    assert_eq!(parts("a:b", true).count(), 2);
    assert_eq!(parts("a,b", false).count(), 2);
}
